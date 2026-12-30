/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint

/-!
# Split-place Hecke polynomials under semilinear maps and invariant pairings

Let `E` be a CM field, `ρ` a representation of `G_f = U(1_n)(𝔸_f)` on an `A`-module `W`, and `w` a
split finite place of `E` with residue cardinality `q_w`. The operator-valued Hecke polynomial is
`P_w(x) = Σ_j (-x)^j q_w^{j(j-1)/2} T_{w,j}`
(`TauCeti.glnHeckePolynomialOperator q_w (fun j ↦ T_{w,j}) x`). This file records how it behaves
under a ring endomorphism `σ` of `A`.

* A `σ`-semilinear map `L` intertwining the actions of `ι_w` carries `P_w(x)` to `P_w(σ x)`.
* For a pairing `B` that is `σ`-semilinear in the first variable and invariant under `ι_w`, and
  `y`, `z` spherical at `w`, `B (P_w(x) y) z = B y (P_{conj w}(σ x) z)`. In eigenvalue form, with
  `Representation.HasSplitHeckePolynomialAt`: if `y` has Hecke polynomial `P` at `w`, `z` has
  Hecke polynomial `P'` at `conj w`, and `a ↦ a • B y z` is injective, then `P' = P.map σ`.
* Hence, if a space `Y` of vectors spherical at `w` is stable under every `P_{conj w}(x)`, the
  vectors spherical at `w` and orthogonal to `Y` are carried by every `P_w(x)` to vectors
  orthogonal to `Y`.

The semilinear transport of `T_{w,j}` and of Hecke polynomials of eigenvectors is
`Representation.map_splitHeckeOperator_apply_semilinear` and
`Representation.HasSplitHeckePolynomialAt.map_semilinear`.

## Main results

* `Representation.map_glnHeckePolynomialOperator_apply_semilinear`: a `σ`-semilinear intertwiner
  sends `P_w(x)` to `P_w(σ x)`.
* `Representation.glnHeckePolynomialOperator_splitHeckeOperator_adjoint`,
  `Representation.HasSplitHeckePolynomialAt.conjPlace_eq_map`: adjointness of the Hecke
  polynomials at `w` and `conj w` for an invariant pairing, and its eigenvalue form.
* `Representation.glnHeckePolynomialOperator_splitHeckeOperator_orthogonal`: the Hecke polynomials
  at `w` preserve orthogonality to a space stable under those at `conj w`.

## Attribution

Adapted and generalized from `New.map_heckePolyOp` and `New.heckePolyOp_adjoint` in
`grh/src/Lib/Weil/Unramified/SplitHecke.lean` of https://github.com/lsernau/grh-lean (Apache 2.0,
Copyright 2026 Anthropic, PBC), stated over a commutative ring with
`TauCeti.glnHeckePolynomialOperator` and, in eigenvalue form, with
`Representation.HasSplitHeckePolynomialAt`. The orthogonality statement is adapted from
`New.Selmer.orthogonal_mem_invtSubmodule_heckePolyOnForms` in
`src/New/Congruences/FirstOrder/HeckeStrings.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from grh-lean), there for the forms of a descent pair.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial Function
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

section HasSplitHeckePolynomialAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w}
  {A W W' : Type*} [CommRing A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}
  {P P' : A[X]}

/-- **Duality of the Hecke polynomials at `w` and `conj w`, on eigenvectors.** Let `B` be a pairing,
`σ`-semilinear in the first variable, invariant under `ρ ∘ ι_w` and `ρ' ∘ ι_w`. If `y` has Hecke
polynomial `P` at `w`, `z` has Hecke polynomial `P'` at `conj w`, and `a ↦ a • B y z` is
injective, then `P' = P.map σ`. -/
theorem HasSplitHeckePolynomialAt.conjPlace_eq_map {Z : Type*} [AddCommMonoid Z] [Module A Z]
    (B : W →ₛₗ[σ] W' →ₗ[A] Z)
    (hB : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (ρ (ofSplitPlace E (Fin n) w hw g) x) (ρ' (ofSplitPlace E (Fin n) w hw g) y) = B x y)
    {hw' : w.conjPlace.conjPlace ≠ w.conjPlace} {y : W} {z : W'}
    (hy : ρ.HasSplitHeckePolynomialAt w hw y P)
    (hz : ρ'.HasSplitHeckePolynomialAt w.conjPlace hw' z P')
    (hyz : Injective fun a : A ↦ a • B y z) : P' = P.map σ := by
  have hy_sph := hy.mem_splitSphericalVectors
  have hz_sph := hz.mem_splitSphericalVectors
  obtain ⟨t, rfl, ht⟩ := hy.exists_eigenvalues
  obtain ⟨t', rfl, ht'⟩ := hz.exists_eigenvalues
  rw [splitSphericalVectors_conjPlace hw hw'] at hz_sph
  rw [map_glnHeckePolynomial, map_natCast, HeightOneSpectrum.natCard_quotient_asIdeal_conjPlace]
  congr 1
  funext j
  refine hyz ?_
  have h := splitHeckeOperator_adjoint hw B j hy_sph hz_sph hB
  rw [ht j, ht' j, LinearMap.map_smulₛₗ₂, map_smul] at h
  exact h.symm

end HasSplitHeckePolynomialAt

section HeckePolynomialOperator

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W W' : Type*} [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W']
  [Module A W'] {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}

/-- **The Hecke polynomial under semilinear intertwiners.** A `σ`-semilinear map intertwining
`ρ ∘ ι_w` and `ρ' ∘ ι_w` carries `P_w(x)` for `ρ` to `P_w(σ x)` for `ρ'`. -/
theorem map_glnHeckePolynomialOperator_apply_semilinear (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (x : A) (v : W) :
    L (glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : A)
        (fun j : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw j) x v) =
      glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : A)
        (fun j : Fin (n + 1) ↦ ρ'.splitHeckeOperator w hw j) (σ x) (L v) := by
  simp only [glnHeckePolynomialOperator_apply, map_sum, LinearMap.map_smulₛₗ, map_mul, map_pow,
    map_neg, map_one, map_natCast, map_splitHeckeOperator_apply_semilinear hw L hL]

/-- **Adjointness of the Hecke polynomials at `w` and `conj w`.** For a pairing `B`,
`σ`-semilinear in the first variable and invariant under `ρ ∘ ι_w` and `ρ' ∘ ι_w`, and `y`, `z`
spherical at `w`, `B (P_w(x) y) z = B y (P_{conj w}(σ x) z)`. -/
theorem glnHeckePolynomialOperator_splitHeckeOperator_adjoint {Z : Type*} [AddCommMonoid Z]
    [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z)
    (hB : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (ρ (ofSplitPlace E (Fin n) w hw g) x) (ρ' (ofSplitPlace E (Fin n) w hw g) y) = B x y)
    {hw' : w.conjPlace.conjPlace ≠ w.conjPlace} {y : W} {z : W'}
    (hy : y ∈ ρ.splitSphericalVectors w hw) (hz : z ∈ ρ'.splitSphericalVectors w hw) (x : A) :
    B (glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : A)
        (fun j : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw j) x y) z =
      B y (glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) : A)
        (fun j : Fin (n + 1) ↦ ρ'.splitHeckeOperator w.conjPlace hw' j) (σ x) z) := by
  simp only [glnHeckePolynomialOperator_apply, map_sum, LinearMap.sum_apply,
    LinearMap.map_smulₛₗ₂, map_smul, map_mul, map_pow, map_neg, map_one, map_natCast,
    HeightOneSpectrum.natCard_quotient_asIdeal_conjPlace,
    splitHeckeOperator_adjoint hw B _ hy hz hB]

/-- **Orthogonality to a Hecke-stable space.** Let `B` be a pairing, `σ`-semilinear in the first
variable and invariant under `ρ ∘ ι_w` and `ρ' ∘ ι_w`, and let `Y` be a space of vectors spherical
at `w` stable under every Hecke polynomial `P_{conj w}(x)`. If `y` is spherical at `w` and
orthogonal to `Y`, then so is `P_w(x) y` for every `x`. -/
theorem glnHeckePolynomialOperator_splitHeckeOperator_orthogonal {Z : Type*} [AddCommMonoid Z]
    [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z)
    (hB : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (ρ (ofSplitPlace E (Fin n) w hw g) x) (ρ' (ofSplitPlace E (Fin n) w hw g) y) = B x y)
    {hw' : w.conjPlace.conjPlace ≠ w.conjPlace} {Y : Submodule A W'}
    (hY : Y ≤ ρ'.splitSphericalVectors w hw)
    (hYP : ∀ x, ∀ z ∈ Y, glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) : A)
      (fun j : Fin (n + 1) ↦ ρ'.splitHeckeOperator w.conjPlace hw' j) x z ∈ Y)
    {y : W} (hy : y ∈ ρ.splitSphericalVectors w hw) (hyY : ∀ z ∈ Y, B y z = 0) (x : A) :
    ∀ z ∈ Y, B (glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : A)
      (fun j : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw j) x y) z = 0 := fun z hz ↦ by
  rw [glnHeckePolynomialOperator_splitHeckeOperator_adjoint hw B hB (hw' := hw') hy (hY hz)]
  exact hyY _ (hYP _ _ hz)

end HeckePolynomialOperator

end Representation
