/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Split-place Hecke polynomials under semilinear maps and invariant pairings

Let `E` be a CM field, `ρ` a representation of `G_f = U(1_n)(𝔸_f)` on an `A`-module `W`, and `w` a
split finite place of `E` with residue cardinality `q_w`. A vector `v` has Hecke polynomial
`P = TauCeti.glnHeckePolynomial n q_w t` at `w` (`Representation.HasSplitHeckePolynomialAt`) when
it is spherical at `w` with `T_{w,j} v = t j • v`. The operator-valued Hecke polynomial is
`P_w(x) = Σ_j (-x)^j q_w^{j(j-1)/2} T_{w,j}`
(`TauCeti.glnHeckePolynomialOperator q_w (fun j ↦ T_{w,j}) x`). This file records how both behave
under a ring endomorphism `σ` of `A`.

* A `σ`-semilinear map `L` intertwining the actions of `ι_w` carries `T_{w,j}` to `T_{w,j}` and
  `P_w(x)` to `P_w(σ x)`, and so carries a vector with Hecke polynomial `P` at `w` to one with
  Hecke polynomial `P.map σ`.
* For a pairing `B` that is `σ`-semilinear in the first variable and invariant under `ι_w`, and
  `y`, `z` spherical at `w`, `B (P_w(x) y) z = B y (P_{conj w}(σ x) z)`. In eigenvalue form: if
  `y` has Hecke polynomial `P` at `w`, `z` has Hecke polynomial `P'` at `conj w`, and
  `a ↦ a • B y z` is injective, then `P' = P.map σ`.
* If `q_w` is a regular element of `A`, a polynomial `P` determines the eigenvalues: there is `t`
  with `T_{w,j} y = t j • y` for every `y` with Hecke polynomial `P` at `w`.

## Main results

* `Representation.heckeOperator_apply_map_semilinear`,
  `Representation.map_splitHeckeOperator_apply_semilinear`,
  `Representation.map_mem_splitSphericalVectors_semilinear`: semilinear intertwiners and Hecke
  operators.
* `Representation.map_glnHeckePolynomialOperator_apply_semilinear`,
  `Representation.HasSplitHeckePolynomialAt.map_semilinear`: a `σ`-semilinear intertwiner sends
  `P_w(x)` to `P_w(σ x)`, and Hecke polynomial `P` to `P.map σ`.
* `Representation.glnHeckePolynomialOperator_splitHeckeOperator_adjoint`,
  `Representation.HasSplitHeckePolynomialAt.conjPlace_eq_map`: adjointness of the Hecke
  polynomials at `w` and `conj w` for an invariant pairing, and its eigenvalue form.
* `Representation.exists_splitHeckeOperator_eq_smul_of_hasSplitHeckePolynomialAt`: when `q_w` is
  regular, the Hecke polynomial determines the eigenvalues uniformly.

## Attribution

Adapted and generalized from `New.map_heckePolyOp`, `New.heckePolyOp_adjoint`, and
`New.exists_heckeSplit_eq_smul` in `grh/src/Lib/Weil/Unramified/SplitHecke.lean` of
https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC), stated over a
commutative ring with `TauCeti.glnHeckePolynomialOperator` and, in eigenvalue form, with
`Representation.HasSplitHeckePolynomialAt`.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial Function
open TauCeti TauCeti.finiteAdelicUnitaryGroup HeckeRing.GLn

namespace Representation

section HeckeOperator

variable {A G W W' : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]
  [AddCommMonoid W'] [Module A W'] {ρ : Representation A G W} {ρ' : Representation A G W'}
  {K : Subgroup G} {f : G → A} {σ : A →+* A}

/-- **Hecke operators under semilinear intertwiners.** A `σ`-semilinear map `L` with
`L ∘ ρ(g) = ρ'(g) ∘ L` for every `g` in the support of `f` carries the Hecke operator `ρ(f)` to
`ρ'(σ ∘ f)`, for `f` supported on finitely many cosets of `K`. -/
theorem heckeOperator_apply_map_semilinear (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite)
    (L : W →ₛₗ[σ] W') (hL : ∀ g, f g ≠ 0 → ∀ x, L (ρ g x) = ρ' g (L x)) (v : W) :
    L (ρ.heckeOperator K f v) = ρ'.heckeOperator K (σ ∘ f) (L v) := by
  have hsupp : (support fun q : G ⧸ K ↦ (σ ∘ f) q.out • ρ' q.out) ⊆ hf_fin.toFinset :=
    fun q hq ↦ hf_fin.mem_toFinset.2 fun h ↦ hq (by simp [h])
  rw [heckeOperator_eq_sum hf_fin, heckeOperator_def, finsum_eq_sum_of_support_subset _ hsupp,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.map_smulₛₗ, comp_apply,
    hL _ (mem_support.1 (hf_fin.mem_toFinset.1 hq))]

end HeckeOperator

section SplitHecke

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W W' : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}

/-- A `σ`-semilinear map intertwining `ρ ∘ ι_w` and `ρ' ∘ ι_w` preserves vectors spherical at
`w`. -/
theorem map_mem_splitSphericalVectors_semilinear (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    {v : W} (hv : v ∈ ρ.splitSphericalVectors w hw) :
    L v ∈ ρ'.splitSphericalVectors w hw := by
  rw [mem_splitSphericalVectors_iff_mem_weightSpace, mem_weightSpace] at hv ⊢
  intro k
  simpa [MonoidHom.comp_apply] using (hL k.val v).symm.trans (congrArg L (hv k))

/-- **Semilinear intertwiners commute with `T_{w,j}`.** A `σ`-semilinear map `L` with
`L ∘ ρ(ι_w(x)) = ρ'(ι_w(x)) ∘ L` for every `x ∈ GL_n(E_w)` carries `T_{w,j}` for `ρ` to `T_{w,j}`
for `ρ'`. -/
theorem map_splitHeckeOperator_apply_semilinear (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (j : ℕ) (v : W) :
    L (ρ.splitHeckeOperator w hw j v) = ρ'.splitHeckeOperator w hw j (L v) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero)
  rw [splitHeckeOperator_eq hw ρ hϖ (π := π) rfl, splitHeckeOperator_eq hw ρ' hϖ (π := π) rfl,
    doubleCosetOperator_def, doubleCosetOperator_def]
  refine (heckeOperator_apply_map_semilinear (ρ' := ρ'.comp (ofSplitPlace E (Fin n) w hw))
    (QuotientGroup.finite_support_indicator_doubleCoset
      (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
      (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _) _)
    L (fun x _ ↦ hL x) v).trans ?_
  -- `σ` fixes the values `0` and `1` of the indicator function
  rw [← Set.indicator_comp_of_zero (map_zero σ), Pi.comp_one, map_one, Function.const_one]

end SplitHecke

/-- The residue fields at `w` and `conj w` have the same cardinality. -/
private theorem natCard_quotient_conjPlace_asIdeal {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) :
    Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) = Nat.card (𝓞 E ⧸ w.asIdeal) := by
  rw [← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard,
    HeightOneSpectrum.absNorm_asIdeal_conjPlace]

section HasSplitHeckePolynomialAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w}
  {A W W' : Type*} [CommRing A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}
  {v : W} {P P' : A[X]}

/-- **Hecke polynomials under semilinear intertwiners.** A `σ`-semilinear map intertwining
`ρ ∘ ι_w` and `ρ' ∘ ι_w` sends a vector with Hecke polynomial `P` at `w` to a vector with Hecke
polynomial `P.map σ` at `w`. -/
theorem HasSplitHeckePolynomialAt.map_semilinear (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) :
    ρ'.HasSplitHeckePolynomialAt w hw (L v) (P.map σ) := by
  obtain ⟨t, rfl, ht⟩ := hP.exists_eigenvalues
  refine hasSplitHeckePolynomialAt_iff.2 ⟨map_mem_splitSphericalVectors_semilinear hw L hL
    hP.mem_splitSphericalVectors, fun j ↦ σ (t j), ?_, fun j ↦ ?_⟩
  · rw [map_glnHeckePolynomial, map_natCast]
  · rw [← map_splitHeckeOperator_apply_semilinear hw L hL j v, ht j, LinearMap.map_smulₛₗ]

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
  rw [map_glnHeckePolynomial, map_natCast, natCard_quotient_conjPlace_asIdeal]
  congr 1
  funext j
  refine hyz ?_
  have h := splitHeckeOperator_adjoint hw B j hy_sph hz_sph hB
  rw [ht j, ht' j, LinearMap.map_smulₛₗ₂, map_smul] at h
  exact h.symm

/-- **The Hecke polynomial determines the eigenvalues.** If `q_w` is a regular element of `A`,
then for each `P` there is a single sequence `t` with `T_{w,j} y = t j • y` for every `y` with
Hecke polynomial `P` at `w`. -/
theorem exists_splitHeckeOperator_eq_smul_of_hasSplitHeckePolynomialAt
    (hq : IsRegular (Nat.card (𝓞 E ⧸ w.asIdeal) : A)) (P : A[X]) :
    ∃ t : Fin (n + 1) → A, ∀ y : W, ρ.HasSplitHeckePolynomialAt w hw y P →
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j y = t j • y := by
  by_cases hP : ∃ y, ρ.HasSplitHeckePolynomialAt w hw y P
  · obtain ⟨y₀, hy₀⟩ := hP
    obtain ⟨t, rfl, -⟩ := hy₀.exists_eigenvalues
    refine ⟨t, fun y hy j ↦ ?_⟩
    obtain ⟨t', ht'P, ht'⟩ := hy.exists_eigenvalues
    -- the coefficient of `X ^ (n - j)` is `(-1) ^ j * q_w ^ (j choose 2)` times the eigenvalue
    have h := congrArg (fun p : A[X] ↦ p.coeff (n - j)) ht'P
    simp only [coeff_glnHeckePolynomial] at h
    rw [ht' j, ((isUnit_neg_one.pow _).isRegular.mul (hq.pow _)).left h.symm]
  · exact ⟨0, fun y hy ↦ (hP ⟨y, hy⟩).elim⟩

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
    natCard_quotient_conjPlace_asIdeal, splitHeckeOperator_adjoint hw B _ hy hz hB]

end HeckePolynomialOperator

end Representation
