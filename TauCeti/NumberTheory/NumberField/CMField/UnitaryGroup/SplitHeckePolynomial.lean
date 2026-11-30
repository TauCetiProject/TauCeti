/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke

/-!
# Split-place Hecke polynomials and eigenforms for the finite adelic unitary group

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`), and `ρ` a representation of `G_f` on an `A`-module `W` over
a commutative ring `A`. At a split finite place `w` of `E` (`w.conjPlace ≠ w`) with residue
cardinality `q_w = Nat.card (𝓞 E ⧸ w.asIdeal)`, `SplitHecke.lean` defines the spherical subspace
`ρ.splitSphericalVectors w hw` and the Hecke operators `T_{w,j} = ρ.splitHeckeOperator w hw j`.

A vector `v : W` **has Hecke polynomial `P ∈ A[X]` at `w`** (`Representation.HasSplitHeckePolyAt`)
if `v` is spherical at `w` and there is a sequence `t : Fin (n + 1) → A` of eigenvalues with
`T_{w,j} v = t j • v` for all `j : Fin (n + 1)` such that `P` is the `GL_n` Hecke polynomial
`TauCeti.glnHeckePolynomial n (q_w : A) t = ∑_{j=0}^n (-1)^j q_w^{j(j-1)/2} t_j X^{n-j}`.
When scalar multiplication `a ↦ a • v` is injective (for instance, for any nonzero vector over a
field), `T_{w,0} v = v` forces `t 0 = 1`, so `P` is unique, monic, and of degree `n` (when `A` is
nontrivial).

Building on `HasSplitHeckePolyAt`, a nonzero vector `v` is a **split Hecke eigenform** for a system
`P` of polynomials (`Representation.IsSplitHeckeEigenform`) if for all but finitely many places `w`
whose residue cardinality is prime, `w` is split and `v` has Hecke polynomial `P w` at `w`. It is
**spherical off a set `S`** of places (`Representation.IsSphericalOff`) if `v ≠ 0`, `v` is fixed by
the elements of `K₀` trivial on `S`, and `v` has Hecke polynomial `P w` at every split `w` with
`w ∉ S` and `w.conjPlace ∉ S`.

## Main definitions

* `Representation.HasSplitHeckePolyAt ρ w hw v P`: `v` is spherical at the split place `w` and its
  Hecke eigenvalues `t : Fin (n + 1) → A` assemble into `P = glnHeckePolynomial n q_w t`.
* `Representation.IsSplitHeckeEigenform ρ v P`: `v ≠ 0` and cofinitely many prime-norm places are
  split with Hecke polynomial `P w`.
* `Representation.IsSphericalOff ρ S v P`: `v ≠ 0`, fixed by `K₀ ∩ supportedOn Sᶜ`, and with Hecke
  polynomial `P w` at every split `w` outside `S ∪ conj(S)`.

## Main results

* `Representation.HasSplitHeckePolyAt.coeff_smul`: `P.coeff (n - j) • v` equals
  `((-1)^j * q_w^{j(j-1)/2}) • T_{w,j} v` for every `j : Fin (n + 1)`.
* `Representation.HasSplitHeckePolyAt.monic`: when `a ↦ a • v` is injective, `P` is monic.
* `Representation.HasSplitHeckePolyAt.natDegree`: when `A` is nontrivial and `a ↦ a • v` is
  injective, `P.natDegree = n`.
* `Representation.HasSplitHeckePolyAt.unique`: when `a ↦ a • v` is injective, `P` is unique.
* `Representation.HasSplitHeckePolyAt.smul`: scaling `v` preserves `HasSplitHeckePolyAt`.
* `Representation.HasSplitHeckePolyAt.map`: intertwiners of `ρ ∘ ι_w` preserve
  `HasSplitHeckePolyAt`.
* `Representation.HasSplitHeckePolyAt.apply_of_mem_supportedOn`: group elements trivial at `w` and
  `w.conjPlace` preserve `HasSplitHeckePolyAt`.
* `Representation.IsSplitHeckeEigenform.eventually_eq`: when `a ↦ a • v` is injective, any two
  Hecke polynomial systems for the same eigenform agree at all but finitely many prime-norm places.
* `Representation.IsSphericalOff.mono`: enlarging the bad set `S` preserves `IsSphericalOff`.

## Attribution

Adapted and generalized from `New.HasHeckePolyAt`, `New.IsEigenform`, `New.IsSphericalOff`,
`New.HasHeckePolyAt.isMonicOfDegree`, and `New.HasHeckePolyAt.unique` in
`grh/src/Lib/GaloisRep/Main/Defs.lean` and `grh/src/Lib/GaloisRep/Main/OddRank.lean` of
https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC), using Tau Ceti's
`TauCeti.glnHeckePolynomial` and `Representation.splitHeckeOperator` for arbitrary representations
over a commutative ring.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [CommRing A] [AddCommMonoid W] [Module A W]

/-- A vector `v` of a representation `ρ` of `G_f` **has Hecke polynomial `P`** at a split finite
place `w` (`w.conjPlace ≠ w`): `v` is spherical at `w`, and there are eigenvalues
`t : Fin (n + 1) → A` with `T_{w,j} v = t j • v` for every `j : Fin (n + 1)` such that
`P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t`. -/
def HasSplitHeckePolyAt (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) (v : W) (P : A[X]) : Prop :=
  v ∈ ρ.splitSphericalVectors w hw ∧
    ∃ t : Fin (n + 1) → A,
      P = TauCeti.glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) t ∧
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v

/-- A vector `v` is a **split Hecke eigenform** for a system `P` of polynomials if `v ≠ 0` and, for
all but finitely many finite places `w` of `E`, whenever `Nat.card (𝓞 E ⧸ w.asIdeal)` is prime,
`w` is split (`w.conjPlace ≠ w`) and `v` has Hecke polynomial `P w` at `w`. -/
def IsSplitHeckeEigenform (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (v : W) (P : HeightOneSpectrum (𝓞 E) → A[X]) : Prop :=
  v ≠ 0 ∧
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime →
        ∃ hw : w.conjPlace ≠ w, ρ.HasSplitHeckePolyAt w hw v (P w)

/-- A vector `v` is **spherical off a set `S`** of finite places with Hecke polynomials `P` if
`v ≠ 0`, `v` is fixed by `K₀ ∩ supportedOn Sᶜ`, and `v` has Hecke polynomial `P w` at every split
place `w` with `w ∉ S` and `w.conjPlace ∉ S`. -/
def IsSphericalOff (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (S : Set (HeightOneSpectrum (𝓞 E))) (v : W) (P : HeightOneSpectrum (𝓞 E) → A[X]) : Prop :=
  v ≠ 0 ∧
    (∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ, ρ g v = v) ∧
    ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w),
      w ∉ S → w.conjPlace ∉ S → ρ.HasSplitHeckePolyAt w hw v (P w)

section HasSplitHeckePolyAt

variable {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {v : W} {P P' : A[X]}

/-- Each coefficient `P.coeff (n - j)` acts on `v` as
`(-1)^j * q_w^{j(j-1)/2}` times `T_{w,j} v`. -/
theorem HasSplitHeckePolyAt.coeff_smul (hP : ρ.HasSplitHeckePolyAt w hw v P) (j : Fin (n + 1)) :
    P.coeff (n - j) • v =
      ((-1) ^ (j : ℕ) * (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ (j : ℕ).choose 2) •
        ρ.splitHeckeOperator w hw j v := by
  rcases hP with ⟨_, t, rfl, ht⟩
  rw [TauCeti.coeff_glnHeckePolynomial, ht j, mul_smul]

/-- If `a ↦ a • v` is injective, any Hecke polynomial of `v` at `w` is monic. -/
theorem HasSplitHeckePolyAt.monic (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolyAt w hw v P) : P.Monic := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine TauCeti.monic_glnHeckePolynomial (hv ?_)
  have h0 := ht 0
  rw [Fin.val_zero, splitHeckeOperator_zero_apply hw h_sph] at h0
  dsimp only
  rw [← h0, one_smul]

/-- If `A` is nontrivial and `a ↦ a • v` is injective, any Hecke polynomial of `v` at `w` has
degree `n`. -/
theorem HasSplitHeckePolyAt.natDegree [Nontrivial A] (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolyAt w hw v P) : P.natDegree = n := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  have ht0 : t 0 = 1 := hv <| by
    have h0 := ht 0
    rw [Fin.val_zero, splitHeckeOperator_zero_apply hw h_sph] at h0
    dsimp only
    rw [← h0, one_smul]
  exact TauCeti.natDegree_glnHeckePolynomial (by rw [ht0]; exact one_ne_zero)

/-- If `a ↦ a • v` is injective, a vector has at most one Hecke polynomial at a split place `w`. -/
theorem HasSplitHeckePolyAt.unique (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.HasSplitHeckePolyAt w hw v P) (hP' : ρ.HasSplitHeckePolyAt w hw v P') : P = P' := by
  rcases hP with ⟨_, t, rfl, ht⟩
  rcases hP' with ⟨_, t', rfl, ht'⟩
  congr 1
  ext j
  exact hv ((ht j).symm.trans (ht' j))

/-- Scaling a vector preserves its split-place Hecke polynomial. -/
theorem HasSplitHeckePolyAt.smul (hP : ρ.HasSplitHeckePolyAt w hw v P) (c : A) :
    ρ.HasSplitHeckePolyAt w hw (c • v) P := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine ⟨(ρ.splitSphericalVectors w hw).smul_mem c h_sph, t, rfl, fun j ↦ ?_⟩
  rw [map_smul, ht j, smul_comm]

/-- A linear map intertwining `ρ ∘ ι_w` and `ρ' ∘ ι_w` preserves `HasSplitHeckePolyAt`. -/
theorem HasSplitHeckePolyAt.map {W' : Type*} [AddCommMonoid W'] [Module A W']
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} (L : W →ₗ[A] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (hP : ρ.HasSplitHeckePolyAt w hw v P) : ρ'.HasSplitHeckePolyAt w hw (L v) P := by
  rcases hP with ⟨h_sph, t, rfl, ht⟩
  refine ⟨?_, t, rfl, fun j ↦ ?_⟩
  · rw [mem_splitSphericalVectors_iff_mem_weightSpace, mem_weightSpace] at h_sph ⊢
    intro k
    simpa [MonoidHom.comp_apply] using (hL k.val v).symm.trans (congrArg L (h_sph k))
  · rw [← map_splitHeckeOperator_apply hw L hL j v, ht j, map_smul]

/-- Elements of `G_f` trivial at `w` and `w.conjPlace` preserve `HasSplitHeckePolyAt` at `w`. -/
theorem HasSplitHeckePolyAt.apply_of_mem_supportedOn {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ)
    (hP : ρ.HasSplitHeckePolyAt w hw v P) : ρ.HasSplitHeckePolyAt w hw (ρ g v) P :=
  hP.map (ρ g) fun x y ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, (commute_ofSplitPlace hw hg x).eq, map_mul,
      mul_apply_eq_comp]

end HasSplitHeckePolyAt

/-- If `a ↦ a • v` is injective, any two Hecke polynomial systems for the same split Hecke
eigenform agree at all but finitely many prime-norm places. -/
theorem IsSplitHeckeEigenform.eventually_eq
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {v : W} {P P' : HeightOneSpectrum (𝓞 E) → A[X]} (hv : Function.Injective (fun a : A ↦ a • v))
    (hP : ρ.IsSplitHeckeEigenform v P) (hP' : ρ.IsSplitHeckeEigenform v P') :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      (Nat.card (𝓞 E ⧸ w.asIdeal)).Prime → P w = P' w := by
  filter_upwards [hP.right, hP'.right] with w hw hw' hq
  obtain ⟨hsplit, hPw⟩ := hw hq
  obtain ⟨_, hP'w⟩ := hw' hq
  exact hPw.unique hv hP'w

/-- Enlarging the set `S` of excluded places preserves `IsSphericalOff`. -/
theorem IsSphericalOff.mono {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {S S' : Set (HeightOneSpectrum (𝓞 E))} {v : W} {P : HeightOneSpectrum (𝓞 E) → A[X]}
    (hS : S ⊆ S') (hP : ρ.IsSphericalOff S v P) : ρ.IsSphericalOff S' v P := by
  rcases hP with ⟨hv, hfix, hpoly⟩
  refine ⟨hv, fun g hg ↦ hfix g ⟨hg.left, ?_⟩,
    fun w hw hw' hwc' ↦ hpoly w hw (fun h ↦ hw' (hS h)) (fun h ↦ hwc' (hS h))⟩
  exact mem_supportedOn_iff.mpr fun u hu ↦
    mem_supportedOn_iff.mp hg.right u fun h ↦ hu (Set.compl_subset_compl.mpr hS h)

end Representation
