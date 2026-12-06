/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Determinant-shifted standard basis and additive-subgroup integrality

Let `R` be a commutative ring, `μ` a Young diagram with at most `N` rows, `d : ℕ`, and `N ≤ n`.
If `ν` is `μ` with `d` columns of full height `N` prepended (`∀ i < N, ν.rowLen i = μ.rowLen i + d`
and `ν.colLen 0 ≤ N`), then splitting off the full columns
(`TauCeti.DualWeylModule.bideterminant_ssytFilling_eq_pow_mul`) reindexes the standard
bideterminant basis of `dualWeylModule R N (fun s => ν.rowLen s)` to a basis indexed by
`BoundedSSYT N μ`, whose elements are `Δ ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T)`
(`TauCeti.DualWeylModule.fullColumnsBasis`), where `Δ` is the leading `N × N` minor.

Moreover, `dualWeylModule ℤ N l` is saturated in `MvPolynomial (Fin N × Fin n) ℤ`, so its quotient
is torsion-free (`TauCeti.DualWeylModule.isTorsionFree_quotient_dualWeylModule`). Restricting to
the finite union of supports of the standard bideterminants yields a `ℤ`-linear retraction onto the
standard basis coordinates (`TauCeti.DualWeylModule.exists_int_dual_coeffs_bideterminant`).
Consequently, for any additive subgroup `A : AddSubgroup R`, whenever all polynomial coefficients of
`∑ T, x T • bideterminant R μ hμ (ssytFilling T)` (or of
`∑ T, x T • (Δ ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T))`) lie in `A`, every scalar
`x T` lies in `A`.

## Main definitions

* `TauCeti.DualWeylModule.fullColumnsBasis`: the `R`-basis of
  `dualWeylModule R N (fun s : Fin n => ν.rowLen s)` indexed by `BoundedSSYT N μ` given by
  `Δ ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T)`.

## Main results

* `TauCeti.DualWeylModule.coe_fullColumnsBasis`: the basis vector at `T` is
  `mvPolynomialMinor R id (Fin.castLE hN) ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T)`.
* `TauCeti.DualWeylModule.isTorsionFree_quotient_dualWeylModule`: the quotient
  `MvPolynomial (Fin N × Fin n) ℤ ⧸ dualWeylModule ℤ N l` is torsion-free over `ℤ`.
* `TauCeti.DualWeylModule.exists_int_dual_coeffs_bideterminant`: existence of a finite set of
  monomials and integer dual coefficients recovering the coordinates of any `ℤ`-linear combination
  of standard bideterminants.
* `TauCeti.DualWeylModule.mem_addSubgroup_of_forall_coeff_sum_smul_bideterminant_mem`: if an
  additive subgroup `A ≤ R` contains all coefficients of `∑ T, x T • b_T`, it contains all `x T`.
* `TauCeti.DualWeylModule.mem_addSubgroup_of_forall_coeff_sum_smul_pow_mul_bideterminant_mem`: the
  same integrality property for `∑ T, x T • (Δ ^ d * b_T)` when `μ.colLen 0 ≤ N ≤ n`.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

open Matrix MvPolynomial Finset

namespace TauCeti.DualWeylModule

section FullColumnsBasis

variable (R : Type*) [CommRing R] {N n d : ℕ} {μ ν : YoungDiagram}

/-- For `ν` obtained from `μ` by prepending `d` columns of full height `N` (`N ≤ n`), the
products `Δ ^ d * b_T` (`T : BoundedSSYT N μ`) form an `R`-basis of
`dualWeylModule R N (fun s : Fin n => ν.rowLen s)`. -/
noncomputable def fullColumnsBasis (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (hN : N ≤ n) :
    Module.Basis (BoundedSSYT N μ) R (dualWeylModule R N fun s : Fin n => ν.rowLen s) :=
  (standardBasis R N (hν.trans hN)).reindex (BoundedSSYT.fullColumnsEquiv hμ hν h)

/-- The `T`-th element of `fullColumnsBasis` is `Δ ^ d` times the standard bideterminant of `T`. -/
@[simp]
theorem coe_fullColumnsBasis (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (hN : N ≤ n) (T : BoundedSSYT N μ) :
    (fullColumnsBasis R hμ hν h hN T : MvPolynomial (Fin N × Fin n) R) =
      mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        bideterminant R μ (hμ.trans hN) (ssytFilling T) := by
  rw [fullColumnsBasis, Module.Basis.reindex_apply, coe_standardBasis,
    bideterminant_ssytFilling_eq_pow_mul hμ hν h hN, Equiv.apply_symm_apply]

end FullColumnsBasis

section AddSubgroupIntegrality

/-- The dual Weyl module over `ℤ` is saturated in `MvPolynomial (Fin N × Fin n) ℤ`, so its
quotient is torsion-free over `ℤ`. -/
theorem isTorsionFree_quotient_dualWeylModule (N : ℕ) {n : ℕ} (l : Fin n → ℕ) :
    Module.IsTorsionFree ℤ (MvPolynomial (Fin N × Fin n) ℤ ⧸ dualWeylModule ℤ N l) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  rintro k q hv
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  by_cases hk : k = 0
  · exact Or.inl hk
  · right
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hv
    have hq : MvPolynomial.map (Int.castRingHom ℚ) f ∈ dualWeylModule ℚ N l := by
      have hkf := map_mem_dualWeylModule (Int.castRingHom ℚ) hv
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at hkf
      simpa [inv_smul_smul₀ (Int.cast_ne_zero.mpr hk : (k : ℚ) ≠ 0)] using
        (dualWeylModule ℚ N l).smul_mem (k : ℚ)⁻¹ hkf
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((map_mem_dualWeylModule_iff (Int.cast_injective (α := ℚ))).mp hq)

/-- The standard bideterminants over `ℤ` admit finite integer dual functionals on monomial
coefficients: there exist a finite set `S` of monomials and `c : BoundedSSYT N μ → _ → ℤ` with
`∑ m ∈ S, c T m * coeff m (b_U) = if T = U then 1 else 0`. -/
theorem exists_int_dual_coeffs_bideterminant (N : ℕ) {n : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n) [DecidableEq (BoundedSSYT N μ)] :
    ∃ (S : Finset (Fin N × Fin n →₀ ℕ)) (c : BoundedSSYT N μ → (Fin N × Fin n →₀ ℕ) → ℤ),
      ∀ T U : BoundedSSYT N μ,
        ∑ m ∈ S, c T m * (bideterminant ℤ μ hμ (ssytFilling U)).coeff m =
          if T = U then 1 else 0 := by
  let S : Finset (Fin N × Fin n →₀ ℕ) :=
    Finset.univ.biUnion fun T : BoundedSSYT N μ => (bideterminant ℤ μ hμ (ssytFilling T)).support
  let ι : (S → ℤ) →ₗ[ℤ] MvPolynomial (Fin N × Fin n) ℤ :=
    { toFun v := ∑ m : S, monomial m.val (v m)
      map_add' u v := by simp [map_add, Finset.sum_add_distrib]
      map_smul' a v := by simp [smul_monomial, Finset.smul_sum] }
  let D := dualWeylModule ℤ N fun s : Fin n => μ.rowLen s
  let P : Submodule ℤ (S → ℤ) := D.comap ι
  have htf : Module.IsTorsionFree ℤ ((S → ℤ) ⧸ P) :=
    (Module.isTorsionFree_iff_smul_eq_zero).mpr fun k q hv => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hq : k • Submodule.Quotient.mk (p := D) (ι v) = 0 := by
        rw [← Submodule.Quotient.mk_smul, ← map_smul, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.Quotient.mk_eq_zero P).mp (by rwa [Submodule.Quotient.mk_smul])
      exact ((Module.isTorsionFree_iff_smul_eq_zero).mp
        (isTorsionFree_quotient_dualWeylModule N _) k _ hq).imp_right fun h0 =>
        (Submodule.Quotient.mk_eq_zero P).mpr ((Submodule.Quotient.mk_eq_zero D).mp h0)
  have : Module.Free ℤ ((S → ℤ) ⧸ P) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective P.mkQ (Submodule.range_mkQ P)
  let proj : (S → ℤ) →ₗ[ℤ] D :=
    (ι.comp (LinearMap.id - s.comp P.mkQ)).codRestrict D fun v =>
      (Submodule.Quotient.mk_eq_zero P).mp <| by
        simp [← Submodule.mkQ_apply, ← LinearMap.comp_apply P.mkQ, LinearMap.congr_fun hs]
  let Ψ : (S → ℤ) →ₗ[ℤ] (BoundedSSYT N μ →₀ ℤ) := (standardBasis ℤ N hμ).repr.toLinearMap.comp proj
  refine ⟨S, fun T m => if hm : m ∈ S then Ψ (Pi.single ⟨m, hm⟩ 1) T else 0, fun T U => ?_⟩
  let vU : S → ℤ := fun m => (bideterminant ℤ μ hμ (ssytFilling U)).coeff m.val
  have hιvU : ι vU = (standardBasis ℤ N hμ U : MvPolynomial (Fin N × Fin n) ℤ) := by
    rw [coe_standardBasis]
    conv_rhs => rw [(bideterminant ℤ μ hμ (ssytFilling U)).as_sum]
    have h1 : ι vU = ∑ m ∈ S, monomial m ((bideterminant ℤ μ hμ (ssytFilling U)).coeff m) := by
      simpa [ι, vU] using Finset.sum_attach S
        (fun m => monomial m ((bideterminant ℤ μ hμ (ssytFilling U)).coeff m))
    exact h1.trans (Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ U))
      fun m _ hm => by rw [notMem_support_iff.mp hm, map_zero]).symm
  have hΨvU : Ψ vU = Finsupp.single U 1 := by
    have hmem : vU ∈ P := by rw [Submodule.mem_comap, hιvU]; exact (standardBasis ℤ N hμ U).property
    have hp : proj vU = standardBasis ℤ N hμ U :=
      Subtype.ext (by simp [proj, (Submodule.Quotient.mk_eq_zero P).mpr hmem, hιvU])
    simp [Ψ, hp]
  have hvU : vU = ∑ m : S, vU m • Pi.single m 1 := by ext m; simp [Pi.single_apply]
  have hT := congrArg (Finsupp.applyAddHom T) (hvU ▸ hΨvU)
  simp only [map_sum, map_smul, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply, eq_comm (a := U)] at hT
  exact (Finset.sum_attach S _).symm.trans <| (Finset.sum_congr rfl fun m _ => by
    simp [vU, m.property, mul_comm]).trans hT

/-- **Additive-subgroup integrality for the standard bideterminants.** Over any commutative ring
`R`, if an additive subgroup `A ≤ R` contains every polynomial coefficient of
`∑ T, x T • bideterminant R μ hμ (ssytFilling T)`, then `A` contains every scalar `x T`. -/
theorem mem_addSubgroup_of_forall_coeff_sum_smul_bideterminant_mem {R : Type*} [CommRing R]
    (A : AddSubgroup R) {N n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    {x : BoundedSSYT N μ → R}
    (hx : ∀ m, (∑ T : BoundedSSYT N μ, x T • bideterminant R μ hμ (ssytFilling T)).coeff m ∈ A)
    (T : BoundedSSYT N μ) : x T ∈ A := by
  classical
  obtain ⟨S, c, hc⟩ := exists_int_dual_coeffs_bideterminant N μ hμ
  have hcoeff (m : Fin N × Fin n →₀ ℕ) :
      (∑ U : BoundedSSYT N μ, x U • bideterminant R μ hμ (ssytFilling U)).coeff m =
        ∑ U : BoundedSSYT N μ, (bideterminant ℤ μ hμ (ssytFilling U)).coeff m • x U := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [smul_eq_C_mul, coeff_C_mul,
      ← map_bideterminant ℤ (Int.castRingHom R) μ hμ (ssytFilling U),
      coeff_map, mul_comm, Int.coe_castRingHom, zsmul_eq_mul]
  have hsum :
      ∑ m ∈ S, c T m • (∑ U : BoundedSSYT N μ,
        x U • bideterminant R μ hμ (ssytFilling U)).coeff m = x T := by
    simp_rw [hcoeff, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← smul_assoc, smul_eq_mul, ← Finset.sum_smul, hc]
    simp
  rw [← hsum]
  exact A.sum_mem fun m _ => A.zsmul_mem (hx m) (c T m)

/-- **Additive-subgroup integrality for determinant-shifted standard bideterminants.** Over any
commutative ring `R`, if `μ.colLen 0 ≤ N ≤ n` and an additive subgroup `A ≤ R` contains every
polynomial coefficient of `∑ T, x T • (Δ ^ d * bideterminant R μ (hμ.trans hN) (ssytFilling T))`,
then `A` contains every scalar `x T`. -/
theorem mem_addSubgroup_of_forall_coeff_sum_smul_pow_mul_bideterminant_mem {R : Type*} [CommRing R]
    (A : AddSubgroup R) {N n d : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) (hN : N ≤ n)
    {x : BoundedSSYT N μ → R}
    (hx : ∀ m, (∑ T : BoundedSSYT N μ,
      x T • (mvPolynomialMinor R id (Fin.castLE hN) ^ d *
        bideterminant R μ (hμ.trans hN) (ssytFilling T))).coeff m ∈ A)
    (T : BoundedSSYT N μ) : x T ∈ A := by
  let ν : YoungDiagram :=
    YoungDiagram.ofRowLensFin (fun i : Fin N => μ.rowLen i + d)
      (fun _ _ h => Nat.add_le_add_right (μ.rowLen_anti _ _ h) d)
  have hν : ν.colLen 0 ≤ N := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hrow : ∀ i < N, ν.rowLen i = μ.rowLen i + d := fun i hi =>
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  let e := BoundedSSYT.fullColumnsEquiv hμ hν hrow
  have hx' : ∀ m, (∑ U : BoundedSSYT N ν,
      x (e U) • bideterminant R ν (hν.trans hN) (ssytFilling U)).coeff m ∈ A := by
    intro m
    have hEq : ∑ U : BoundedSSYT N ν,
          x (e U) • bideterminant R ν (hν.trans hN) (ssytFilling U) =
        ∑ T' : BoundedSSYT N μ, x T' • (mvPolynomialMinor R id (Fin.castLE hN) ^ d *
          bideterminant R μ (hμ.trans hN) (ssytFilling T')) := by
      simp_rw [bideterminant_ssytFilling_eq_pow_mul hμ hν hrow hN]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hEq]
    exact hx m
  simpa [e] using
    mem_addSubgroup_of_forall_coeff_sum_smul_bideterminant_mem A (hν.trans hN) hx' (e.symm T)

end AddSubgroupIntegrality

end TauCeti.DualWeylModule
