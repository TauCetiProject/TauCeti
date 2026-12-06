/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basis

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic

/-!
# Integer dual functionals and additive-subgroup integrality for bideterminants

Because `dualWeylModule ℤ N l` is saturated in `MvPolynomial (Fin N × Fin n) ℤ`
(`TauCeti.DualWeylModule.isTorsionFree_quotient_dualWeylModule`), restricting to the finite union
of supports of the standard bideterminants produces a saturated submodule of a finite free
`ℤ`-module, hence a direct summand. Composing the resulting linear projection with the standard
basis coordinates yields finite integer dual functionals on monomial coefficients
(`TauCeti.DualWeylModule.exists_int_dual_coeffs_bideterminant`).

Consequently, over any commutative ring `R`, if an additive subgroup `A : AddSubgroup R` contains
all polynomial coefficients of `∑ T, x T • bideterminant R μ hμ (ssytFilling T)`, then `A`
contains every scalar `x T`
(`TauCeti.DualWeylModule.mem_addSubgroup_of_forall_coeff_sum_smul_bideterminant_mem`).

## Main results

* `TauCeti.DualWeylModule.exists_int_dual_coeffs_bideterminant`: existence of a finite set of
  monomials and integer dual coefficients recovering the coordinates of any `ℤ`-linear combination
  of standard bideterminants.
* `TauCeti.DualWeylModule.mem_addSubgroup_of_forall_coeff_sum_smul_bideterminant_mem`: if an
  additive subgroup `A ≤ R` contains all coefficients of `∑ T, x T • b_T`, it contains all `x T`.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.

Statements adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic PBC),
`grh/src/Lib/GLn/SchurModule/SchurMatrix` (`New.GL.coord_mem_of_coeff_mem`).
-/

public section

open MvPolynomial Finset

namespace TauCeti.DualWeylModule

/-- The standard bideterminants over `ℤ` admit finite integer dual functionals on monomial
coefficients: there exist a finite set `S` of monomials and `c : BoundedSSYT N μ → _ → ℤ` with
`∑ m ∈ S, c T m * coeff m (b_U) = if T = U then 1 else 0`. -/
theorem exists_int_dual_coeffs_bideterminant (N : ℕ) {n : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n) [DecidableEq (BoundedSSYT N μ)] :
    ∃ (S : Finset (Fin N × Fin n →₀ ℕ)) (c : BoundedSSYT N μ → (Fin N × Fin n →₀ ℕ) → ℤ),
      ∀ T U : BoundedSSYT N μ,
        ∑ m ∈ S, c T m * (bideterminant ℤ μ hμ (ssytFilling U)).coeff m =
          if T = U then 1 else 0 := by
  -- 1. Restrict to the finite union `S` of supports of the standard bideterminants.
  let S : Finset (Fin N × Fin n →₀ ℕ) :=
    Finset.univ.biUnion fun T : BoundedSSYT N μ => (bideterminant ℤ μ hμ (ssytFilling T)).support
  let ι : (S → ℤ) →ₗ[ℤ] MvPolynomial (Fin N × Fin n) ℤ :=
    Fintype.linearCombination ℤ fun m : S => (monomial m.val 1 : MvPolynomial (Fin N × Fin n) ℤ)
  let D := dualWeylModule ℤ N fun s : Fin n => μ.rowLen s
  let P : Submodule ℤ (S → ℤ) := D.comap ι
  -- 2. Transfer torsion-freeness from `ℤ[x] ⧸ D` to `(S → ℤ) ⧸ P` and split the quotient.
  have hPker : LinearMap.ker (D.mkQ.comp ι) = P := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  let g := P.liftQ (D.mkQ.comp ι) hPker.ge
  have : Module.IsTorsionFree ℤ (MvPolynomial (Fin N × Fin n) ℤ ⧸ D) :=
    isTorsionFree_quotient_dualWeylModule N _
  have htf : Module.IsTorsionFree ℤ ((S → ℤ) ⧸ P) :=
    (LinearMap.ker_eq_bot.mp (P.ker_liftQ_eq_bot' _ hPker.symm)).moduleIsTorsionFree g (map_smul g)
  have : Module.Free ℤ ((S → ℤ) ⧸ P) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective P.mkQ (Submodule.range_mkQ P)
  -- 3. Project `(S → ℤ)` onto `D` and read off standard-basis coordinates.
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
      simpa [ι, Fintype.linearCombination_apply, smul_monomial, vU] using Finset.sum_attach S
        (fun m => monomial m ((bideterminant ℤ μ hμ (ssytFilling U)).coeff m))
    exact h1.trans (Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ U))
      fun m _ hm => by rw [notMem_support_iff.mp hm, map_zero]).symm
  have hΨvU : Ψ vU = Finsupp.single U 1 := by
    have hmem : vU ∈ P := by rw [Submodule.mem_comap, hιvU]; exact (standardBasis ℤ N hμ U).property
    have hp : proj vU = standardBasis ℤ N hμ U :=
      Subtype.ext (by simp [proj, (Submodule.Quotient.mk_eq_zero P).mpr hmem, hιvU])
    simp [Ψ, hp]
  have hT := congrArg (Finsupp.applyAddHom T) ((pi_eq_sum_univ' vU) ▸ hΨvU)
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
      ← map_bideterminant ℤ (Int.castRingHom R) μ hμ (ssytFilling U), coeff_map]
    simp [mul_comm]
  have hsum :
      ∑ m ∈ S, c T m • (∑ U : BoundedSSYT N μ,
        x U • bideterminant R μ hμ (ssytFilling U)).coeff m = x T := by
    simp_rw [hcoeff, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← smul_assoc, smul_eq_mul, ← Finset.sum_smul, hc]
    simp
  rw [← hsum]
  exact A.sum_mem fun m _ => A.zsmul_mem (hx m) (c T m)

end TauCeti.DualWeylModule
