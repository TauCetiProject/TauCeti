/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.TrivialAction
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Direct limits of continuation systems with coefficients acted on trivially

Let `S` be a continuation system (`TauCeti.ContinuationSystem`) of twisting cocycles over a
differential graded algebra `A` with an augmentation `ε : A → R`, and let `ℳ` be a differential
graded right module on which `A` acts through `ε`, `α · a = ε(a) α`. Its classical system
`S.map ε` (`TauCeti.ContinuationSystem.map`) consists of the free complexes `R ⊗ ⟨P i⟩` of the
augmented cocycles, with the augmented continuation maps. This file shows that if every class of
the classical system with coefficients in `R` is killed by some transition map, then some
transition map out of every index is zero on the cohomology of `S` with coefficients in `ℳ`, in
every degree (`TauCeti.ContinuationSystem.exists_homologyFunctor_map_eq_zero_of_augmentation`).
So the direct limit vanishes
(`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_of_augmentation`). No bound on
the cohomology of `ℳ` or on the indices of the generators is needed, unlike in the vanishing
theorems through the index spectral sequence
(`TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_of_cohomologyGrading_eq_bot`).

For instance, for the Floer complexes of the ball `D²ⁿ` and the coefficients
`𝓕 = ⊕_{k ∈ ℤ} ℤ[k]`, on which the loops act through the augmentation, the cohomology of `𝓕` is
bounded on neither side, so the index spectral sequence, whose second page is zero, does not
determine the direct limit; the vanishing of the classical `SH_*(D²ⁿ)` does.

The proof constructs null-homotopies. A cocycle with scalar entries, over the ground ring `R` with
its trivial grading and zero differential, has entries `m x y` only for `ind y + 1 = ind x`, and
its matrix squares to zero (`TauCeti.TwistingCocycle.sum_m_mul_m_of_trivialGrading`); a
continuation cocycle `ν` has entries only between generators of equal index and intertwines the
two matrices, `m ν = ν m'` (`TauCeti.ContinuationCocycle.sum_m_mul_ν_of_trivialGrading`). A
parametrized cocycle from `0` to `Ψ` is a matrix `G` with entries only for `ind y = ind x + 1` and
`Ψ = m G + G m'`. Such a `G` is built one generator `x` of `P i` at a time, in increasing order of
the index, each step passing to a later index of the system:

* if the rows `G z` are built for the generators `z` of index below that of `x`, the row
  `c = Ψ x - Σ_z m x z G z` is a cocycle of the classical complex with coefficients in `R`;
* some transition map `μ` kills its class, so `c μ` is the classical differential of a row `v`;
* replacing `Ψ` by `Ψ μ` and `G` by `G μ` keeps the rows already built, and `v` is the new row
  of `x`.

So some continuation cocycle `S.ν (i ≤ k)` of the classical system is joined to zero by a
parametrized cocycle (`TauCeti.ContinuationSystem.exists_parametrizedCocycle_zero`). Its image in
`A` through the unit is a parametrized cocycle between matrices acting on `ℳ` as the continuation
cocycle of `S` and zero do, which is a null-homotopy of the transition map on the twisted complexes
of `ℳ` (`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfOpSmulEq`).

## Main results

* `TauCeti.ContinuationSystem.exists_parametrizedCocycle_zero`: for a system of cocycles with
  scalar entries whose classes with coefficients in `R` are all killed by transition maps, every
  index has a transition cocycle joined to zero by a parametrized cocycle.
* `TauCeti.ContinuationSystem.exists_homologyFunctor_map_eq_zero_of_augmentation`: with
  coefficients acted on through an augmentation, some transition map out of every index is zero on
  cohomology when the classical system kills its classes.
* `TauCeti.ContinuationSystem.isZero_of_isColimit_homologyFunctor_of_augmentation`: the direct limit
  then vanishes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3, Theorem 3.49.
-/

public section

open CategoryTheory Limits MulOpposite

namespace TauCeti

universe w uR uA uM uP

/-! ### Vectors and matrices with scalar entries -/

section Scalar

variable {R : Type uR} [CommRing R] {P : Type uP} {Q : Type uP} [Fintype P] [Fintype Q]
  {ind : P → ℤ} {indQ : Q → ℤ}

/-- The twisted differential with coefficients in the ground ring, with its trivial grading and
zero differential, is the product of a row with the matrix. -/
private theorem twistedDifferential_ring_apply (m : P → P → R) (c : P → R) (y : P) :
    twistedDifferential m (trivialGrading R R) (0 : R →ₗ[R] R) c y = ∑ x, c x * m x y := by
  simp

omit [Fintype Q] in
/-- The continuation map with coefficients in the ground ring is the product of a row with the
matrix. -/
private theorem continuationMap_ring_apply (ν : P → Q → R) (c : P → R) (y : Q) :
    continuationMap R R ν c y = ∑ x, c x * ν x y := by
  simp [continuationMap_apply]

omit [Fintype Q] in
/-- Reassociating a product of a row, a matrix and a column, `Matrix.dotProduct_mulVec` written
with sums. -/
private theorem sum_sum_mul_mul_eq {S : Type*} [Fintype S] (a : P → R) (b : P → S → R)
    (c : S → R) : ∑ w, (∑ z, a z * b z w) * c w = ∑ z, a z * ∑ w, b z w * c w := by
  simpa [dotProduct, Matrix.vecMul, Matrix.mulVec] using
    (Matrix.dotProduct_mulVec a (Matrix.of b) c).symm

/-! ### Null-homotopies built row by row -/

variable {mP : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) P ind}
  {mQ : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) Q indQ}

/-- A matrix `G` with entries only for `indQ y = ind x + 1` satisfies `Ψ = mP G + G mQ` on the
rows of `T`: a null-homotopy of `Ψ` on these rows. -/
private def IsRowHomotopy (Ψ : ContinuationCocycle mP mQ) (T : Finset P) (G : P → Q → R) : Prop :=
  (∀ x y, indQ y ≠ ind x + 1 → G x y = 0) ∧
    ∀ x ∈ T, ∀ y, Ψ.ν x y = ∑ z, mP.m x z * G z y + ∑ z, G x z * mQ.m z y

/-- The rows of a null-homotopy survive composition on the right with a continuation cocycle. -/
private theorem IsRowHomotopy.comp {S : Type uP} [Fintype S] {indS : S → ℤ}
    {mS : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) S indS}
    {Ψ : ContinuationCocycle mP mQ} {T : Finset P} {G : P → Q → R} (hG : IsRowHomotopy Ψ T G)
    (μ : ContinuationCocycle mQ mS) :
    IsRowHomotopy (Ψ.comp (isDGAlgebra_trivialGrading R) μ) T fun x y ↦ ∑ w, G x w * μ.ν w y := by
  refine ⟨fun x y hxy ↦ Finset.sum_eq_zero fun w _ ↦ ?_, fun x hx y ↦ ?_⟩
  · by_cases hw : indQ w = ind x + 1
    · rw [μ.ν_eq_zero_of_ne_of_trivialGrading (by omega), mul_zero]
    · rw [hG.1 x w hw, zero_mul]
  · have h2 : ∑ w, (∑ u, G x u * mQ.m u w) * μ.ν w y =
        ∑ w, (∑ u, G x u * μ.ν u w) * mS.m w y := by
      rw [sum_sum_mul_mul_eq, sum_sum_mul_mul_eq]
      simp_rw [μ.sum_m_mul_ν_of_trivialGrading]
    simp only [ContinuationCocycle.comp_ν, Matrix.mul_apply, Matrix.of_apply, hG.2 x hx, add_mul,
      Finset.sum_add_distrib, sum_sum_mul_mul_eq (mP.m x), h2]

/-- A null-homotopy on all rows is a parametrized cocycle from the zero continuation cocycle. -/
private def IsRowHomotopy.parametrizedCocycle {Ψ : ContinuationCocycle mP mQ} {G : P → Q → R}
    (hG : IsRowHomotopy Ψ Finset.univ G) : ParametrizedCocycle 0 Ψ where
  h := G
  mem_graded x y := by
    by_cases hy : indQ y = ind x + 1
    · exact (mem_trivialGrading_iff R R).2 (Or.inl (by omega))
    · exact (mem_trivialGrading_iff R R).2 (Or.inr (hG.1 x y hy))
  parametrized x y := by
    have hm (z : P) : (ind x - ind z).negOnePow • (mP.m x z * G z y) = -(mP.m x z * G z y) := by
      by_cases hz : ind z + 1 = ind x
      · rw [show ind x - ind z = 1 by omega, Int.negOnePow_one, Units.neg_smul, one_smul]
      · rw [mP.m_eq_zero_of_add_one_ne_of_trivialGrading hz]
        simp
    have hG' (z : Q) : (ind x - indQ z).negOnePow • (G x z * mQ.m z y) = -(G x z * mQ.m z y) := by
      by_cases hz : indQ z = ind x + 1
      · rw [show ind x - indQ z = -1 by omega, Int.negOnePow_neg, Int.negOnePow_one,
          Units.neg_smul, one_smul]
      · rw [hG.1 x z hz]
        simp
    simp only [LinearMap.zero_apply, ContinuationCocycle.zero_ν, Pi.zero_apply, sub_zero, hm, hG',
      Finset.sum_neg_distrib, hG.2 x (Finset.mem_univ x) y]
    abel

/-- **The defect row of a generator.** If `G` is a null-homotopy of `Ψ` on the rows of every
generator of index below that of `x`, the defect `Ψ x - Σ_z mP x z G z` of the row of `x` is a
cocycle of degree `-ind x` of the classical complex of `mQ` with coefficients in the ground
ring. -/
private theorem IsRowHomotopy.row_cocycle {Ψ : ContinuationCocycle mP mQ} {T : Finset P}
    {G : P → Q → R} (hG : IsRowHomotopy Ψ T G) {x : P} (hlt : ∀ z, ind z < ind x → z ∈ T) :
    (fun w ↦ Ψ.ν x w - ∑ z, mP.m x z * G z w) ∈
        twistedTotalGrading (trivialGrading R R) indQ (-ind x) ∧
      twistedDifferential mQ.m (trivialGrading R R) (0 : R →ₗ[R] R)
        (fun w ↦ Ψ.ν x w - ∑ z, mP.m x z * G z w) = 0 := by
  have hm (z : P) (hz : mP.m x z ≠ 0) : ind z + 1 = ind x := by
    by_contra h
    exact hz (mP.m_eq_zero_of_add_one_ne_of_trivialGrading h)
  refine ⟨mem_twistedTotalGrading_iff.2 fun w ↦ (mem_trivialGrading_iff R R).2 ?_, ?_⟩
  · by_cases hw : indQ w = ind x
    · exact Or.inl (by omega)
    · refine Or.inr ?_
      rw [Ψ.ν_eq_zero_of_ne_of_trivialGrading hw, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : mP.m x z = 0
      · rw [hz, zero_mul]
      · rw [hG.1 z w (by have := hm z hz; omega), mul_zero]
  -- On the rows `z` below `x`, which lie in `T`, `Ψ z` is given by the null-homotopy; the terms
  -- `mP mP G` vanish and the terms `mP G mQ` cancel.
  have hrow (y : Q) (z : P) : mP.m x z * Ψ.ν z y =
      mP.m x z * (∑ u, mP.m z u * G u y + ∑ w, G z w * mQ.m w y) := by
    by_cases hz : mP.m x z = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [hG.2 z (hlt z (by have := hm z hz; omega)) y]
  have hmm (y : Q) : ∑ z, mP.m x z * ∑ u, mP.m z u * G u y = 0 := by
    rw [← sum_sum_mul_mul_eq]
    simp [mP.sum_m_mul_m_of_trivialGrading]
  funext y
  rw [twistedDifferential_ring_apply, Pi.zero_apply]
  simp only [sub_mul, Finset.sum_sub_distrib, sum_sum_mul_mul_eq (fun z ↦ mP.m x z)]
  rw [← Ψ.sum_m_mul_ν_of_trivialGrading]
  simp only [hrow, mul_add, Finset.sum_add_distrib, hmm, zero_add, sub_self]

/-- **Extending a null-homotopy by one row.** Let `G` be a null-homotopy of `Ψ` on the rows of
`T`, and `x ∉ T` a generator of index at least that of every generator of `T`. If the defect row of
`x`, carried along a continuation cocycle `μ`, is the classical differential `v mS` of a row `v` of
the right degree, then `G μ`, with the row of `x` replaced by `v`, is a null-homotopy of `Ψ μ` on
the rows of `insert x T`. -/
private theorem IsRowHomotopy.insert [DecidableEq P] {S : Type uP} [Fintype S] {indS : S → ℤ}
    {mS : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) S indS}
    {Ψ : ContinuationCocycle mP mQ} {T : Finset P} {G : P → Q → R} (hG : IsRowHomotopy Ψ T G)
    {x : P} (hxT : x ∉ T) (hle : ∀ z ∈ T, ind z ≤ ind x) (μ : ContinuationCocycle mQ mS)
    {v : S → R} (hv0 : ∀ y, indS y ≠ ind x + 1 → v y = 0)
    (hv : ∀ y, ∑ w, v w * mS.m w y = ∑ w, (Ψ.ν x w - ∑ z, mP.m x z * G z w) * μ.ν w y) :
    IsRowHomotopy (Ψ.comp (isDGAlgebra_trivialGrading R) μ) (insert x T)
      fun z y ↦ if z = x then v y else ∑ w, G z w * μ.ν w y := by
  refine ⟨fun z y hzy ↦ ?_, fun z hz y ↦ ?_⟩
  · dsimp only
    split_ifs with hz
    · exact hv0 y (by rw [← hz]; exact hzy)
    · exact (hG.comp μ).1 z y hzy
  -- In the row of a generator `z` of index at most that of `x`, the rows met in `mP G'` have index
  -- one less, so they are not the new row `x`.
  have hrows (z : P) (hzx : ind z ≤ ind x) (y : S) :
      ∑ u, mP.m z u * (if u = x then v y else ∑ w, G u w * μ.ν w y) =
        ∑ u, mP.m z u * ∑ w, G u w * μ.ν w y := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : mP.m z u = 0
    · rw [hu, zero_mul, zero_mul]
    · have : ind u + 1 = ind z := by
        by_contra h
        exact hu (mP.m_eq_zero_of_add_one_ne_of_trivialGrading h)
      have hux : u ≠ x := by
        rintro rfl
        omega
      simp only [hux, ↓reduceIte]
  rcases Finset.mem_insert.1 hz with rfl | hzT
  · simp only [↓reduceIte, hrows z le_rfl, hv]
    simp only [sub_mul, Finset.sum_sub_distrib, sum_sum_mul_mul_eq (fun u ↦ mP.m z u),
      ContinuationCocycle.comp_ν, Matrix.mul_apply, Matrix.of_apply]
    abel
  · have hzx : z ≠ x := by
      rintro rfl
      exact hxT hzT
    simp only [hzx, ↓reduceIte, hrows z (hle z hzT)]
    exact (hG.comp μ).2 z hzT y

end Scalar

/-! ### Continuation systems of cocycles with scalar entries -/

namespace ContinuationSystem

section Scalar

variable {R : Type uR} [CommRing R] {ι : Type w} [Preorder ι]
  (S : ContinuationSystem.{w, uR, uR, uP} (trivialGrading R R) (0 : R →ₗ[R] R)
    (isDGAlgebra_trivialGrading R) ι)

/-- The hypothesis of this section: with coefficients in the ground ring, every class of the
system is killed by a transition map. -/
private abbrev KillsClasses : Prop :=
  ∀ (n : ℤ) (k : ι)
    (c : (S.homologyFunctor (isDGAlgebra_trivialGrading R).isDGRightModule n).obj k),
    ∃ j, ∃ g : k ⟶ j,
      (S.homologyFunctor (isDGAlgebra_trivialGrading R).isDGRightModule n).map g c = 0

/-- If a transition map kills the class of a cocycle `c` with coefficients in the ground ring, the
image of `c` under it is the twisted differential of a vector of one degree less. -/
private theorem exists_twistedDifferential_eq_continuationMap (hcl : S.KillsClasses) {k : ι}
    {n : ℤ} (c : S.P k → R) (hcn : c ∈ twistedTotalGrading (trivialGrading R R) (S.ind k) n)
    (hDc : twistedDifferential (S.m k).m (trivialGrading R R) (0 : R →ₗ[R] R) c = 0) :
    ∃ j, ∃ g : k ⟶ j, ∃ v ∈ twistedTotalGrading (trivialGrading R R) (S.ind j) (n - 1),
      twistedDifferential (S.m j).m (trivialGrading R R) (0 : R →ₗ[R] R) v =
        continuationMap R R (S.ν (leOfHom g)).ν c := by
  set hR := (isDGAlgebra_trivialGrading R).isDGRightModule
  set x := (twistedCochainComplexXEquiv (S.m k).mem_graded (S.m k).twisting hR n).symm ⟨c, hcn⟩
  have hxc : (twistedCochainComplexXEquiv (S.m k).mem_graded (S.m k).twisting hR n x : S.P k → R) =
      c := by
    simp [x]
  have hx : ((S.m k).twistedCochainComplex 0 hR).d n (n + 1) x = 0 :=
    (twistedCochainComplex_d_eq_zero_iff _ _ _ rfl x).2 (by rw [hxc, hDc])
  obtain ⟨j, g, hg⟩ := hcl n k (((S.m k).twistedCochainComplex 0 hR).homologyπ n
    (((S.m k).twistedCochainComplex 0 hR).moduleCatCyclesMk x (n + 1) (by simp) hx))
  -- The map of the functor is the map induced by the continuation map, restated on the homology
  -- objects themselves.
  have hg' : (HomologicalComplex.homologyMap ((S.ν (leOfHom g)).continuationHom hR) n).hom
      ((((S.m k).twistedCochainComplex 0 hR).homologyπ n).hom
        (((S.m k).twistedCochainComplex 0 hR).moduleCatCyclesMk x (n + 1) (by simp) hx)) = 0 := by
    rw [← homologyFunctor_map]
    exact hg
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    HomologicalComplex.moduleCat_homologyπ_eq_zero_iff _
      (by simp : (ComplexShape.up ℤ).prev n = n - 1)] at hg'
  obtain ⟨v, hv⟩ := hg'
  have hv' := congrArg (((S.m j).twistedCochainComplex 0 hR).iCycles n) hv
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at hv'
  refine ⟨j, g, _, (twistedCochainComplexXEquiv (S.m j).mem_graded (S.m j).twisting hR
    (n - 1) v).property, ?_⟩
  have := congrArg (fun y ↦ (twistedCochainComplexXEquiv (S.m j).mem_graded (S.m j).twisting hR n
    y : S.P j → R)) hv'
  simp only [twistedCochainComplexXEquiv_d_of_add_one_eq _ _ _ (by simp : n - 1 + 1 = n),
    ContinuationCocycle.continuationHom_f_apply, hxc] at this
  exact this

/-- **Adding a row to a null-homotopy.** Let `Ψ : S.m i → S.m k` be a continuation cocycle joined
to `S.ν (i ≤ k)`, with a null-homotopy `G` on the rows of `T`, and let `x ∉ T` be a generator such
that `T` contains every generator of smaller index and none of larger index. Then at a later index
`k'` there is a continuation cocycle joined to `S.ν (i ≤ k')` with a null-homotopy on the rows of
`insert x T`. -/
private theorem exists_isRowHomotopy_insert (hcl : S.KillsClasses) {i k : ι} (hik : i ≤ k)
    (Ψ : ContinuationCocycle (S.m i) (S.m k)) (hΨ : Nonempty (ParametrizedCocycle (S.ν hik) Ψ))
    {T : Finset (S.P i)} {G : S.P i → S.P k → R} (hG : IsRowHomotopy Ψ T G) {x : S.P i}
    (hxT : x ∉ T) (hlt : ∀ z, S.ind i z < S.ind i x → z ∈ T)
    (hle : ∀ z ∈ T, S.ind i z ≤ S.ind i x) :
    ∃ k', ∃ hik' : i ≤ k', ∃ Ψ' : ContinuationCocycle (S.m i) (S.m k'), ∃ G' : S.P i → S.P k' → R,
      Nonempty (ParametrizedCocycle (S.ν hik') Ψ') ∧ IsRowHomotopy Ψ' (insert x T) G' := by
  classical
  obtain ⟨hcn, hDc⟩ := hG.row_cocycle hlt
  obtain ⟨j, g, v, hvn, hv⟩ := S.exists_twistedDifferential_eq_continuationMap hcl _ hcn hDc
  obtain ⟨η⟩ := hΨ
  obtain ⟨ηc⟩ := S.nonempty_comp hik (leOfHom g)
  refine ⟨j, hik.trans (leOfHom g), Ψ.comp (isDGAlgebra_trivialGrading R) (S.ν (leOfHom g)), _,
    ⟨ηc.symm.trans (η.compRight (isDGAlgebra_trivialGrading R) (S.ν (leOfHom g)))⟩,
    hG.insert (v := v) hxT hle (S.ν (leOfHom g)) (fun y hy ↦ ?_) fun y ↦ ?_⟩
  · exact ((mem_trivialGrading_iff R R).1 (mem_twistedTotalGrading_iff.1 hvn y)).resolve_left
      (by omega)
  · have hvy := congrFun hv y
    rwa [twistedDifferential_ring_apply, continuationMap_ring_apply] at hvy

/-- **Null-homotopies on all rows.** If every class of the system with coefficients in the ground
ring is killed by a transition map, then every index `i` has a later index `k` with a continuation
cocycle joined to `S.ν (i ≤ k)` and a null-homotopy on all of its rows: add the generators of
`P i` one at a time, each of minimal index among those not yet added. -/
private theorem exists_isRowHomotopy_univ (hcl : S.KillsClasses) (i : ι) :
    ∃ k, ∃ hik : i ≤ k, ∃ Ψ : ContinuationCocycle (S.m i) (S.m k), ∃ G : S.P i → S.P k → R,
      Nonempty (ParametrizedCocycle (S.ν hik) Ψ) ∧ IsRowHomotopy Ψ Finset.univ G := by
  classical
  suffices H : ∀ (N : ℕ) (T : Finset (S.P i)), (Finset.univ \ T).card = N →
      (∀ z ∈ T, ∀ w, S.ind i w < S.ind i z → w ∈ T) →
      (∃ k, ∃ hik : i ≤ k, ∃ Ψ : ContinuationCocycle (S.m i) (S.m k), ∃ G : S.P i → S.P k → R,
        Nonempty (ParametrizedCocycle (S.ν hik) Ψ) ∧ IsRowHomotopy Ψ T G) →
      ∃ k, ∃ hik : i ≤ k, ∃ Ψ : ContinuationCocycle (S.m i) (S.m k), ∃ G : S.P i → S.P k → R,
        Nonempty (ParametrizedCocycle (S.ν hik) Ψ) ∧ IsRowHomotopy Ψ Finset.univ G from
    H _ ∅ rfl (by simp) ⟨i, le_rfl, S.ν le_rfl, 0, ⟨ParametrizedCocycle.ofEq rfl⟩,
      fun _ _ _ ↦ rfl, by simp⟩
  intro N
  induction N with
  | zero =>
    intro T hT _ hex
    obtain rfl : T = Finset.univ := Finset.univ_subset_iff.1
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hT))
    exact hex
  | succ N ih =>
    rintro T hT hTd ⟨k, hik, Ψ, G, hΨ, hG⟩
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (Finset.univ \ T) (S.ind i)
      (Finset.card_pos.1 (by omega))
    have hxT : x ∉ T := (Finset.mem_sdiff.1 hx).2
    have hlt (z : S.P i) (hz : S.ind i z < S.ind i x) : z ∈ T := by
      by_contra hzT
      exact (hmin z (Finset.mem_sdiff.2 ⟨Finset.mem_univ z, hzT⟩)).not_gt hz
    have hle (z : S.P i) (hz : z ∈ T) : S.ind i z ≤ S.ind i x := by
      by_contra h
      exact hxT (hTd z hz x (not_le.1 h))
    obtain ⟨k', hik', Ψ', G', hΨ', hG'⟩ :=
      S.exists_isRowHomotopy_insert hcl hik Ψ hΨ hG hxT hlt hle
    refine ih (insert x T) ?_ (fun z hz w hw ↦ ?_) ⟨k', hik', Ψ', G', hΨ', hG'⟩
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hx, hT, Nat.add_sub_cancel]
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Finset.mem_insert_of_mem (hlt w hw)
      · exact Finset.mem_insert_of_mem (hTd z hz w hw)

/-- **Some transition cocycle of a scalar system is joined to zero.** Let `S` be a continuation
system of cocycles with scalar entries, over the ground ring with its trivial grading and zero
differential, such as the classical system of augmented cocycles. If every class of its cohomology
with coefficients in the ground ring is killed by a transition map, then every index `i` has a
later index `k` such that `S.ν (i ≤ k)` is joined to the zero continuation cocycle by a
parametrized cocycle. Its continuation maps are then null-homotopic with every coefficient
module. -/
theorem exists_parametrizedCocycle_zero
    (hcl : ∀ (n : ℤ) (k : ι)
      (c : (S.homologyFunctor (isDGAlgebra_trivialGrading R).isDGRightModule n).obj k),
      ∃ j, ∃ g : k ⟶ j,
        (S.homologyFunctor (isDGAlgebra_trivialGrading R).isDGRightModule n).map g c = 0)
    (i : ι) : ∃ k, ∃ hik : i ≤ k, Nonempty (ParametrizedCocycle (S.ν hik) 0) := by
  obtain ⟨k, hik, Ψ, G, ⟨η⟩, hG⟩ := S.exists_isRowHomotopy_univ hcl i
  exact ⟨k, hik, ⟨η.trans hG.parametrizedCocycle.symm⟩⟩

end Scalar

/-! ### Coefficients acted on through an augmentation -/

section Augmentation

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM) {ι : Type w} [Preorder ι]
  (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) (e : DGAlgAugmentation h)

/-- **Some transition map out of every index is zero, with coefficients acted on through an
augmentation, when the classical system kills its classes.** Let `ε` be an augmentation of `A` and
`ℳ` a DG right module on which `a` acts by `ε(a)`. If every class of the classical system `S.map ε`
with coefficients in `R` is killed by a transition map, then every index `i` has a transition map
`i ⟶ j` which is zero on the cohomology of `S` with coefficients in `ℳ` in every degree. No bound
on the cohomology of `ℳ` is needed, so this applies to coefficients such as `⊕_{k ∈ ℤ} R[k]`. -/
theorem exists_homologyFunctor_map_eq_zero_of_augmentation
    (hcl : ∀ (n : ℤ) (k : ι)
      (c : ((S.map e).homologyFunctor (isDGAlgebra_trivialGrading R).isDGRightModule n).obj k),
      ∃ j, ∃ g : k ⟶ j,
        ((S.map e).homologyFunctor (isDGAlgebra_trivialGrading R).isDGRightModule n).map g c = 0)
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) (i : ι) :
    ∃ j, ∃ g : i ⟶ j, ∀ n, (S.homologyFunctor hM n).map g = 0 := by
  -- The cocycles of `S.map e` are by definition the images `(S.m i).map e` and
  -- `(S.ν hik).map e` (`TauCeti.ContinuationSystem.map_m`, `TauCeti.ContinuationSystem.map_ν`), and
  -- the parametrized cocycles below are typed by them.
  obtain ⟨k, hik, ⟨η⟩⟩ := (S.map e).exists_parametrizedCocycle_zero hcl i
  -- The scalar cocycles, read back in `A` through the unit, act on `ℳ` as those of `S` do.
  have hact (a : A) (α : M) : op a • α = op (h.unitHom (e a)) • α := by
    rw [hε, IsDGAlgebra.unitHom_apply, ← MulOpposite.algebraMap_apply, algebraMap_smul]
  set ν'' := ((S.ν hik).map e).map h.unitHom
  have hν'' : Homotopy (ν''.continuationHom hM) 0 :=
    ((η.map h.unitHom).homotopy hM).symm.trans
      (.ofEq (by rw [ContinuationCocycle.map_zero, ContinuationCocycle.continuationHom_zero]; rfl))
  let isoI := (S.m i).twistedCochainComplexIsoOfOpSmulEq hM
    (m' := ((S.m i).map e).map h.unitHom) fun x y α ↦ by
      rw [TwistingCocycle.map_m, TwistingCocycle.map_m]
      exact hact _ α
  let isoK := (S.m k).twistedCochainComplexIsoOfOpSmulEq hM
    (m' := ((S.m k).map e).map h.unitHom) fun x y α ↦ by
      rw [TwistingCocycle.map_m, TwistingCocycle.map_m]
      exact hact _ α
  -- Through the identity of the underlying vectors, the transition map is that of `ν''`.
  have hcomm : (S.ν hik).continuationHom hM = isoI.hom ≫ ν''.continuationHom hM ≫ isoK.inv := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ termHom_ext fun x ↦ ?_
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, isoI, isoK,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfOpSmulEq_inv_f_apply,
      ContinuationCocycle.continuationHom_f_apply,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfOpSmulEq_hom_f_apply]
    funext y
    simp only [continuationMap_apply, ν'', ContinuationCocycle.map_ν, ← hact]
  refine ⟨k, homOfLE hik, fun n ↦ ?_⟩
  have hhom : Homotopy ((S.ν hik).continuationHom hM) 0 :=
    (Homotopy.ofEq hcomm).trans (((hν''.compRight isoK.inv).compLeft isoI.hom).trans
      (.ofEq (by simp)))
  exact (hhom.homologyMap_eq n).trans (HomologicalComplex.homologyMap_zero _ _ _)

/-- **The direct limit vanishes with coefficients acted on through an augmentation when the
classical system kills its classes.** If every class of the classical system `S.map ε` with
coefficients in `R` is killed by a transition map, then every colimit of the cohomology of `S` with
coefficients in a module on which `a` acts by `ε(a)` is zero, in every degree and with no bound on
the cohomology of the coefficients. -/
theorem isZero_of_isColimit_homologyFunctor_of_augmentation
    (hcl : ∀ (n : ℤ) (k : ι)
      (c : ((S.map e).homologyFunctor (isDGAlgebra_trivialGrading R).isDGRightModule n).obj k),
      ∃ j, ∃ g : k ⟶ j,
        ((S.map e).homologyFunctor (isDGAlgebra_trivialGrading R).isDGRightModule n).map g c = 0)
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) {n : ℤ} {c : Cocone (S.homologyFunctor hM n)}
    (hc : IsColimit c) : IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun i ↦ ?_
  -- Every leg factors through a transition map which is zero.
  obtain ⟨j, g, hg⟩ := S.exists_homologyFunctor_map_eq_zero_of_augmentation hM e hcl hε i
  rw [Category.comp_id, comp_zero, ← c.w g, hg n, zero_comp]

end Augmentation

end ContinuationSystem

end TauCeti
