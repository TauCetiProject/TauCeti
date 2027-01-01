/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.Int
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Integer relations between finite families in an abelian group

Let `r` be a family in an abelian group `E`, indexed by a finite type `n`, and `L` a subgroup.
The integer vectors `m` with `∑ⱼ mⱼ rⱼ ∈ L` are the preimage of `L` under
`Fintype.linearCombination ℤ r`, whose range is `ℤ·r`, so their index in `ℤⁿ` is
`[ℤ·r : ℤ·r ∩ L]` (`AddSubgroup.index_comap`). When that index is finite, the Smith normal form
(`Submodule.smithNormalForm`) gives them a basis indexed by `n`, and the absolute value of its
determinant is the index (`Submodule.natAbs_det_basis_change`).

For a second finite family `b`, in a torsion-free group, the pairs `(m, e)` with
`∑ⱼ mⱼ rⱼ = ∑ₖ eₖ bₖ` are the kernel of a map onto a finitely generated torsion-free group, which
is free, so they form a direct summand of `ℤⁿ × ℤᵏ`
(`LinearMap.isComplemented_ker_of_surjective`). A projection onto it gives integer matrices `U`
and `F` whose rows are such relations, with `|det U| = [ℤ·r : ℤ·r ∩ ℤ·b]`, and integer matrices
`Y₁`, `Y₂` with `U * Y₁ + F * Y₂ = 1`.

## Main results

* `AddSubgroup.index_dvd_det`, `Subgroup.index_dvd_det`: if `n` elements generate an abelian group,
  then the index of a subgroup divides the determinant of every square matrix of relations modulo
  that subgroup.
* `Submodule.exists_basis_comap_natAbs_det_eq_relIndex`: if `[ℤ·r : ℤ·r ∩ L]` is finite, the
  integer vectors `m` with `∑ⱼ mⱼ rⱼ ∈ L` have a basis indexed by `n` whose determinant has
  absolute value `[ℤ·r : ℤ·r ∩ L]`.
* `Submodule.exists_natAbs_det_eq_relIndex_mul_add_mul_eq_one`: in a torsion-free group, if
  `[ℤ·r : ℤ·r ∩ ℤ·b]` is finite, there are integer relation matrices `U` and `F` with
  `|det U| = [ℤ·r : ℤ·r ∩ ℤ·b]` and `U * Y₁ + F * Y₂ = 1` for integer matrices `Y₁` and `Y₂`.
-/

public section

open Matrix Module

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The index divides the determinant of relations.** Let the finite family `r` generate an
abelian group, and let the rows of the square integer matrix `A` be relations of `r` modulo a
subgroup `L`. Then the index of `L` divides the determinant of `A`. If `L` has infinite index, then
its index is `0` by convention, and the statement says that `A.det = 0`. -/
theorem AddSubgroup.index_dvd_det {E : Type*} [AddCommGroup E] (L : AddSubgroup E) {r : n → E}
    (hr : AddSubgroup.closure (Set.range r) = ⊤) {A : Matrix n n ℤ}
    (hA : ∀ i, ∑ j, A i j • r j ∈ L) : (L.index : ℤ) ∣ A.det := by
  let f := (Fintype.linearCombination ℤ r).toAddMonoidHom
  have hf : Function.Surjective f := by
    rw [← AddMonoidHom.range_eq_top, ← LinearMap.range_toAddSubgroup,
      Fintype.range_linearCombination, ← hr, Submodule.span_int_eq_addSubgroupClosure]
  rw [← AddSubgroup.index_comap_of_surjective L hf, ← A.det_transpose, Int.natCast_dvd,
    ← Aᵀ.natCard_quotient_range_mulVecLin_eq_natAbs_det]
  refine AddSubgroup.index_dvd_of_le (H := (LinearMap.range Aᵀ.mulVecLin).toAddSubgroup) ?_
  rintro _ ⟨x, rfl⟩
  have : f (Aᵀ.mulVecLin x) = ∑ i, x i • ∑ j, A i j • r j := by
    simp only [f, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply, mulVecLin_apply,
      mulVec, dotProduct, transpose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  exact AddSubgroup.mem_comap.2 (this ▸ sum_mem fun i _ ↦ zsmul_mem (hA i) _)

/-- **The index divides the determinant of relations**, in multiplicative notation. Let the finite
family `g` generate a commutative group, and let the rows of the square integer matrix `A` be
relations of `g` modulo a subgroup `N`. Then the index of `N` divides the determinant of `A`. -/
theorem Subgroup.index_dvd_det {G : Type*} [CommGroup G] (N : Subgroup G) {g : n → G}
    (hg : Subgroup.closure (Set.range g) = ⊤) {A : Matrix n n ℤ}
    (hA : ∀ i, ∏ j, g j ^ A i j ∈ N) : (N.index : ℤ) ∣ A.det := by
  rw [← N.index_toAddSubgroup]
  -- `hA` is the additive hypothesis, because sums and multiples in `Additive G` are by definition
  -- products and powers in `G`
  refine N.toAddSubgroup.index_dvd_det (r := fun j ↦ Additive.ofMul (g j)) ?_ hA
  have h := congrArg Subgroup.toAddSubgroup hg
  rw [Subgroup.toAddSubgroup_closure] at h
  -- the preimage of `Set.range g` under `Additive.toMul` is by definition the range of the family
  exact h

/-- **The lattice of integer relations.** Let `r` be a finite family in an abelian group and `L`
a subgroup with `[ℤ·r : ℤ·r ∩ L]` finite. The integer vectors `m` with `∑ⱼ mⱼ rⱼ ∈ L` form a
subgroup of `ℤⁿ` with a basis indexed by `n` whose determinant has absolute value
`[ℤ·r : ℤ·r ∩ L]`. -/
theorem Submodule.exists_basis_comap_natAbs_det_eq_relIndex {E : Type*} [AddCommGroup E]
    (L : Submodule ℤ E) (r : n → E)
    (hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup ≠ 0) :
    ∃ bP : Basis n ℤ (L.comap (Fintype.linearCombination ℤ r)),
      ((Pi.basisFun ℤ n).det ((↑) ∘ bP)).natAbs =
        L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup := by
  -- The relations have index `[ℤ·r : ℤ·r ∩ L]`, the index of `L` in the range of the map.
  have hP : (L.comap (Fintype.linearCombination ℤ r)).toAddSubgroup.index =
      L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup := by
    rw [← Fintype.range_linearCombination, LinearMap.range_toAddSubgroup,
      ← AddSubgroup.index_comap]
    -- `Submodule.comap` and `AddSubgroup.comap` give the same subgroup, by definition.
    rfl
  obtain ⟨k, snf⟩ := (L.comap (Fintype.linearCombination ℤ r)).smithNormalForm (Pi.basisFun ℤ n)
  have hk : k = Fintype.card n := snf.toAddSubgroup_index_ne_zero_iff.mp (hP ▸ hfin)
  refine ⟨snf.bN.reindex (Fintype.equivFinOfCardEq hk.symm).symm, ?_⟩
  -- The index of a subgroup of `ℤⁿ` is the order of the quotient, by definition.
  rw [natAbs_det_basis_change, ← hP]
  rfl

/-- **Integer relations between two finite families.** Let `r` and `b` be finite families in a
torsion-free abelian group, with `[ℤ·r : ℤ·r ∩ ℤ·b]` finite. There are integer matrices `U` and
`F` whose rows are relations `∑ⱼ Uᵢⱼ rⱼ = ∑ₖ Fᵢₖ bₖ`, with `|det U| = [ℤ·r : ℤ·r ∩ ℤ·b]` and
`U * Y₁ + F * Y₂ = 1` for integer matrices `Y₁` and `Y₂`. -/
theorem Submodule.exists_natAbs_det_eq_relIndex_mul_add_mul_eq_one {E κ : Type*}
    [AddCommGroup E] [Module.IsTorsionFree ℤ E] [Fintype κ] (r : n → E) (b : κ → E)
    (hfin : (span ℤ (Set.range b)).toAddSubgroup.relIndex
      (span ℤ (Set.range r)).toAddSubgroup ≠ 0) :
    ∃ (U Y₁ : Matrix n n ℤ) (F : Matrix n κ ℤ) (Y₂ : Matrix κ n ℤ),
      U.det.natAbs = (span ℤ (Set.range b)).toAddSubgroup.relIndex
        (span ℤ (Set.range r)).toAddSubgroup ∧
      (∀ i, ∑ j, U i j • r j = ∑ k, F i k • b k) ∧ U * Y₁ + F * Y₂ = 1 := by
  classical
  obtain ⟨bP, hdet⟩ := (span ℤ (Set.range b)).exists_basis_comap_natAbs_det_eq_relIndex r hfin
  -- The relations `(m, e)`, with `∑ mⱼ rⱼ = ∑ eₖ bₖ`, form a direct summand of `ℤⁿ × ℤᵏ`.
  let Φ := (Fintype.linearCombination ℤ r).coprod (-Fintype.linearCombination ℤ b)
  have : Module.Free ℤ (LinearMap.range Φ) := Module.free_of_finite_type_torsion_free'
  obtain ⟨Q, hQ⟩ := LinearMap.isComplemented_ker_of_surjective Φ.rangeRestrict
    Φ.surjective_rangeRestrict
  have hker {v : (n → ℤ) × (κ → ℤ)} : v ∈ LinearMap.ker Φ.rangeRestrict ↔
      Fintype.linearCombination ℤ r v.1 = Fintype.linearCombination ℤ b v.2 := by
    rw [LinearMap.ker_rangeRestrict, LinearMap.mem_ker]
    simp [Φ, add_neg_eq_zero]
  let pr := (LinearMap.ker Φ.rangeRestrict).projectionOnto Q hQ
  have hρ (v) : (pr v : (n → ℤ) × (κ → ℤ)).1 ∈
      (span ℤ (Set.range b)).comap (Fintype.linearCombination ℤ r) := by
    rw [mem_comap, hker.mp (pr v).property, Fintype.linearCombination_apply]
    exact sum_mem fun j _ ↦ zsmul_mem (subset_span (Set.mem_range_self j)) _
  -- `c v` is the coordinate vector in `bP` of the first component of the projection of `v`.
  let ρ := LinearMap.codRestrict _ (LinearMap.fst ℤ _ _ ∘ₗ (LinearMap.ker _).subtype ∘ₗ pr) hρ
  let c := bP.equivFun.toLinearMap ∘ₗ ρ
  choose F hF using fun i ↦ (mem_span_range_iff_exists_fun ℤ).mp (bP i).property
  have hc (i : n) : c ((bP i : n → ℤ), F i) = Pi.single i 1 := by
    have hv : ((bP i : n → ℤ), F i) ∈ LinearMap.ker Φ.rangeRestrict := by
      rw [hker, ← hF i, Fintype.linearCombination_apply]
    have hpr : pr ((bP i : n → ℤ), F i) = ⟨_, hv⟩ := projectionOnto_apply_left hQ ⟨_, hv⟩
    -- `ρ v` is the first component of `pr v`, by definition of `codRestrict`.
    have h : ρ ((bP i : n → ℤ), F i) = bP i := by
      ext1
      exact congrArg (fun w : LinearMap.ker Φ.rangeRestrict ↦ (w : (n → ℤ) × (κ → ℤ)).1) hpr
    ext j
    simp [c, h, Basis.equivFun_self, Pi.single_apply, eq_comm]
  let Y₁ : Matrix n n ℤ := of fun j k ↦ c (Pi.single j 1, 0) k
  let Y₂ : Matrix κ n ℤ := of fun j k ↦ c (0, Pi.single j 1) k
  refine ⟨of fun i j ↦ (bP i : n → ℤ) j, Y₁, of F, Y₂, ?_, fun i ↦ ?_, ?_⟩
  · -- `Pi.basisFun_det` gives the determinant of the matrix with rows `bP i`, which is `U`.
    rw [← hdet, Pi.basisFun_det]
    rfl
  · simp only [Matrix.of_apply]
    rw [hF i, Fintype.linearCombination_apply]
  ext i k
  have hsplit : ((bP i : n → ℤ), F i) = ∑ j, (bP i : n → ℤ) j • ((Pi.single j 1 : n → ℤ), 0) +
      ∑ j, F i j • (0, (Pi.single j 1 : κ → ℤ)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have h := congrFun (hc i) k
  rw [hsplit, map_add, map_sum, map_sum] at h
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa [Matrix.mul_apply, Matrix.one_apply, Y₁, Y₂, Pi.single_apply, eq_comm] using h.symm
