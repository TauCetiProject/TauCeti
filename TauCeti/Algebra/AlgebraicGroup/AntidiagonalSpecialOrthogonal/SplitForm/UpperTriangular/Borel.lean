/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.SplitForm.Borel
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Even
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Geometry
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.BaseChange.Split
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.RootSubgroup
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SolvableOvergroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Quotient
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# The upper triangular Borel subgroup of `SO(q_l)` over every ring

Let `q_l` be the standard split form on `Rˡ` over a commutative ring `R`, with no assumption on `2`.
Its special orthogonal group scheme is `ker(det) ⊆ O(q_l)` for odd `l`, and the kernel of the
Dickson invariant for even `l = 2n ≥ 2`. This file proves that the upper triangular subgroup is a
Borel subgroup of `SO(q_l)` over `R` (`TauCeti.HopfIdeal.IsBorelOver`): it is smooth over `R`, and
on every geometric fibre, in every characteristic, it is maximal among the smooth connected solvable
closed subgroups. The same holds in `ker(det) ⊆ O(q_l)` for every `l`.

Maximality is proved for closed subgroups `H` of `ker(det) ⊆ O(q_l)` over an algebraically closed
field `k` that contain the upper triangular subgroup `B` and are reduced, connected and solvable.
The weights of the diagonal torus on `kˡ` are pairwise distinct, so by the Lie--Kolchin theorem `H`
preserves a full flag of coordinate subspaces
(`TauCeti.GeneralLinear.quotient_genericMatrix_eq_zero_of_single_mem`). Such a flag is stable under
the positive root subgroups, so the entry of `H` at `(a, b)` vanishes whenever a positive root
matrix takes the basis vector `e_a` to a vector with nonzero coordinate at `b`. Write
`i' = l - 1 - i`. The entries below the diagonal not reached in this way in every characteristic are
the following.

* The entries at `(b', b)`, for even `l`. The equations `q_l(g e_b) = 0` and
  `polar q_l (g e_b) (g e_{b'}) = 1` make `g_{b' b} g_{b b'}` an idempotent function on `H`, which
  vanishes at the identity, so it is zero because `H` is connected. Then `g_{b' b} = 0`.
* The entries at `(m, b)`, for odd `l` and `m` the middle index. Once the other entries vanish,
  `q_l(g e_b) = 0` reads `g_{m b}² = 0`, and `H` is reduced.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular`:

* `definingHopfIdeal_le_of_le`: a reduced connected solvable closed subgroup of
  `ker(det) ⊆ O(q_l)` containing the upper triangular subgroup is equal to it.
* `isBorelOver_orthogonalHopfIdeal`: the upper triangular subgroup of `ker(det) ⊆ O(q_l)`, which is
  `SO(q_l)` for odd `l`, is a Borel subgroup over every commutative ring.
* `isBorelOver_evenHopfIdeal`: the upper triangular subgroup of `SO(q_{2n})` is a Borel subgroup
  over every commutative ring.
* `orthogonalHopfIdeal_eq_splitFormBorelHopfIdeal`: when `2` is invertible, it is the Borel subgroup
  obtained from that of `SO_l^J` by the split-form isomorphism.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §21 and §26.3.
* B. Conrad, *Reductive group schemes*, §5.2, for Borel subgroups over a base, and Appendix C, for
  the special orthogonal group scheme of the standard split form over any ring.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm splitForm_apply splitForm_single polar_splitForm_single
  coefficientMatrix_splitForm_map)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u

namespace SplitFormUpperTriangular

/-! ### Entries of isometries with few entries below the diagonal -/

section Entries

variable {Q : Type*} [CommRing Q] {l : ℕ} {M : Matrix (Fin l) (Fin l) Q}

/-- In a matrix with no entries strictly below the diagonal outside the antidiagonal, let `b < b'`
and `2i < l` with `i ≠ b`. Then either `i < b` or `b < i < b'`, so `M_{i' b} = 0`, and
`M_{i' b'} = 0` or `M_{i b} = 0`. -/
private theorem apply_rev_eq_zero_and_of_ne {b i : Fin l} (hb : b < b.rev)
    (hlow : ∀ i j, j < i → i ≠ j.rev → M i j = 0) (hi : 2 * (i : ℕ) < l) (hib : i ≠ b) :
    M i.rev b = 0 ∧ (M i.rev b.rev = 0 ∨ M i b = 0) := by
  have hbi : (i : ℕ) ≠ b := fun h ↦ hib (Fin.ext h)
  have hb' := Fin.lt_def.mp hb
  rw [Fin.val_rev] at hb'
  refine ⟨hlow _ _ (Fin.lt_def.mpr ?_) (Fin.rev_injective.ne hib), ?_⟩
  · rw [Fin.val_rev]
    omega
  · rcases Nat.lt_or_gt_of_ne hbi with h | h
    · refine .inl (hlow _ _ (Fin.rev_lt_rev.mpr h) fun h' ↦ ?_)
      have := congrArg Fin.val h'
      rw [Fin.rev_rev, Fin.val_rev] at this
      omega
    · refine .inr (hlow _ _ h fun h' ↦ ?_)
      have := congrArg Fin.val h'
      rw [Fin.val_rev] at this
      omega

/-- For an isometry of `q_l` with no entries strictly below the diagonal outside the antidiagonal,
and `b < b'`, the equation `q_l(M e_b) = 0` reads `M_{b b} M_{b' b} = 0`. -/
private theorem apply_self_mul_apply_rev_eq_zero
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x) {b : Fin l} (hb : b < b.rev)
    (hlow : ∀ i j, j < i → i ≠ j.rev → M i j = 0) : M b b * M b.rev b = 0 := by
  have hb' : 2 * (b : ℕ) < l := by
    have := Fin.lt_def.mp hb
    rw [Fin.val_rev] at this
    omega
  have h := hM (Pi.single b 1)
  rw [splitForm_single, ite_eq_right hb.ne, mulVec_single_one, splitForm_apply,
    Finset.sum_eq_single b] at h
  · simpa only [ite_eq_left hb', col_apply] using h
  · intro i _ hib
    split_ifs with hi
    · rw [col_apply, col_apply, (apply_rev_eq_zero_and_of_ne hb hlow hi hib).1, mul_zero]
    · rfl
  · simp

/-- For an isometry of `q_l` with no entries strictly below the diagonal outside the antidiagonal,
and `b < b'`, the equation `polar q_l (M e_b) (M e_{b'}) = 1` reads
`M_{b b} M_{b' b'} + M_{b' b} M_{b b'} = 1`. -/
private theorem apply_self_mul_apply_rev_add_eq_one
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x) {b : Fin l} (hb : b < b.rev)
    (hlow : ∀ i j, j < i → i ≠ j.rev → M i j = 0) :
    M b b * M b.rev b.rev + M b.rev b * M b b.rev = 1 := by
  have hb' : 2 * (b : ℕ) < l := by
    have := Fin.lt_def.mp hb
    rw [Fin.val_rev] at this
    omega
  have h : QuadraticMap.polar (splitForm Q l) (M *ᵥ Pi.single b 1) (M *ᵥ Pi.single b.rev 1) =
      1 := by
    rw [QuadraticMap.polar, ← mulVec_add, hM, hM, hM]
    exact (polar_splitForm_single _ _ _).trans (by
      rw [Fin.rev_rev, ite_eq_right hb.ne', Pi.single_eq_same, mul_one])
  rw [mulVec_single_one, mulVec_single_one, QuadraticMap.polar, splitForm_apply, splitForm_apply,
    splitForm_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single b] at h
  · simp only [ite_eq_left hb', Pi.add_apply, col_apply] at h
    linear_combination h
  · intro i _ hib
    split_ifs with hi
    · obtain ⟨h1, h2⟩ := apply_rev_eq_zero_and_of_ne hb hlow hi hib
      simp only [Pi.add_apply, col_apply, h1]
      rcases h2 with h2 | h2 <;> rw [h2] <;> ring
    · simp
  · simp

/-- If an isometry of `q_l` over a ring with connected spectrum has no entries strictly below the
diagonal outside the antidiagonal, and `M_{b' b} M_{b b'} ≠ 1`, then `M_{b' b} = 0`. -/
private theorem apply_rev_eq_zero [PreconnectedSpace (PrimeSpectrum Q)]
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x) {b : Fin l} (hb : b < b.rev)
    (hlow : ∀ i j, j < i → i ≠ j.rev → M i j = 0) (hne : M b.rev b * M b b.rev ≠ 1) :
    M b.rev b = 0 := by
  have hq := apply_self_mul_apply_rev_eq_zero hM hb hlow
  have hpolar := apply_self_mul_apply_rev_add_eq_one hM hb hlow
  -- So `M_{b' b} M_{b b'}` is idempotent.
  have hidem : IsIdempotentElem (M b.rev b * M b b.rev) := by
    rw [IsIdempotentElem]
    linear_combination (M b.rev b * M b b.rev) * hpolar - M b b.rev * M b.rev b.rev * hq
  have h0 := hidem.eq_zero_or_eq_one_of_preconnectedSpace.resolve_right hne
  linear_combination -M b.rev b * hpolar + M b.rev b.rev * hq + M b.rev b * h0

/-- If an isometry of `q_l` over a reduced ring, for odd `l` with middle index `m`, has no entry in
column `b < m` strictly below the diagonal outside row `m`, then `M_{m b} = 0`. -/
private theorem apply_middle_eq_zero [IsReduced Q]
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x) {b m : Fin l} (hm : m.rev = m)
    (hb : b < m) (hlow : ∀ i, b < i → i ≠ m → M i b = 0) : M m b = 0 := by
  have hm' : 2 * (m : ℕ) + 1 = l := by
    have := congrArg Fin.val hm
    rw [Fin.val_rev] at this
    omega
  have := Fin.lt_def.mp hb
  have h := hM (Pi.single b 1)
  rw [splitForm_single, ite_eq_right (fun h ↦ by
      have := congrArg Fin.val h
      rw [Fin.val_rev] at this
      omega), mulVec_single_one, splitForm_apply, Finset.sum_eq_single m] at h
  · rw [ite_eq_left (by omega), hm, col_apply] at h
    exact (pow_eq_zero_iff two_ne_zero).mp ((sq _).trans h)
  · intro i _ him
    split_ifs with hi
    · have hne : i.rev ≠ m := fun h ↦ him (by rw [← Fin.rev_rev i, h, hm])
      rw [col_apply, col_apply, hlow i.rev (Fin.lt_def.mpr (by rw [Fin.val_rev]; omega)) hne,
        mul_zero]
    · rfl
  · simp

/-- An isometry of `q_l` over a reduced ring with connected spectrum is upper triangular, once the
entries reached by the long and the short positive roots vanish and `M_{b' b} M_{b b'} ≠ 1` for
`b < b'`. -/
private theorem isUpperTriangular_of_forall_eq_zero [IsReduced Q]
    [PreconnectedSpace (PrimeSpectrum Q)]
    (hM : ∀ x, splitForm Q l (M *ᵥ x) = splitForm Q l x)
    (hlong : ∀ {a b : Fin l}, b < a → a ≠ a.rev → b ≠ b.rev → a ≠ b.rev → M a b = 0)
    (hshort : ∀ s : ShortRootIndex l, s.i < s.m → M s.i.rev s.i = 0 ∧ M s.i.rev s.m = 0)
    (hone : ∀ b : Fin l, b < b.rev → M b.rev b * M b b.rev ≠ 1) : M.IsUpperTriangular := by
  intro a b hba
  simp only [id] at hba
  by_cases hodd : ∃ m : Fin l, m.rev = m
  · obtain ⟨m, hm⟩ := hodd
    have hmid {i : Fin l} (hi : i = i.rev) : i = m := by
      have h1 := congrArg Fin.val hi
      have h2 := congrArg Fin.val hm
      rw [Fin.val_rev] at h1 h2
      exact Fin.ext (by omega)
    -- The entries outside the middle row.
    have hrow {a b : Fin l} (hba : b < a) (ham : a ≠ m) : M a b = 0 := by
      by_cases hbm : b = m
      · subst hbm
        have hlt : a.rev < b := by
          rw [← hm]
          exact Fin.rev_lt_rev.mpr hba
        have h := (hshort ⟨a.rev, b, hm, hlt.ne⟩ hlt).2
        rwa [Fin.rev_rev] at h
      · by_cases hab : a = b.rev
        · subst hab
          have hlt : b < m := by
            have h1 := Fin.lt_def.mp hba
            have h2 := congrArg Fin.val hm
            rw [Fin.val_rev] at h1 h2
            exact Fin.lt_def.mpr (by omega)
          exact (hshort ⟨b, m, hm, hbm⟩ hlt).1
        · exact hlong hba (fun h ↦ ham (hmid h)) (fun h ↦ hbm (hmid h)) hab
    by_cases ham : a = m
    · subst ham
      exact apply_middle_eq_zero hM hm hba fun i hi him ↦ hrow hi him
    · exact hrow hba ham
  · have hne (i : Fin l) : i ≠ i.rev := fun h ↦ hodd ⟨i, h.symm⟩
    by_cases hab : a = b.rev
    · subst hab
      exact apply_rev_eq_zero hM hba (fun i j hji hij ↦ hlong hji (hne i) (hne j) hij) (hone b hba)
    · exact hlong hba (hne a) (hne b) hab

end Entries

/-! ### Overgroups of the upper triangular subgroup -/

section Overgroup

variable {k : Type u} [Field k] {l : ℕ}

/-- A subcomodule of `kˡ` over a closed subgroup of `GL_l` containing the upper triangular subgroup
of `ker(det) ⊆ O(q_l)` is stable under the positive root matrices. -/
private theorem splitFormRootMatrix_mulVec_mem
    (J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l)) (hJ : J ≤ definingHopfIdeal k l)
    (α : SplitFormRootIndex l) (hα : α.i < α.j) (t : k) :
    let _ := GeneralLinear.corestrictStandardComodule k l
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)
    ∀ (N : Subcomodule k (GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal) (Fin l → k))
      {v : Fin l → k}, v ∈ N → splitFormRootMatrix α t *ᵥ v ∈ N := by
  let _ := GeneralLinear.corestrictStandardComodule k l
    (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)
  dsimp only
  intro N v hv
  let p := (AdditiveGroup.gaPointsMulEquiv (R := k) (A := k)).symm (Multiplicative.ofAdd t)
  have hmem := GeneralLinear.quotientStandardComodule_mulVec_mem k l J
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra k l)
      (QuadraticOrthogonal.detKernelHopfIdeal k l (splitForm k l)) ≫
        splitFormRootSubgroupCoordinateMap α k)
    (le_trans hJ (definingHopfIdeal_toIdeal_le_ker_splitFormRootSubgroupCoordinateMap k α hα))
    N p hv
  -- The point `t` of the root subgroup has matrix `x_α(t)`.
  have hdet := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.detKernelHopfIdeal k l (splitForm k l))
    (splitFormRootSubgroupCoordinateMap α k) _ rfl (CommAlgCat.of k k) p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hdet
  have hmat := congrArg (GeneralLinear.pointsMulEquiv l) hdet
  rw [mapPointsFunctor_splitFormRootSubgroupCoordinateMap_app,
    QuadraticOrthogonal.detKernelPointsMulEquiv_coe,
    detKernelPointsMulEquiv_splitFormRootSubgroupPoints, coe_splitFormRootPoints,
    GeneralLinear.pointsMulEquiv_apply, MulEquiv.apply_symm_apply] at hmat
  have hcoe := congrArg (Units.val (α := Matrix (Fin l) (Fin l) k)) hmat
  rw [coe_splitFormRootHom, toAdd_ofAdd] at hcoe
  exact hcoe ▸ hmem

/-- A subcomodule containing `e_a` contains `e_b` for `b < a`, when `a` and `b` are not the middle
index and `a ≠ b'`. -/
private theorem single_mem_of_long
    (J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l)) (hJ : J ≤ definingHopfIdeal k l)
    {a b : Fin l} (hba : b < a) (ha : a ≠ a.rev) (hb : b ≠ b.rev) (hab : a ≠ b.rev) :
    let _ := GeneralLinear.corestrictStandardComodule k l
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)
    ∀ N : Subcomodule k (GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal) (Fin l → k),
      Pi.single a (1 : k) ∈ N → Pi.single b (1 : k) ∈ N := by
  let _ := GeneralLinear.corestrictStandardComodule k l
    (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)
  dsimp only
  intro N hN
  let r : RootSubgroupIndex l := ⟨b, a, hba.ne, hb, ha, hab⟩
  have h := N.toSubmodule.sub_mem (splitFormRootMatrix_mulVec_mem J hJ (.long r)
    (by simpa only [SplitFormRootIndex.i_long, SplitFormRootIndex.j_long] using hba) 1 N hN) hN
  rw [splitFormRootMatrix_long, rootMatrix_mulVec] at h
  rw [← Subcomodule.mem_toSubmodule]
  simpa only [r, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, mul_one, mul_zero, neg_zero,
    Pi.single_zero, add_zero, add_sub_cancel_left] using h

/-- For odd `l`, a subcomodule containing `e_{i'}` contains `e_i` and the middle basis vector, when
`i` is smaller than the middle index. -/
private theorem single_mem_of_short [Infinite k]
    (J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l)) (hJ : J ≤ definingHopfIdeal k l)
    (s : ShortRootIndex l) (hs : s.i < s.m) :
    let _ := GeneralLinear.corestrictStandardComodule k l
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)
    ∀ N : Subcomodule k (GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal) (Fin l → k),
      Pi.single s.i.rev (1 : k) ∈ N →
        Pi.single s.i (1 : k) ∈ N ∧ Pi.single s.m (1 : k) ∈ N := by
  let _ := GeneralLinear.corestrictStandardComodule k l
    (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)
  dsimp only
  intro N hN
  have h (t : k) : (Pi.single s.i (t * t) + Pi.single s.m t : Fin l → k) ∈ N.toSubmodule := by
    have h := N.toSubmodule.sub_mem hN (splitFormRootMatrix_mulVec_mem J hJ (.short s)
      (by simpa only [SplitFormRootIndex.i_short, SplitFormRootIndex.j_short] using hs) t N hN)
    rw [splitFormRootMatrix_short, splitFormShortRootMatrix_mulVec, Pi.single_eq_same,
      Pi.single_eq_of_ne s.rev_ne_m.symm, mul_zero, zero_sub, mul_one, mul_one, Pi.single_neg,
      Pi.single_neg] at h
    convert h using 1
    abel
  classical
  -- Two parameters separate the terms of degree one and two.
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have hi : Pi.single s.i (1 : k) ∈ N.toSubmodule := by
    have h' := N.toSubmodule.smul_mem (t * t - t)⁻¹
      (N.toSubmodule.sub_mem (h t) (N.toSubmodule.smul_mem t (h 1)))
    convert h' using 1
    have hne : t * t - t ≠ 0 := by
      rw [← mul_sub_one]
      exact mul_ne_zero ht.1 (sub_ne_zero.mpr ht.2)
    ext j
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> first | ring1 | linear_combination -inv_mul_cancel₀ hne
  refine ⟨hi, ?_⟩
  have h' := N.toSubmodule.sub_mem (h 1) hi
  rwa [mul_one, add_sub_cancel_left] at h'

/-- The generic matrix of a closed subgroup of `ker(det) ⊆ O(q_l)` preserves `q_l`. -/
private theorem splitForm_quotient_genericMatrix_mulVec
    (J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l))
    (hdet : QuadraticOrthogonal.detKernelHopfIdeal k l (splitForm k l) ≤ J)
    (x : Fin l → GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal) :
    splitForm _ l ((GeneralLinear.genericMatrix k l).map
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal) *ᵥ x) = splitForm _ l x := by
  let q := Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal
  have hle : (QuadraticOrthogonal.detKernelHopfIdeal k l (splitForm k l)).toIdeal ≤
      RingHom.ker q.toAlgHom.toRingHom :=
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hdet hx)
  rw [← GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker,
    QuadraticOrthogonal.hopfIdealPointsSubgroup_detKernelHopfIdeal,
    QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff,
    ← GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear] at hle
  exact hle.1 x

/-- The entries of the generic matrix of a closed subgroup of `GL_l` outside the diagonal vanish at
the identity. -/
private theorem counit_quotient_genericMatrix_eq_zero
    (J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l)) {i j : Fin l} (hij : i ≠ j) :
    Bialgebra.counitAlgHom k (GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal)
      ((GeneralLinear.genericMatrix k l).map
        (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal) i j) = 0 := by
  have h1 := congrFun₂ (GeneralLinear.map_counit_genericMatrix k l) i j
  rw [Matrix.map_apply, Matrix.one_apply_ne hij] at h1
  have h2 := DFunLike.congr_fun
    (BialgHomClass.counitAlgHom_comp (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal))
    (GeneralLinear.genericMatrix k l i j)
  exact h2.trans h1

/-- **Lie--Kolchin for overgroups of the upper triangular subgroup.** The diagonal torus has
distinct weights on `kˡ`, so if every subcomodule containing `e_a` contains `e_b`, then the entry
at `(a, b)` of a connected solvable closed subgroup containing the upper triangular subgroup
vanishes. -/
private theorem quotient_genericMatrix_eq_zero [IsAlgClosed k]
    (J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l)) (hJ : J ≤ definingHopfIdeal k l)
    [IsReduced (GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) J))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) J))
    {a b : Fin l} (hne : a ≠ b)
    (hmem :
      let _ := GeneralLinear.corestrictStandardComodule k l
        (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal)
      ∀ N : Subcomodule k (GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal) (Fin l → k),
        Pi.single a (1 : k) ∈ N → Pi.single b (1 : k) ∈ N) :
    (GeneralLinear.genericMatrix k l).map
      (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal) a b = 0 := by
  let π := CommHopfAlgCat.liftQuotient J
    (GeneralLinear.weightTorusCoordinateMap (R := k) (diagonalTorusWeight.{u} l))
    (le_trans hJ (definingHopfIdeal_toIdeal_le_ker_weightTorusCoordinateMap k l))
  refine GeneralLinear.quotient_genericMatrix_eq_zero_of_single_mem J hconn hsolv
    (diagonalTorusWeight.{u} l) π.hom ?_
    (SplitTorus.weightCharacter_injective.comp diagonalTorusWeight_injective.{u}) hne hmem
  have h := congrArg _root_.CommHopfAlgCat.Hom.hom (CommHopfAlgCat.mkQuotient_comp_liftQuotient J
    (GeneralLinear.weightTorusCoordinateMap (R := k) (diagonalTorusWeight.{u} l))
    (le_trans hJ (definingHopfIdeal_toIdeal_le_ker_weightTorusCoordinateMap k l)))
  rw [_root_.CommHopfAlgCat.hom_comp] at h
  exact h.trans (GeneralLinear.hom_weightTorusCoordinateMap _)

/-- **The upper triangular subgroup is maximal among reduced connected solvable subgroups.** Over an
algebraically closed field of any characteristic, let `J` be the Hopf ideal of a reduced, connected,
solvable closed subgroup of `ker(det) ⊆ O(q_l)` that contains the upper triangular subgroup. Then
the two subgroups are equal; the inequalities of Hopf ideals reverse containment. -/
theorem definingHopfIdeal_le_of_le [IsAlgClosed k]
    (J : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k l))
    (hdet : QuadraticOrthogonal.detKernelHopfIdeal k l (splitForm k l) ≤ J)
    (hJ : J ≤ definingHopfIdeal k l)
    [IsReduced (GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) J))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra k l) J)) :
    definingHopfIdeal k l ≤ J := by
  let Q := GeneralLinear.coordinateHopfAlgebra k l ⧸ J.toIdeal
  let q := Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal
  let M : Matrix (Fin l) (Fin l) Q := (GeneralLinear.genericMatrix k l).map q
  have _ : ConnectedSpace (PrimeSpectrum Q) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mp hconn
  have _ : Infinite k := IsAlgClosed.instInfinite
  have hM := splitForm_quotient_genericMatrix_mulVec J hdet
  have hzero {a b : Fin l} (hne : a ≠ b) := quotient_genericMatrix_eq_zero J hJ hconn hsolv hne
  -- Entries reached by a long or a short positive root.
  have hlong {a b : Fin l} (hba : b < a) (ha : a ≠ a.rev) (hb : b ≠ b.rev) (hab : a ≠ b.rev) :
      M a b = 0 := hzero hba.ne' (single_mem_of_long J hJ hba ha hb hab)
  have hshort (s : ShortRootIndex l) (hs : s.i < s.m) :
      M s.i.rev s.i = 0 ∧ M s.i.rev s.m = 0 :=
    ⟨hzero s.i_ne_rev.symm fun N h ↦ (single_mem_of_short J hJ s hs N h).1,
      hzero s.rev_ne_m fun N h ↦ (single_mem_of_short J hJ s hs N h).2⟩
  -- The product `M_{b' b} M_{b b'}` vanishes at the identity.
  have hone (b : Fin l) (hb : b < b.rev) : M b.rev b * M b b.rev ≠ 1 := fun h ↦ by
    have h' := congrArg (Bialgebra.counitAlgHom k Q) h
    rw [map_mul, counit_quotient_genericMatrix_eq_zero J hb.ne', zero_mul, map_one] at h'
    exact zero_ne_one h'
  rw [definingHopfIdeal_def]
  refine sup_le hdet fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_
  refine GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal_le_ker k l
    q.toAlgHom.toRingHom (fun i j hji ↦ ?_) hx
  rw [← GeneralLinear.genericMatrix_apply]
  exact isUpperTriangular_of_forall_eq_zero hM hlong hshort hone hji

end Overgroup

/-! ### Borel subgroups -/

section Borel

/-- Over an algebraically closed field, a closed subgroup of a quotient `H` of `O(ker(det))` whose
inverse image in `O(GL_l)` is that of the upper triangular subgroup is a Borel subgroup. -/
private theorem isBorelOverAlgClosed_of_comapOfSurjective_eq {k : Type u} [Field k]
    [IsAlgClosed k] {l : ℕ} {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (f : FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k l) ⟶ H)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f))
    (hdet : ∀ x ∈ QuadraticOrthogonal.detKernelHopfIdeal k l (splitForm k l),
      FiniteTypeCommHopfAlgCat.toBialgHom f x = 0)
    (I : HopfIdeal k H.obj)
    (hI : I.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf =
      definingHopfIdeal k l) :
    HopfIdeal.IsBorelOverAlgClosed k H I := by
  refine (HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mpr ⟨inferInstance, ?_, fun J hJ hJI ↦ ?_⟩
  · refine (HopfIdeal.isBorelCandidate_comapOfSurjective_iff f hf I).mp ?_
    rw [hI]
    exact HopfIdeal.IsBorelCandidate.mk (smoothCommHopfAlgProperty_coordinateHopfAlgebra k l)
      (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra l k)
      ((geometricallySolvablePointsCommHopfAlgProperty_iff _ _).mpr (isSolvable_points k l))
  · have hJ' := (HopfIdeal.isBorelCandidate_comapOfSurjective_iff f hf J).mpr hJ
    have : IsReduced (GeneralLinear.coordinateHopfAlgebra k l ⧸
        (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf).toIdeal) :=
      isReduced_of_smoothCommHopfAlgProperty hJ'.smooth
    refine (HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff
      (FiniteTypeCommHopfAlgCat.toBialgHom f) hf).mp ?_
    rw [hI]
    refine definingHopfIdeal_le_of_le _ (fun x hx ↦ ?_)
      (hI ▸ HopfIdeal.comapOfSurjective_mono _ hf hJI) hJ'.geometricallyConnected
      hJ'.geometricallySolvable
    rw [HopfIdeal.mem_comapOfSurjective, hdet x hx]
    exact zero_mem J

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- **The upper triangular subgroup of `ker(det) ⊆ O(q_l)` is a Borel subgroup over every
algebraically closed field**, including those of characteristic two. -/
theorem isBorelOverAlgClosed_orthogonalHopfIdeal (l : ℕ) :
    HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k
        (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra k l (splitForm k l)))
      (orthogonalHopfIdeal k l) := by
  let f : FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k l) ⟶
      FiniteTypeCommHopfAlgCat.of k
        (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra k l (splitForm k l)) :=
    FiniteTypeCommHopfAlgCat.ofHom (CommHopfAlgCat.mkQuotient _
      (QuadraticOrthogonal.detKernelHopfIdeal k l (splitForm k l))).hom
  refine isBorelOverAlgClosed_of_comapOfSurjective_eq f (CommHopfAlgCat.mkQuotient_surjective _ _)
    (fun x hx ↦ ?_) _ ?_
  · simp only [f, FiniteTypeCommHopfAlgCat.toBialgHom_ofHom]
    rw [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  · simp only [f, FiniteTypeCommHopfAlgCat.toBialgHom_ofHom]
    exact comapOfSurjective_orthogonalHopfIdeal k l

/-- **The upper triangular subgroup of `SO(q_{2n})` is a Borel subgroup over every algebraically
closed field**, including those of characteristic two. -/
theorem isBorelOverAlgClosed_evenHopfIdeal (n : ℕ) [NeZero n] :
    HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k
        (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra k n))
      (evenHopfIdeal k n) := by
  let f : FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k (2 * n)) ⟶
      FiniteTypeCommHopfAlgCat.of k
        (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra k n) :=
    FiniteTypeCommHopfAlgCat.ofHom (evenRestriction k n).hom
  refine isBorelOverAlgClosed_of_comapOfSurjective_eq f (evenRestriction_surjective k n)
    (fun x hx ↦ ?_) _ ?_
  · simp only [f, FiniteTypeCommHopfAlgCat.toBialgHom_ofHom]
    exact evenRestriction_eq_zero_of_mem k n hx
  · simp only [f, FiniteTypeCommHopfAlgCat.toBialgHom_ofHom]
    exact comapOfSurjective_evenHopfIdeal k n

end Borel

section BorelOver

variable (R : Type u) [CommRing R]

/-- **The upper triangular Borel subgroup of `ker(det) ⊆ O(q_l)` over every commutative ring**, with
no assumption on `2`: it is smooth over the base, and a Borel subgroup on every geometric fibre. For
odd `l` this is a Borel subgroup of `SO(q_l)`. -/
theorem isBorelOver_orthogonalHopfIdeal (l : ℕ) :
    HopfIdeal.IsBorelOver R
      (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))
      (orthogonalHopfIdeal R l) := by
  let f := CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))
  have hf : Function.Surjective f.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  have hsmooth : smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient
      (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))
        (orthogonalHopfIdeal R l)) := by
    refine (smoothCommHopfAlgProperty R).prop_of_iso
      (f.quotientIsoOfSurjective hf (orthogonalHopfIdeal R l)) ?_
    rw [comapOfSurjective_orthogonalHopfIdeal]
    exact smoothCommHopfAlgProperty_coordinateHopfAlgebra R l
  refine HopfIdeal.IsBorelOver.mk ((smoothCommHopfAlgProperty_iff _).mp hsmooth)
    fun k _ _ _ ↦ ?_
  let e : FiniteTypeCommHopfAlgCat.baseChange (K := k) (FiniteTypeCommHopfAlgCat.of R
        (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))) ≅
      FiniteTypeCommHopfAlgCat.of k
        (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra k l (splitForm k l)) :=
    ObjectProperty.isoMk _ (QuadraticOrthogonal.detKernelCoordinateHopfAlgebraBaseChangeIso
      (coefficientMatrix_splitForm_map R l k))
  exact HopfIdeal.IsBorelOverAlgClosed.of_map_eq e
    (map_baseChangeHopfIdeal_orthogonalHopfIdeal R l k)
    (isBorelOverAlgClosed_orthogonalHopfIdeal k l)

/-- When `2` is invertible, the upper triangular subgroup of `ker(det) ⊆ O(q_l)` is the image of the
upper triangular subgroup of `SO_l^J` under the split-form isomorphism. -/
theorem orthogonalHopfIdeal_eq_splitFormBorelHopfIdeal [Invertible (2 : R)] (l : ℕ) :
    orthogonalHopfIdeal R l = splitFormBorelHopfIdeal R l := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  ext p
  exact (mem_quotientPointsSubgroup_orthogonalHopfIdeal_iff R l p).trans
    (mem_quotientPointsSubgroup_splitFormBorelHopfIdeal_iff R l A p).symm

variable (n : ℕ) [NeZero n]

/-- The base-change isomorphism of `SO(q_{2n})` carries the scalar extension of the Hopf ideal of
the upper triangular subgroup to the corresponding Hopf ideal over the new base. -/
@[simp]
theorem map_baseChangeHopfIdeal_evenHopfIdeal (S : Type u) [CommRing S] [Algebra R S] :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := S) (evenHopfIdeal R n)).map
        (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso R n S).hom.hom =
      evenHopfIdeal S n := by
  refine CommHopfAlgCat.map_baseChangeHopfIdeal_of_toIdeal_eq_span
    (evenHopfIdeal R n) (evenHopfIdeal S n) _
    (evenHopfIdeal_toIdeal R n) (evenHopfIdeal_toIdeal S n) ?_
  rw [Set.image_image, ← GeneralLinear.UpperTriangular.image_definingRelationSet_baseChange R S,
    Set.image_image]
  refine Set.image_congr fun x _ ↦ ?_
  rw [evenRestriction_def, evenRestriction_def, _root_.CommHopfAlgCat.comp_apply,
    _root_.CommHopfAlgCat.comp_apply]
  exact
    QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom_tmul_mkQuotient
      R n S 1 x

/-- **The upper triangular Borel subgroup of `SO(q_{2n})` over every commutative ring**, with no
assumption on `2`: it is smooth over the base, and a Borel subgroup on every geometric fibre. -/
theorem isBorelOver_evenHopfIdeal :
    HopfIdeal.IsBorelOver R (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n)
      (evenHopfIdeal R n) := by
  have hsmooth : smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient
      (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n) (evenHopfIdeal R n)) := by
    refine (smoothCommHopfAlgProperty R).prop_of_iso
      ((evenRestriction R n).quotientIsoOfSurjective (evenRestriction_surjective R n)
        (evenHopfIdeal R n)) ?_
    rw [comapOfSurjective_evenHopfIdeal]
    exact smoothCommHopfAlgProperty_coordinateHopfAlgebra R (2 * n)
  refine HopfIdeal.IsBorelOver.mk ((smoothCommHopfAlgProperty_iff _).mp hsmooth)
    fun k _ _ _ ↦ ?_
  let e : FiniteTypeCommHopfAlgCat.baseChange (K := k) (FiniteTypeCommHopfAlgCat.of R
        (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n)) ≅
      FiniteTypeCommHopfAlgCat.of k
        (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra k n) :=
    ObjectProperty.isoMk _
      (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso R n k)
  exact HopfIdeal.IsBorelOverAlgClosed.of_map_eq e
    (map_baseChangeHopfIdeal_evenHopfIdeal R n k) (isBorelOverAlgClosed_evenHopfIdeal k n)

end BorelOver

end SplitFormUpperTriangular

end TauCeti.AntidiagonalSpecialOrthogonal
