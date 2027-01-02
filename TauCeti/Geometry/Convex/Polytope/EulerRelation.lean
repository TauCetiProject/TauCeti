/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Polytope.Basic
public import TauCeti.Geometry.Convex.Tessellation.Basic

import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.LinearAlgebra.AffineSpace.Span
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import Mathlib.Algebra.Order.Field.Pi
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Order.OpenInterval
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Data.Set.Function
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The Euler relation for convex polytopes

The alternating sum over dimensions of the number of faces of a nonempty convex polytope is
1: for a nonempty compact convex polytope K in a real normed space,
the sum over k ≤ dim K of (-1) ^ k * (faces k K).ncard equals 1.

The proof follows Hadwiger's induction by slices. A cell is a pair of an affine subspace A
and a nonempty bounded convex set C ⊆ A that is relatively open in A. The main lemma says
that if an integer combination of the indicators of finitely many cells is the indicator of a
compact convex set K, then the same combination of the signs (-1) ^ dim is 1 if K is
nonempty and 0 otherwise. The argument is an induction on the dimension of the ambient space:
a nonempty slice lowers the dimension of a cell by one if the slicing functional is
nonconstant on it. A constant cell keeps its dimension at its only level. A one-variable
counting argument along the line of levels recovers the alternating sum. The relative
interiors of the nonempty exposed faces partition the polytope, and each is a cell of the
same dimension as its face. The ambient space need not be finite-dimensional: a polytope
lies in the finite-dimensional span of its extreme points, a complemented subspace onto which
the polytope and its faces are projected.

## Main results

* `Set.IsConvexPolytope.sum_neg_one_pow_mul_ncard_faces_eq_one`: the Euler relation for the
  faces of a nonempty compact convex polytope.

## References

* R. Schneider, W. Weil, Stochastic and Integral Geometry, Springer 2008, (14.63), p. 626.
* H. Hadwiger, Eulers Charakteristik und kombinatorische Geometrie, J. reine angew. Math. 194
  (1955), 101-110.
-/

public section

open Set Filter Module Bornology Metric
open scoped Topology

namespace TauCeti

/-- A *cell* (C, A): C is a nonempty bounded convex subset of the affine subspace A which
is a neighbourhood within A of each of its points. -/
private structure IsCell {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Set V) (A : AffineSubspace ℝ V) : Prop where
  subset : C ⊆ A
  nonempty : C.Nonempty
  convex : Convex ℝ C
  bounded : IsBounded C
  mem_nhdsWithin : ∀ x ∈ C, C ∈ 𝓝[(A : Set V)] x

section Slices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine slice map y ↦ y + t • e from the kernel of f. -/
private noncomputable def sliceMap (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) :
    LinearMap.ker (f : V →ₗ[ℝ] ℝ) →ᵃ[ℝ] V :=
  ((AffineEquiv.constVAdd ℝ V (t • e)).toAffineMap).comp
    (LinearMap.ker (f : V →ₗ[ℝ] ℝ)).subtype.toAffineMap

private theorem sliceMap_apply (f : V →L[ℝ] ℝ) (e : V) (t : ℝ)
    (y : LinearMap.ker (f : V →ₗ[ℝ] ℝ)) : sliceMap f e t y = (y : V) + t • e := by
  simp [sliceMap, add_comm]

private theorem injective_sliceMap (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) :
    Function.Injective (sliceMap f e t) := by
  intro x y h
  simp only [sliceMap_apply, add_left_inj] at h
  exact Subtype.ext h

private theorem range_sliceMap (f : V →L[ℝ] ℝ) {e : V} (he : f e = 1) (t : ℝ) :
    range (sliceMap f e t) = {x | f x = t} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp [sliceMap_apply, he]
  · intro hx
    refine ⟨⟨x - t • e, ?_⟩, ?_⟩
    · have hx' : f x = t := hx
      simp [map_sub, hx', he]
    · simp [sliceMap_apply]

/-- The slice of a set at level t, pulled back to the kernel. -/
private noncomputable def slice (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) (C : Set V) :
    Set (LinearMap.ker (f : V →ₗ[ℝ] ℝ)) :=
  sliceMap f e t ⁻¹' C

private theorem slice_nonempty_iff (f : V →L[ℝ] ℝ) {e : V} (he : f e = 1) (t : ℝ)
    (C : Set V) : (slice f e t C).Nonempty ↔ t ∈ f '' C := by
  rw [slice, Set.nonempty_preimage_iff, range_sliceMap f he t]
  simp only [Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]

/-- Slicing an affine subspace that the slice meets keeps its dimension if `f` vanishes on its
direction and lowers it by one otherwise. Only finite-dimensional directions are needed
for the induction, and the proof uses the finite-dimensional kernel formula. -/
private theorem finrank_direction_comap_sliceMap (f : V →L[ℝ] ℝ)
    (e : V) (t : ℝ) (A : AffineSubspace ℝ V) [FiniteDimensional ℝ A.direction]
    (hne : (sliceMap f e t ⁻¹' (A : Set V)).Nonempty) :
    finrank ℝ (AffineSubspace.comap (sliceMap f e t) A).direction =
      @ite _ (∀ v ∈ A.direction, f v = 0) (Classical.propDecidable _) (finrank ℝ A.direction)
        (finrank ℝ A.direction - 1) := by
  have hlin : (sliceMap f e t).linear = (LinearMap.ker (f : V →ₗ[ℝ] ℝ)).subtype := by
    ext v
    simp [sliceMap]
  have hfr : finrank ℝ (AffineSubspace.comap (sliceMap f e t) A).direction =
      finrank ℝ ↥(A.direction ⊓ LinearMap.ker (f : V →ₗ[ℝ] ℝ)) := by
    rw [AffineSubspace.direction_comap ((AffineSubspace.nonempty_iff_ne_bot _).1
        (by rw [AffineSubspace.coe_comap]; exact hne)), hlin, Submodule.finrank_comap_subtype]
  by_cases hi : ∀ v ∈ A.direction, f v = 0
  · rw [ite_eq_left hi, hfr, inf_eq_left.2 fun v hv => LinearMap.mem_ker.2 (hi v hv)]
  · rw [ite_eq_right hi, hfr]
    have h := Module.Dual.finrank_ker_inf_add_one (f := (f : V →ₗ[ℝ] ℝ)) (U := A.direction)
      fun hle => hi fun v hv => LinearMap.mem_ker.1 (hle hv)
    rw [inf_comm] at h
    omega

end Slices

section Image

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The image of a cell under a continuous linear functional that is not constant on the
ambient affine subspace is a bounded open interval. -/
private theorem IsCell.image_eq_Ioo {C : Set V} {A : AffineSubspace ℝ V} (hC : IsCell C A)
    (f : V →L[ℝ] ℝ) (hnc : ¬ ∀ v ∈ A.direction, f v = 0) :
    f '' C = Ioo (sInf (f '' C)) (sSup (f '' C)) ∧ sInf (f '' C) < sSup (f '' C) := by
  have hconv : Convex ℝ (f '' C) := hC.convex.linear_image f.toLinearMap
  have hbdd : IsBounded (f '' C) := (f.lipschitzWith.isBounded_image hC.bounded)
  have hne : (f '' C).Nonempty := hC.nonempty.image _
  have hopen : IsOpen (f '' C) := by
    have : Nonempty A := by
      obtain ⟨x, hx⟩ := hC.nonempty
      exact ⟨⟨x, hC.subset hx⟩⟩
    let g : A.direction →L[ℝ] ℝ := f.comp A.direction.subtypeL
    have hg : g ≠ 0 := by
      intro h
      apply hnc
      intro v hv
      simpa [g] using DFunLike.congr_fun h ⟨v, hv⟩
    let φ := f.toLinearMap.toAffineMap.comp A.subtype
    have hlinear : φ.linear = g.toLinearMap := by
      simp only [φ, g, AffineMap.comp_linear, LinearMap.toAffineMap_linear,
        AffineSubspace.subtype_linear, ContinuousLinearMap.toLinearMap_comp,
        Submodule.toLinearMap_subtypeL]
    have hφ : IsOpenMap φ := by
      apply AffineMap.isOpenMap_linear_iff.mp
      rw [hlinear]
      exact g.isOpenMap_of_ne_zero hg
    have hpre : IsOpen (((↑) : A → V) ⁻¹' C) := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      exact preimage_coe_mem_nhds_subtype.mpr (hC.mem_nhdsWithin x (Set.mem_preimage.mp hx))
    have himage : φ '' (((↑) : A → V) ⁻¹' C) = f '' C := by
      simp only [φ, AffineMap.coe_comp, LinearMap.coe_toAffineMap, AffineSubspace.coe_subtype,
        ContinuousLinearMap.coe_coe]
      have hcoe : (Subtype.val : A → V) '' ((Subtype.val : A → V) ⁻¹' C) = C :=
        (Subtype.image_preimage_coe (A : Set V) C).trans (inter_eq_right.mpr hC.subset)
      calc
        _ = f '' (Subtype.val '' ((Subtype.val : A → V) ⁻¹' C)) :=
          (Set.image_image (f : V → ℝ) (Subtype.val : A → V) _).symm
        _ = f '' C := congrArg (fun s : Set V => f '' s) hcoe
    rw [← himage]
    exact hφ _ hpre
  have heq := hconv.isPreconnected.eq_Ioo_csInf_csSup_of_isOpen hopen hne hbdd.bddBelow
    hbdd.bddAbove
  refine ⟨heq, ?_⟩
  obtain ⟨y, hy⟩ := hne
  have := heq ▸ hy
  exact this.1.trans this.2

end Image

section OneVariable

/-- The sum of the jumps along the finite set of levels `T` with step `ε`. -/
private def jump (T : Finset ℝ) (ε : ℝ) : (ℝ → ℤ) →ₗ[ℤ] ℤ :=
  ∑ t ∈ T, ((LinearMap.proj t : (ℝ → ℤ) →ₗ[ℤ] ℤ) - LinearMap.proj (t + ε))

private theorem jump_apply (T : Finset ℝ) (ε : ℝ) (g : ℝ → ℤ) :
    jump T ε g = ∑ t ∈ T, (g t - g (t + ε)) := by
  simp [jump, LinearMap.sum_apply]

variable {T : Finset ℝ} {ε : ℝ}

/-- For ordered endpoints `a ≤ b` in `T`, the closed interval has jump `1` when the
positive step `ε` preserves strict order among the levels in `T`. -/
private theorem jump_indicator_Icc (hε0 : 0 < ε)
    (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) : jump T ε (Set.indicator (Icc a b) 1) = 1 := by
  have key : ∀ t ∈ T, Set.indicator (Icc a b) 1 t - Set.indicator (Icc a b) 1 (t + ε) =
      if t = b then (1 : ℤ) else 0 := by
    intro t ht
    classical
    rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, Pi.one_apply]
    by_cases htb : t = b
    · subst htb
      have hmem : t ∈ Icc a t := ⟨hab, le_rfl⟩
      have hnot : t + ε ∉ Icc a t := fun h => by linarith [h.2]
      rw [ite_eq_left hmem, ite_eq_right hnot]
      simp
    · rw [ite_eq_right htb]
      by_cases h1 : t ∈ Icc a b
      · have hlt : t < b := lt_of_le_of_ne h1.2 htb
        have h2 : t + ε ∈ Icc a b := ⟨by linarith [h1.1], (hε t ht b hb hlt).le⟩
        rw [ite_eq_left h1, ite_eq_left h2]
        simp
      · have h2 : t + ε ∉ Icc a b := by
          intro h2
          have h2' := mem_Icc.1 h2
          by_cases hlt : t < a
          · have := hε t ht a ha hlt
            linarith [h2'.1]
          · have hbt : b < t := by
              by_contra hle
              push Not at hle
              exact h1 (mem_Icc.2 ⟨le_of_not_gt hlt, hle⟩)
            linarith [h2'.2]
        rw [ite_eq_right h1, ite_eq_right h2]
        simp
  rw [jump_apply, Finset.sum_congr rfl key, Finset.sum_ite_eq', ite_eq_left hb]

private theorem jump_indicator_singleton (hε0 : 0 < ε)
    (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b) {a : ℝ} (ha : a ∈ T) :
    jump T ε (Set.indicator {a} 1) = 1 := by
  simpa only [Set.Icc_self] using jump_indicator_Icc hε0 hε ha ha le_rfl

/-- For `a < b` in `T`, the open interval has jump `-1` when the positive step `ε`
preserves strict order among the levels in `T`. -/
private theorem jump_indicator_Ioo (hε0 : 0 < ε)
    (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) : jump T ε (Set.indicator (Ioo a b) 1) = -1 := by
  have hsplit : (Set.indicator (Ioo a b) 1 : ℝ → ℤ) =
      Set.indicator (Icc a b) 1 - Set.indicator {a} 1 - Set.indicator {b} 1 := by
    have ha' : {a} ⊆ Icc a b := Set.singleton_subset_iff.mpr ⟨le_rfl, hab.le⟩
    have hb' : {b} ⊆ Ioc a b := Set.singleton_subset_iff.mpr ⟨hab, le_rfl⟩
    rw [← Set.Ioc_sdiff_right, Set.indicator_sdiff hb',
      ← Set.Icc_sdiff_left, Set.indicator_sdiff ha']
  rw [hsplit, map_sub, map_sub, jump_indicator_Icc hε0 hε ha hb hab.le,
    jump_indicator_singleton hε0 hε ha, jump_indicator_singleton hε0 hε hb]
  norm_num

open Classical in
/-- The indicator of a compact preconnected set jumps by `1` when the set is nonempty and
by `0` otherwise, provided both extrema lie in `T` and the positive step `ε` preserves
strict order among the levels in `T`. -/
private theorem jump_indicator_of_isCompact_preconnected (hε0 : 0 < ε)
    (hε : ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b) {K : Set ℝ}
    (hKk : IsCompact K) (hKc : IsPreconnected K) (ha : sInf K ∈ T) (hb : sSup K ∈ T) :
    jump T ε (Set.indicator K 1) = if K.Nonempty then 1 else 0 := by
  by_cases hK : K.Nonempty
  · rw [ite_eq_left hK]
    have heq : K = Icc (sInf K) (sSup K) :=
      eq_Icc_of_connected_compact ⟨hK, hKc⟩ hKk
    have hle := csInf_le_csSup hK hKk.bddBelow hKk.bddAbove
    rw [heq]
    exact jump_indicator_Icc hε0 hε ha hb hle
  · rw [ite_eq_right hK, not_nonempty_iff_eq_empty.1 hK]
    simpa only [Set.indicator_empty, Pi.zero_def] using (jump T ε).map_zero

end OneVariable

section PreimageCell

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The nonempty pull-back of a cell along an injective affine map `φ` from a
finite-dimensional space is a cell in `A.comap φ`. Finite dimensionality gives continuity
of `φ` and boundedness of the pull-back. -/
private theorem IsCell.preimage_of_nonempty [FiniteDimensional ℝ W]
    (φ : W →ᵃ[ℝ] V) (hφ : Function.Injective φ)
    {C : Set V} {A : AffineSubspace ℝ V} (hC : IsCell C A)
    (hne : (φ ⁻¹' C).Nonempty) :
    IsCell (φ ⁻¹' C) (A.comap φ) := by
  refine ⟨?_, hne, hC.convex.affine_preimage φ, ?_, ?_⟩
  · intro w hw
    rw [AffineSubspace.coe_comap]
    exact Set.mem_preimage.mpr (hC.subset (Set.mem_preimage.mp hw))
  · obtain ⟨K, hK⟩ := AffineMap.antilipschitzWith_of_finiteDimensional hφ
    exact hK.isBounded_preimage hC.bounded
  · intro w hw
    rw [AffineSubspace.coe_comap]
    exact φ.continuous_of_finiteDimensional.continuousWithinAt.preimage_mem_nhdsWithin''
      (hC.mem_nhdsWithin (φ w) (Set.mem_preimage.mp hw)) rfl

end PreimageCell

section MainProof

/-- If a signed combination of singleton and open-interval indicators is the indicator of a
compact preconnected set `K`, the corresponding combination of `(-1) ^ d i` is `1` for
nonempty `K` and `0` otherwise. The interval terms must have strictly ordered endpoints and
nonzero dimension. -/
private theorem sum_mul_neg_one_pow_eq_ite {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (n : ι → ℤ) (cst : ι → Prop) [DecidablePred cst] (a b c : ι → ℝ) (K : Set ℝ)
    (hKc : IsPreconnected K) (hKk : IsCompact K)
    (himg : ∀ i, ¬ cst i → a i < b i)
    (hdim0 : ∀ i, ¬ cst i → d i ≠ 0)
    (hslice : ∀ t, ∑ i, n i *
      (if cst i then (-1 : ℤ) ^ d i * Set.indicator {c i} 1 t
      else (-1 : ℤ) ^ (d i - 1) * Set.indicator (Ioo (a i) (b i)) 1 t) =
        Set.indicator K 1 t) :
    ∑ i, n i * (-1 : ℤ) ^ d i =
      @ite _ K.Nonempty (Classical.propDecidable _) 1 0 := by
  let hw : ι → ℝ → ℤ := fun i t =>
    if cst i then (-1 : ℤ) ^ d i * Set.indicator {c i} 1 t
    else (-1 : ℤ) ^ (d i - 1) * Set.indicator (Ioo (a i) (b i)) 1 t
  classical
  let TK : Finset ℝ := {sInf K, sSup K}
  let T : Finset ℝ :=
    Finset.univ.biUnion (fun i => if cst i then {c i} else {a i, b i}) ∪ TK
  obtain ⟨ε, hε0, hε⟩ := Pi.exists_forall_pos_add_lt
    (x := fun p : {p : T × T // (p.1 : ℝ) < p.2} => (p.val.1 : ℝ))
    (y := fun p => (p.val.2 : ℝ)) fun p => p.property
  have hstep (a : ℝ) (ha : a ∈ T) (b : ℝ) (hb : b ∈ T) (hab : a < b) : a + ε < b :=
    hε ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hT (i : ι) {x : ℝ} (hx : x ∈ (if cst i then {c i} else {a i, b i} : Finset ℝ)) :
      x ∈ T := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have hcT (i : ι) (hi : cst i) : c i ∈ T := hT i (by simp [hi])
  have haT (i : ι) (hi : ¬ cst i) : a i ∈ T := hT i (by simp [hi])
  have hbT (i : ι) (hi : ¬ cst i) : b i ∈ T := hT i (by simp [hi])
  have hJi : ∀ i, jump T ε (hw i) = (-1 : ℤ) ^ d i := by
    intro i
    by_cases hi : cst i
    · have hw' : hw i = ((-1 : ℤ) ^ d i) • Set.indicator {c i} 1 := by
        ext t
        simp only [hw, ite_eq_left hi, Pi.smul_apply, smul_eq_mul]
      rw [hw', map_smul, jump_indicator_singleton hε0 hstep (hcT i hi), smul_eq_mul, mul_one]
    · have hw' : hw i = ((-1 : ℤ) ^ (d i - 1)) •
          Set.indicator (Ioo (a i) (b i)) 1 := by
        ext t
        simp only [hw, ite_eq_right hi, Pi.smul_apply, smul_eq_mul]
      rw [hw', map_smul, smul_eq_mul,
        jump_indicator_Ioo hε0 hstep (haT i hi) (hbT i hi) (himg i hi)]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hdim0 i hi)
      rw [hk]
      simp [pow_succ]
  have hfun : (∑ i, n i • hw i) = Set.indicator K 1 := by
    ext t
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hslice t
  have ha : sInf K ∈ T := Finset.mem_union_right _ (by simp [TK])
  have hb : sSup K ∈ T := Finset.mem_union_right _ (by simp [TK])
  calc ∑ i, n i * (-1 : ℤ) ^ d i
      = ∑ i, n i * jump T ε (hw i) := by simp only [hJi]
    _ = jump T ε (∑ i, n i • hw i) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = jump T ε (Set.indicator K 1) := by rw [hfun]
    _ = if K.Nonempty then 1 else 0 := by
      exact jump_indicator_of_isCompact_preconnected hε0 hstep hKk hKc ha hb

open Classical in
/-- Restricted to a slice, an indicator identity for cells becomes one for the cells that
meet the slice. -/
private theorem sum_indicator_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] (C : ι → Set V) (n : ι → ℤ) (K : Set V)
    (hsum : ∀ x, ∑ i, n i * Set.indicator (C i) 1 x = Set.indicator K 1 x)
    (f : V →L[ℝ] ℝ) (e : V) (t : ℝ) (y : LinearMap.ker (f : V →ₗ[ℝ] ℝ)) :
    ∑ i : {i // (slice f e t (C i)).Nonempty}, n i * Set.indicator (slice f e t (C i)) 1 y =
      Set.indicator (slice f e t K) 1 y := by
  have hind : ∀ D : Set V,
      @Eq ℤ (Set.indicator (slice f e t D) 1 y)
        (Set.indicator D 1 (sliceMap f e t y)) := by
    intro D
    have h := Set.indicator_comp_right (sliceMap f e t) (s := D) (g := (1 : V → ℤ)) (x := y)
    rw [Pi.one_comp] at h
    rw [slice]
    exact h.symm
  rw [hind K, ← hsum (sliceMap f e t y)]
  symm
  refine Finset.sum_congr_set {i | (slice f e t (C i)).Nonempty} _ _ (fun i _ => ?_) ?_
  · rw [hind (C i)]
  · intro i hi
    have hn : sliceMap f e t y ∉ C i := fun h =>
      hi ⟨y, by simpa only [slice] using Set.mem_preimage.mpr h⟩
    simp [Set.indicator_of_notMem hn]

open Classical in
/-- The signed contribution of the slice of a single cell at level `t`. -/
private theorem IsCell.ite_neg_one_pow_finrank_direction_comap_sliceMap
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {A : AffineSubspace ℝ V} [FiniteDimensional ℝ A.direction] (hC : IsCell C A)
    (f : V →L[ℝ] ℝ) {e : V} (he : f e = 1) (t : ℝ) {p : V} (hp : p ∈ C) :
    (if (slice f e t C).Nonempty then
        (-1 : ℤ) ^ finrank ℝ (AffineSubspace.comap (sliceMap f e t) A).direction else 0) =
      if ∀ v ∈ A.direction, f v = 0 then
        (-1 : ℤ) ^ finrank ℝ A.direction * Set.indicator {f p} 1 t
      else
        (-1 : ℤ) ^ (finrank ℝ A.direction - 1) *
          Set.indicator (Ioo (sInf (f '' C)) (sSup (f '' C))) 1 t := by
  have hs := slice_nonempty_iff f he t C
  have hcontribution (d : ℕ) (hd : (slice f e t C).Nonempty →
      finrank ℝ (AffineSubspace.comap (sliceMap f e t) A).direction = d) :
      (if (slice f e t C).Nonempty then
        (-1 : ℤ) ^ finrank ℝ (AffineSubspace.comap (sliceMap f e t) A).direction else 0) =
      (-1 : ℤ) ^ d * Set.indicator (f '' C) 1 t := by
    by_cases hn : (slice f e t C).Nonempty
    · simp only [ite_eq_left hn, hd hn, Set.indicator_of_mem (hs.mp hn), Pi.one_apply, mul_one]
    · have hnot : t ∉ f '' C := fun ht => hn (hs.mpr ht)
      simp only [ite_eq_right hn, Set.indicator_of_notMem hnot, mul_zero]
  have hrank (hn : (slice f e t C).Nonempty) :=
    finrank_direction_comap_sliceMap f e t A (hn.mono fun _ hw => hC.subset hw)
  by_cases hi : ∀ v ∈ A.direction, f v = 0
  · have himage : f '' C = {f p} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact LinearMap.apply_eq_of_direction_le_ker (f : V →ₗ[ℝ] ℝ) (P := (A : Set V))
          (by
            rw [AffineSubspace.affineSpan_coe]
            exact fun w hw => LinearMap.mem_ker.2 (hi w hw))
          (hC.subset hv) (hC.subset hp)
      · rintro rfl
        exact ⟨p, hp, rfl⟩
    rw [ite_eq_left hi, ← himage]
    exact hcontribution _ fun hn => by rw [hrank hn, ite_eq_left hi]
  · rw [ite_eq_right hi, ← (hC.image_eq_Ioo f hi).1]
    exact hcontribution _ fun hn => by rw [hrank hn, ite_eq_right hi]

-- In a subsingleton space every cell is the whole space.
private theorem IsCell.sum_mul_neg_one_pow_finrank_direction_of_subsingleton
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Subsingleton V]
    {ι : Type*} [Fintype ι] {C : ι → Set V} {A : ι → AffineSubspace ℝ V} {n : ι → ℤ}
    (hcell : ∀ i, IsCell (C i) (A i)) {K : Set V}
    (hsum : ∑ i, n i * Set.indicator (C i) 1 (0 : V) = Set.indicator K 1 (0 : V)) :
    ∑ i, n i * (-1 : ℤ) ^ finrank ℝ (A i).direction = @ite _ K.Nonempty
        (Classical.propDecidable _) 1 0 := by
  classical
  have huniv : ∀ i, C i = univ := fun i =>
    Subsingleton.eq_univ_of_nonempty (hcell i).nonempty
  have hdir : ∀ i, finrank ℝ (A i).direction = 0 := fun i => finrank_zero_of_subsingleton
  have heval := hsum
  simp only [huniv, Set.indicator_univ, Pi.one_apply, mul_one] at heval
  simp only [hdir, pow_zero, mul_one]
  rw [heval]
  simp only [Set.indicator_apply, Pi.one_apply, Subsingleton.mem_iff_nonempty]

open Classical in
/-- The slice identities for the compact convex set `K` give its alternating cell count. -/
private theorem euler_cells_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] {C : ι → Set V}
    {A : ι → AffineSubspace ℝ V} {n : ι → ℤ} (hcell : ∀ i, IsCell (C i) (A i))
    {K : Set V} (hKc : Convex ℝ K) (hKk : IsCompact K)
    (f : V →L[ℝ] ℝ) {e : V} (he : f e = 1)
    (hSlices : ∀ t, (∑ i : {i // (slice f e t (C i)).Nonempty}, n i *
        (-1 : ℤ) ^ finrank ℝ (AffineSubspace.comap (sliceMap f e t) (A i)).direction) =
      if (slice f e t K).Nonempty then 1 else 0) :
    ∑ i, n i * (-1 : ℤ) ^ finrank ℝ (A i).direction = if K.Nonempty then 1 else 0 := by
  let p : ι → V := fun i => (hcell i).nonempty.choose
  have hp : ∀ i, p i ∈ C i := fun i => (hcell i).nonempty.choose_spec
  let cst : ι → Prop := fun i => ∀ v ∈ (A i).direction, f v = 0
  let a : ι → ℝ := fun i => sInf (f '' C i)
  let b : ι → ℝ := fun i => sSup (f '' C i)
  let c : ι → ℝ := fun i => f (p i)
  let hw : ι → ℝ → ℤ := fun i t =>
    if cst i then (-1 : ℤ) ^ finrank ℝ (A i).direction * Set.indicator {c i} 1 t
    else (-1 : ℤ) ^ (finrank ℝ (A i).direction - 1) * Set.indicator (Ioo (a i) (b i)) 1 t
  have hab : ∀ i, ¬ cst i → a i < b i := fun i hi =>
    ((hcell i).image_eq_Ioo f hi).2
  have hslice : ∀ t, ∑ i, n i * hw i t = Set.indicator (f '' K) 1 t := by
    intro t
    -- rewrite the subtype sum as a sum over all indices of n i * hw i t
    have hsub : ∑ i : {i // (slice f e t (C i)).Nonempty}, n i *
        (-1 : ℤ) ^ finrank ℝ (AffineSubspace.comap (sliceMap f e t) (A i)).direction =
        ∑ i, n i * hw i t := by
      have hweight (i : ι) : hw i t =
          if (slice f e t (C i)).Nonempty then
            (-1 : ℤ) ^ finrank ℝ (AffineSubspace.comap (sliceMap f e t) (A i)).direction
          else 0 := by
        simpa only [hw, cst, a, b, c] using
          ((hcell i).ite_neg_one_pow_finrank_direction_comap_sliceMap f he t (hp i)).symm
      symm
      refine Finset.sum_congr_set {i | (slice f e t (C i)).Nonempty} _ _
        (fun i hi => ?_) (fun i hi => ?_)
      · have hs : (slice f e t (C i)).Nonempty := hi
        rw [hweight, ite_eq_left hs]
      · have hs : ¬ (slice f e t (C i)).Nonempty := hi
        rw [hweight, ite_eq_right hs, mul_zero]
    rw [← hsub, hSlices t]
    by_cases hne : (slice f e t K).Nonempty
    · rw [ite_eq_left hne, Set.indicator_of_mem ((slice_nonempty_iff f he t K).1 hne),
        Pi.one_apply]
    · rw [ite_eq_right hne,
        Set.indicator_of_notMem (fun h => hne ((slice_nonempty_iff f he t K).2 h))]
  simpa only [Set.image_nonempty] using
      sum_mul_neg_one_pow_eq_ite (fun i => finrank ℝ (A i).direction) n cst a b c (f '' K)
        (hKc.linear_image f.toLinearMap).isPreconnected (hKk.image f.continuous) hab
        (fun i hi h0 => hi (by
          dsimp only [cst]
          rw [Submodule.finrank_eq_zero.mp h0]
          simp)) hslice

/-- If an integer combination of the indicators of finitely many cells is the indicator of a
compact convex set `K`, the same combination of the signs `(-1) ^ dim` is `1` when `K` is
nonempty and `0` otherwise. -/
private theorem euler_cells_aux : ∀ m : ℕ,
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    finrank ℝ V = m →
    ∀ {ι : Type*} [Fintype ι] (C : ι → Set V) (A : ι → AffineSubspace ℝ V) (n : ι → ℤ),
    (∀ i, IsCell (C i) (A i)) →
    ∀ K : Set V, Convex ℝ K → IsCompact K →
    (∀ x, ∑ i, n i * Set.indicator (C i) 1 x = Set.indicator K 1 x) →
    ∑ i, n i * (-1 : ℤ) ^ finrank ℝ (A i).direction = @ite _ K.Nonempty
        (Classical.propDecidable _) 1 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  intro V _ _ _ hm ι _ C A n hcell K hKc hKk hsum
  classical
  rcases m with _ | m
  · have : Subsingleton V := Module.finrank_eq_zero_iff_of_free ℝ V |>.1 hm
    exact IsCell.sum_mul_neg_one_pow_finrank_direction_of_subsingleton hcell (hsum 0)
  · -- Pick a functional `f` with `f e = 1`, slice every cell along the levels of `f`, apply
    -- the induction hypothesis to the slices, and finish with the one-variable count.
    have hpos : 0 < finrank ℝ V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨e, he0⟩ := exists_ne (0 : V)
    obtain ⟨f, he⟩ := SeparatingDual.exists_eq_one (R := ℝ) he0
    have hf : (f : V →ₗ[ℝ] ℝ) ≠ 0 := fun h => by
      have h1 : (f : V →ₗ[ℝ] ℝ) e = 1 := by rw [ContinuousLinearMap.coe_coe]; exact he
      rw [h, LinearMap.zero_apply] at h1
      exact zero_ne_one h1
    let W := LinearMap.ker (f : V →ₗ[ℝ] ℝ)
    have hW : finrank ℝ W = m := by
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
      dsimp only [W]
      omega
    apply euler_cells_step hcell hKc hKk f he
    intro t
    exact ih m (Nat.lt_succ_self m) hW
      (fun i : {i // (slice f e t (C i)).Nonempty} => slice f e t (C i))
      (fun i => AffineSubspace.comap (sliceMap f e t) (A i))
      (fun i => n i)
      (fun i => IsCell.preimage_of_nonempty (sliceMap f e t) (injective_sliceMap f e t)
        (hcell i) i.property)
      (slice f e t K)
      (hKc.affine_preimage _)
      ((ContinuousAffineMap.isClosedEmbedding_of_injective
          (f := ⟨sliceMap f e t, (sliceMap f e t).continuous_of_finiteDimensional⟩)
          (injective_sliceMap f e t)).isCompact_preimage hKk)
      (sum_indicator_slice C n K hsum f e t)

end MainProof

section Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The relative interior of a nonempty bounded convex set with finite-dimensional vector
span is a cell in its affine span. -/
private theorem isCell_intrinsicInterior {F : Set E}
    [FiniteDimensional ℝ (vectorSpan ℝ F)] (hFc : Convex ℝ F) (hFb : IsBounded F)
    (hne : F.Nonempty) : IsCell (intrinsicInterior ℝ F) (affineSpan ℝ F) := by
  refine ⟨intrinsicInterior_subset_affineSpan, ?_, hFc.intrinsicInterior,
    hFb.subset intrinsicInterior_subset, ?_⟩
  · exact (hFc.intrinsicInterior_nonempty).2 hne
  · intro x hx
    exact intrinsicInterior_mem_nhdsWithin_affineSpan hx

/-- The nonempty exposed subsets of `K`. -/
private def nonemptyExposedFaces (K : Set E) : Set (Set E) := {F | IsExposed ℝ K F ∧ F.Nonempty}

private theorem finite_nonemptyExposedFaces {K : Set E} (hK : IsConvexPolytope K) :
    (nonemptyExposedFaces K).Finite :=
  hK.finite_setOf_isExposed.subset fun _ h => h.1

private theorem mem_toFinset_finite_nonemptyExposedFaces {K F : Set E} (hK : IsConvexPolytope K) :
    F ∈ (finite_nonemptyExposedFaces hK).toFinset ↔ IsExposed ℝ K F ∧ F.Nonempty := by
  simp [Set.Finite.mem_toFinset, nonemptyExposedFaces]

end Faces

section EulerFD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The indicators of the relative interiors of the nonempty exposed faces of a polytope sum to
the indicator of the polytope. -/
private theorem sum_indicator_intrinsicInterior {K : Set E} (hK : IsConvexPolytope K) (x : E) :
    ∑ F : (finite_nonemptyExposedFaces hK).toFinset,
      (1 : ℤ) * Set.indicator (intrinsicInterior ℝ (F : Set E)) 1 x = Set.indicator K 1 x := by
  classical
  by_cases hx : x ∈ K
  · obtain ⟨F0, hF0, huniq⟩ :=
      hK.isConvexPolyhedron.existsUnique_isExposed_and_mem_intrinsicInterior hx
    have hF0SF : F0 ∈ (finite_nonemptyExposedFaces hK).toFinset :=
      (mem_toFinset_finite_nonemptyExposedFaces hK).2 ⟨hF0.1, ⟨x, intrinsicInterior_subset hF0.2⟩⟩
    rw [Set.indicator_of_mem hx, Pi.one_apply]
    rw [Fintype.sum_eq_single (⟨F0, hF0SF⟩ : (finite_nonemptyExposedFaces hK).toFinset)]
    · simp [Set.indicator_of_mem hF0.2]
    · intro F hF
      have hn : x ∉ intrinsicInterior ℝ (F : Set E) := fun hxF =>
        hF (Subtype.ext (huniq F
          ⟨((mem_toFinset_finite_nonemptyExposedFaces hK).1 F.property).1, hxF⟩))
      simp [Set.indicator_of_notMem hn]
  · rw [Set.indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun F _ => ?_
    have hFK : (F : Set E) ⊆ K :=
      ((mem_toFinset_finite_nonemptyExposedFaces hK).1 F.property).1.subset
    have : x ∉ intrinsicInterior ℝ (F : Set E) := fun h => hx (hFK (intrinsicInterior_subset h))
    simp [Set.indicator_of_notMem this]

/-- The Euler relation for a polytope in a finite-dimensional space, as a sum over its
nonempty exposed faces. -/
private theorem sum_exposed_eq_one_of_finiteDimensional {K : Set E} (hK : IsConvexPolytope K)
    (hne : K.Nonempty) :
    ∑ F ∈ (finite_nonemptyExposedFaces hK).toFinset,
      (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F) = 1 := by
  classical
  let SF := (finite_nonemptyExposedFaces hK).toFinset
  let C : SF → Set E := fun F => intrinsicInterior ℝ (F : Set E)
  let A : SF → AffineSubspace ℝ E := fun F => affineSpan ℝ (F : Set E)
  have hcell : ∀ F : SF, IsCell (C F) (A F) := by
    intro F
    have hF := (mem_toFinset_finite_nonemptyExposedFaces hK).1 F.property
    have hFp := hK.of_isExposed hF.1
    have := hFp.finiteDimensional_vectorSpan
    exact isCell_intrinsicInterior hFp.convex hFp.isCompact.isBounded hF.2
  have hsum := sum_indicator_intrinsicInterior hK
  have hmain := euler_cells_aux (finrank ℝ E) (V := E) rfl C A (fun _ => 1) hcell K
    hK.convex hK.isCompact hsum
  rw [ite_eq_left hne] at hmain
  have hdim : ∀ F : SF, finrank ℝ (A F).direction = finrank ℝ (vectorSpan ℝ (F : Set E)) := by
    intro F
    simp only [A]
    rw [direction_affineSpan]
  simp only [one_mul, hdim] at hmain
  exact (Finset.sum_coe_sort SF
    (fun F => (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F))).symm.trans hmain

end EulerFD

section Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Euler relation for a polytope, as a sum over its nonempty exposed faces. -/
private theorem sum_exposed_eq_one {K : Set E} (hK : IsConvexPolytope K) (hne : K.Nonempty) :
    ∑ F ∈ (finite_nonemptyExposedFaces hK).toFinset,
      (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F) = 1 := by
  classical
  -- `K` lies in the finite-dimensional span `S` of its extreme points; `P` projects onto `S`.
  let S : Submodule ℝ E := Submodule.span ℝ (K.extremePoints ℝ)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hK.finite_extremePoints
  have hKS : K ⊆ S := by
    intro x hx
    rw [← hK.convexHull_extremePoints] at hx
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hx
  obtain ⟨P, hproj⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have hP : Function.LeftInverse P ((↑) : S → E) := hproj
  have hInv : Set.LeftInvOn ((↑) : S → E) P (S : Set E) :=
    (Subtype.range_val (s := (S : Set E))) ▸ hP.rightInvOn_range
  have hleft : ∀ F ⊆ K, ((↑) '' (P '' F) : Set E) = F := by
    intro F hF
    exact (hInv.mono (hF.trans hKS)).image_image' Subset.rfl
  have hK' : IsConvexPolytope (P '' K) := by
    simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using
      hK.image (P : E →ₗ[ℝ] S).toAffineMap
  refine Eq.trans ?_ (sum_exposed_eq_one_of_finiteDimensional hK' (hne.image P))
  -- `F ↦ P '' F` is a bijection from the faces of `K` onto those of `P '' K`, with inverse
  -- `G ↦ (↑) '' G`, and it keeps the dimension.
  refine Finset.sum_nbij' (fun F => P '' F) (fun G => (↑) '' G) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hFexp, hFne⟩ := (mem_toFinset_finite_nonemptyExposedFaces hK).1 hF
    exact (mem_toFinset_finite_nonemptyExposedFaces hK').2
      ⟨hFexp.image_of_leftInvOn (g := S.subtypeL) (hInv.mono hKS), hFne.image _⟩
  · intro G hG
    obtain ⟨hGexp, hGne⟩ := (mem_toFinset_finite_nonemptyExposedFaces hK').1 hG
    have h := hGexp.image_of_leftInvOn (f := ((↑) : S → E)) (g := P) (hP.leftInvOn _)
    rw [hleft K Subset.rfl] at h
    exact (mem_toFinset_finite_nonemptyExposedFaces hK).2 ⟨h, hGne.image _⟩
  · intro F hF
    exact hleft F ((mem_toFinset_finite_nonemptyExposedFaces hK).1 hF).1.subset
  · intro G _
    exact (hP.leftInvOn G).image_image' Subset.rfl
  · intro F hF
    have hFK := ((mem_toFinset_finite_nonemptyExposedFaces hK).1 hF).1.subset
    have hinj : Function.Injective S.subtype.toAffineMap := by
      simpa only [LinearMap.coe_toAffineMap, Submodule.coe_subtype] using
        (Subtype.val_injective : Function.Injective (Subtype.val : S → E))
    have hdim := S.subtype.toAffineMap.finrank_vectorSpan_image_of_injective hinj (P '' F)
    rw [LinearMap.coe_toAffineMap, Submodule.coe_subtype, hleft F hFK] at hdim
    rw [hdim]

/-- The **Euler relation** for a nonempty compact convex polytope `K` in a real normed
space: the alternating sum of its `k`-dimensional face counts over `0 ≤ k ≤ dim K` is `1`.
Each count is the cardinality of a finite set by `Set.IsConvexPolytope.finite_faces`.
The top-dimensional faces include `K` itself by `TauCeti.self_mem_faces`. -/
theorem _root_.Set.IsConvexPolytope.sum_neg_one_pow_mul_ncard_faces_eq_one
    {K : TopologicalSpace.NonemptyCompacts E}
    (hK : IsConvexPolytope (K : Set E)) :
    ∑ k ∈ Finset.range (finrank ℝ (vectorSpan ℝ (K : Set E)) + 1),
      (-1 : ℤ) ^ k * (faces k K).ncard = 1 := by
  classical
  let SF := (finite_nonemptyExposedFaces hK).toFinset
  have hmem (F : Set E) : F ∈ SF ↔ IsExposed ℝ (K : Set E) F ∧ F.Nonempty :=
    mem_toFinset_finite_nonemptyExposedFaces hK
  have hcard : ∀ k, (faces k K).ncard =
      (SF.filter fun F => finrank ℝ (vectorSpan ℝ F) = k).card := by
    intro k
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ SetLike.coe_injective]
    congr 1
    ext F
    simp only [image_coe_faces, Finset.coe_filter, Set.mem_ofPred_eq, hmem, and_assoc]
  have hle : ∀ F ∈ SF, finrank ℝ (vectorSpan ℝ F) ∈
      Finset.range (finrank ℝ (vectorSpan ℝ (K : Set E)) + 1) := by
    intro F hF
    have := hK.finiteDimensional_vectorSpan
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have h := vectorSpan_mono ℝ ((mem_toFinset_finite_nonemptyExposedFaces hK).1 hF).1.subset
    exact Submodule.finrank_mono h
  calc
    _ = ∑ F ∈ SF, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ F) := by
      simpa only [hcard, nsmul_eq_mul, mul_comm] using
        TauCeti.sum_card_filter_nsmul_eq_sum_comp hle (fun k => (-1 : ℤ) ^ k)
    _ = 1 := sum_exposed_eq_one hK K.nonempty

end Euler

end TauCeti
