/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Pairing the endpoints of bounded edges of a simple polyhedron

Consider the inequalities `d i ≤ x (v i)` on a dual space. At a vertex where the active
normals are independent, they form a basis. Its coordinate forms are the outgoing edge
directions. When all vertices are simple, following one of these directions either gives
a ray or brings us to a second vertex, where exactly one active constraint has changed.
`TauCeti.exists_dual_forall_linearIndepOn_activeSet` ensures simplicity simultaneously
for all pairwise intersections of a finite family of simplicial cones after translating
the second cone in each pair by the same generic form.

`TauCeti.exists_involutive_edgeReversal` pairs the two ends of each bounded edge and fixes
the rays. It records the basis exchange, including the sign of the new coordinate, for use
in sums over vertices. No boundedness, lattice or integrality hypothesis is needed.
-/

public noncomputable section

open Module Set Submodule

namespace TauCeti

/-- A single translation puts every pair of finite independent systems of hyperplanes
into general position. At each point the union of the normals vanishing there and the
normals vanishing at its translate is independent, with the two lists kept separate. -/
theorem exists_dual_forall_linearIndepOn_activeSet {𝕜 E P : Type*} {ι : P → Type*}
    [Field 𝕜] [Infinite 𝕜] [AddCommGroup E] [Module 𝕜 E] [Finite (Σ p, ι p)]
    {v : ∀ p, ι p → E} (hv : ∀ p, LinearIndependent 𝕜 (v p)) :
    ∃ δ : Dual 𝕜 E, ∀ p q (x : Dual 𝕜 E), LinearIndepOn 𝕜 (Sum.elim (v p) (v q))
      (activeSet (Dual.eval 𝕜 E ∘ Sum.elim (v p) (v q))
        (Sum.elim 0 (δ ∘ v q)) x) := by
  classical
  let I := Set (Σ p, ι p)
  let W (s : I) := span 𝕜 ((fun i : Σ p, ι p ↦ v i.1 i.2) '' s)
  have hW (p) (t : Set (ι p)) :
      W (Sigma.mk p '' t) = span 𝕜 (range (v p ∘ (Subtype.val : t → ι p))) := by
    simp [W, Set.image_image, Set.range_comp]
  let J := {j : I × I // ¬ Disjoint (W j.1) (W j.2)}
  -- Avoid the annihilator of every nonzero intersection of two of the spans.
  have hex (j : J) : ∃ z ∈ W j.val.1, z ∈ W j.val.2 ∧ z ≠ 0 := by
    simpa only [Submodule.disjoint_def, not_forall, exists_prop] using j.property
  choose z hl hr hn using hex
  obtain ⟨δ, hδ⟩ := exists_dual_forall_apply_ne_zero (K := 𝕜) z hn
  refine ⟨δ, fun p q x ↦ ?_⟩
  let s := activeSet (Dual.eval 𝕜 E ∘ Sum.elim (v p) (v q)) (Sum.elim 0 (δ ∘ v q)) x
  let l : I := Sigma.mk p '' (Sum.inl ⁻¹' s)
  let r : I := Sigma.mk q '' (Sum.inr ⁻¹' s)
  have h₁ : W l ≤ LinearMap.ker x := by
    rw [hW]
    refine span_le.mpr (Set.range_subset_iff.mpr fun i ↦ LinearMap.mem_ker.mpr ?_)
    exact mem_activeSet.mp (Set.mem_preimage.mp i.property)
  have h₂ : W r ≤ LinearMap.ker (x - δ) := by
    rw [hW]
    refine span_le.mpr (Set.range_subset_iff.mpr fun i ↦ LinearMap.mem_ker.mpr ?_)
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact mem_activeSet.mp (Set.mem_preimage.mp i.property)
  have hd : Disjoint (W l) (W r) := by
    by_contra hc
    let j : J := ⟨(l, r), hc⟩
    have hx := LinearMap.mem_ker.mp (h₁ (hl j))
    have hy := LinearMap.mem_ker.mp (h₂ (hr j))
    rw [LinearMap.sub_apply, hx, zero_sub, neg_eq_zero] at hy
    exact hδ j hy
  rw [hW, hW] at hd
  apply (linearIndependent_equiv (Equiv.subtypeSum (p := fun i ↦ i ∈ s)).symm).mp
  exact linearIndependent_sum.mpr ⟨(hv p).comp _ Subtype.val_injective,
    (hv q).comp _ Subtype.val_injective, hd⟩

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Finite ι] {v : ι → E} {d : ι → 𝕜}

local notation "𝒜" => activeSet (Dual.eval 𝕜 E ∘ v) d
local notation "𝒱" => extremePoints 𝕜 (polyhedron (Dual.eval 𝕜 E ∘ v) d)

/-- At a simple vertex of the polyhedron `d i ≤ x (v i)`, the active normals form a basis. -/
def dualVertexBasis (x : 𝒱) (h : LinearIndepOn 𝕜 v (𝒜 x)) : Basis (𝒜 x) 𝕜 E :=
  Basis.mk h (by
    apply top_le_iff.mpr
    rw [← dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
    intro f hf
    exact (mem_extremePoints_polyhedron_iff.mp x.property).2 f fun i hi ↦
      (mem_dualAnnihilator f).mp hf _ (subset_span ⟨⟨i, hi⟩, rfl⟩))

@[simp]
theorem dualVertexBasis_apply (x : 𝒱) (h : LinearIndepOn 𝕜 v (𝒜 x)) (i : 𝒜 x) :
    dualVertexBasis x h i = v i := Basis.mk_apply _ _ _

/-- In the vertex basis an active normal has a single unit coordinate. -/
@[simp]
theorem dualVertexBasis_repr_self (x : 𝒱) (h : LinearIndepOn 𝕜 v (𝒜 x)) (i : 𝒜 x) :
    (dualVertexBasis x h).repr (v i) = Finsupp.single i 1 := by
  rw [← dualVertexBasis_apply x h i, Basis.repr_self]

variable (h : ∀ x : extremePoints 𝕜 (polyhedron (Dual.eval 𝕜 E ∘ v) d),
  LinearIndepOn 𝕜 v (activeSet (Dual.eval 𝕜 E ∘ v) d x))

local notation "𝓕" => Σ x : 𝒱, Set.Elem (𝒜 x)

private abbrev edgeDir (u : 𝓕) := (dualVertexBasis u.1 (h u.1)).coord u.2

/-- A step along a bounded edge, with the constraint hit at the far end marked. -/
private def EdgeStep (u w : 𝓕) : Prop :=
  (∃ t : 𝕜, 0 < t ∧ w.1.val = u.1.val + t • edgeDir h u) ∧ edgeDir h u (v w.2) < 0

private theorem active_along_edge (u : 𝓕) (i : 𝒜 u.1) (hi : i ≠ u.2) (t : 𝕜) :
    i.val ∈ 𝒜 (u.1.val + t • edgeDir h u) := by
  classical
  have ha : u.1.val (v i) = d i := mem_activeSet.mp i.property
  simp [edgeDir, ha, hi]

private theorem first_hit (u : 𝓕) (hneg : ∃ i, edgeDir h u (v i) < 0) :
    ∃ (t : 𝕜) (j : ι), 0 < t ∧ edgeDir h u (v j) < 0 ∧
      u.1.val + t • edgeDir h u ∈ polyhedron (Dual.eval 𝕜 E ∘ v) d ∧
      j ∈ 𝒜 (u.1.val + t • edgeDir h u) := by
  classical
  let := Fintype.ofFinite ι
  let s := Finset.univ.filter fun i ↦ edgeDir h u (v i) < 0
  let r := fun i ↦ (u.1.val (v i) - d i) / (-edgeDir h u (v i))
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image r (by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hn : edgeDir h u (v j) < 0 := (Finset.mem_filter.mp hj).2
  have hx (i : ι) : d i ≤ u.1.val (v i) := (mem_polyhedron.mp u.1.property.1) i
  have ht : 0 < r j := by
    refine div_pos (sub_pos.mpr ((hx j).lt_of_ne fun he ↦ ?_)) (neg_pos.mpr hn)
    have hnonneg (i : 𝒜 u.1) : 0 ≤ edgeDir h u (v i) := by
      simp [edgeDir, Finsupp.single_apply]
      split <;> simp
    exact hn.not_ge (hnonneg ⟨j, mem_activeSet.mpr he.symm⟩)
  refine ⟨r j, j, ht, hn, mem_polyhedron.mpr fun i ↦ ?_, ?_⟩
  · simp only [Function.comp_apply, Dual.eval_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    by_cases hi : edgeDir h u (v i) < 0
    · have hle := (le_div_iff₀ (neg_pos.mpr hi)).mp
        (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      linarith
    exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht.le (le_of_not_gt hi)))
  · simp only [mem_activeSet, Function.comp_apply, Dual.eval_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    have he : r j * (-edgeDir h u (v j)) = u.1.val (v j) - d j :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)
    linarith

private theorem exists_edgeStep (u : 𝓕) (hneg : ∃ i, edgeDir h u (v i) < 0) :
    ∃ w, EdgeStep h u w := by
  classical
  obtain ⟨t, j, ht, hn, hy, hj⟩ := first_hit h u hneg
  have hv : u.1.val + t • edgeDir h u ∈ 𝒱 := by
    refine mem_extremePoints_polyhedron_iff.mpr ⟨hy, fun f hf ↦ ?_⟩
    -- A form killing the common normals is a multiple of the edge direction.
    have he : f = f (v u.2) • edgeDir h u := by
      apply (dualVertexBasis u.1 (h u.1)).ext
      intro i
      by_cases hi : i = u.2
      · simp [hi, edgeDir]
      simp only [dualVertexBasis_apply, LinearMap.smul_apply, edgeDir, Basis.coord_apply,
        dualVertexBasis_repr_self, Finsupp.single_apply, ite_eq_right (Ne.symm hi), smul_zero]
      exact hf i (active_along_edge h u i hi t)
    have hz : f (v j) = 0 := hf j hj
    rw [he, LinearMap.smul_apply, smul_eq_mul] at hz
    rw [he, (mul_eq_zero.mp hz).resolve_right hn.ne, zero_smul]
  exact ⟨⟨⟨_, hv⟩, ⟨j, hj⟩⟩, ⟨t, ht, rfl⟩, hn⟩

private theorem EdgeStep.exchange {u w : 𝓕} (hs : EdgeStep h u w) :
    ∃ e : 𝒜 u.1 ≃ 𝒜 w.1, e u.2 = w.2 ∧ ∀ i, i ≠ u.2 → (e i).val = i.val := by
  classical
  obtain ⟨⟨t, _, hw⟩, hn⟩ := hs
  have hnew (i : 𝒜 u.1) : i.val ≠ w.2.val := by
    intro hi
    rw [← hi, edgeDir, Basis.coord_apply, dualVertexBasis_repr_self, Finsupp.single_apply] at hn
    split at hn <;> linarith
  have hkeep (i : 𝒜 u.1) (hi : i ≠ u.2) : i.val ∈ 𝒜 w.1 := by
    rw [hw]
    exact active_along_edge h u i hi t
  let f (i : 𝒜 u.1) : 𝒜 w.1 := if hi : i = u.2 then w.2 else ⟨i, hkeep i hi⟩
  have hf : Function.Bijective f := by
    let := Fintype.ofFinite (𝒜 u.1)
    let := Fintype.ofFinite (𝒜 w.1)
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · intro i j he
      have he' := congrArg Subtype.val he
      dsimp [f] at he'
      split at he' <;> split at he'
      · exact ‹i = u.2›.trans ‹j = u.2›.symm
      · exact (hnew j he'.symm).elim
      · exact (hnew i he').elim
      · exact Subtype.ext he'
    · rw [← finrank_eq_card_basis (dualVertexBasis u.1 (h u.1)),
        ← finrank_eq_card_basis (dualVertexBasis w.1 (h w.1))]
  exact ⟨Equiv.ofBijective f hf, by simp [f], fun i hi ↦ by simp [f, hi]⟩

private theorem EdgeStep.symm {u w : 𝓕} (hs : EdgeStep h u w) : EdgeStep h w u := by
  classical
  obtain ⟨e, he, hkeep⟩ := hs.exchange h
  obtain ⟨⟨t, ht, hw⟩, hn⟩ := hs
  have hd : edgeDir h u = edgeDir h u (v w.2) • edgeDir h w := by
    apply (dualVertexBasis w.1 (h w.1)).ext
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    by_cases hi : i = u.2
    · simp [hi, he, edgeDir]
    have hne : e i ≠ w.2 := he ▸ e.injective.ne hi
    rw [dualVertexBasis_apply, LinearMap.smul_apply]
    have hz : edgeDir h w (v (e i)) = 0 := by simp [edgeDir, hne]
    rw [hz, smul_zero, hkeep i hi]
    simp [edgeDir, hi]
  refine ⟨⟨-(t * edgeDir h u (v w.2)), neg_pos.mpr (mul_neg_of_pos_of_neg ht hn), ?_⟩, ?_⟩
  · ext a
    simp only [hw, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, neg_mul, mul_assoc]
    have heq := DFunLike.congr_fun hd a
    rw [LinearMap.smul_apply, smul_eq_mul] at heq
    rw [← heq, add_neg_cancel_right]
  · have heq := DFunLike.congr_fun hd (v u.2)
    rw [edgeDir, Basis.coord_apply, dualVertexBasis_repr_self, Finsupp.single_eq_same,
      LinearMap.smul_apply, smul_eq_mul] at heq
    exact neg_of_mul_pos_right (heq ▸ zero_lt_one) hn.le

private theorem EdgeStep.le {u w : 𝓕} {t s : 𝕜}
    (hw : w.1.val = u.1.val + t • edgeDir h u) (hn : edgeDir h u (v w.2) < 0)
    (hs : u.1.val + s • edgeDir h u ∈ polyhedron (Dual.eval 𝕜 E ∘ v) d) : s ≤ t := by
  have he : w.1.val (v w.2) = d w.2 := mem_activeSet.mp w.2.property
  have hle : d w.2 ≤ (u.1.val + s • edgeDir h u) (v w.2) := mem_polyhedron.mp hs _
  simp only [hw] at he
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he hle
  by_contra! hlt
  linarith [mul_lt_mul_of_neg_right hlt hn]

private theorem EdgeStep.unique {u w z : 𝓕} (hw : EdgeStep h u w) (hz : EdgeStep h u z) :
    w = z := by
  classical
  have he : w.1 = z.1 := by
    obtain ⟨⟨t, _, hwt⟩, hn⟩ := hw
    obtain ⟨⟨s, _, hzs⟩, hm⟩ := hz
    have hts : t = s := le_antisymm
      (EdgeStep.le h hzs hm (hwt ▸ w.1.property.1))
      (EdgeStep.le h hwt hn (hzs ▸ z.1.property.1))
    exact Subtype.ext (by rw [hwt, hzs, hts])
  obtain ⟨e, hew, hkeep⟩ := hw.exchange h
  rcases w with ⟨y, j⟩
  rcases z with ⟨z, k⟩
  dsimp only at he
  subst z
  obtain ⟨i, rfl⟩ := e.surjective k
  by_cases hi : i = u.2
  · rw [hi, hew]
  have hn : edgeDir h u (v (e i)) < 0 := hz.2
  simp [hkeep i hi, edgeDir, hi] at hn

/-- **Edge reversal for simple polyhedra.** A flag marks the active constraint to leave
at a vertex. A ray has nonnegative derivative on every normal and is fixed. Otherwise the
other end of the edge is reached at positive time. The marked constraint there is the one
that replaces the old one, with strictly negative derivative along the original direction. -/
theorem exists_involutive_edgeReversal :
    ∃ τ : 𝓕 → 𝓕, Function.Involutive τ ∧ ∀ u,
      let φ := (dualVertexBasis u.1 (h u.1)).coord u.2
      (τ u = u ∧ ∀ i, 0 ≤ φ (v i)) ∨
        ((∃ t : 𝕜, 0 < t ∧ (τ u).1.val = u.1.val + t • φ) ∧ φ (v (τ u).2) < 0 ∧
          ∃ e : 𝒜 u.1 ≃ 𝒜 (τ u).1, e u.2 = (τ u).2 ∧ ∀ i, i ≠ u.2 → (e i).val = i.val) := by
  classical
  have hex (u : 𝓕) : ∃ w, (w = u ∧ ∀ i, 0 ≤ edgeDir h u (v i)) ∨ EdgeStep h u w := by
    by_cases hu : ∀ i, 0 ≤ edgeDir h u (v i)
    · exact ⟨u, .inl ⟨rfl, hu⟩⟩
    push Not at hu
    obtain ⟨w, hw⟩ := exists_edgeStep h u hu
    exact ⟨w, .inr hw⟩
  choose τ hτ using hex
  refine ⟨τ, fun u ↦ ?_, fun u ↦ (hτ u).imp_right fun hs ↦ ⟨hs.1, hs.2, hs.exchange h⟩⟩
  rcases hτ u with ⟨he, _⟩ | hs
  · rw [he, he]
  rcases hτ (τ u) with ⟨_, hn⟩ | ht
  · exact (not_lt_of_ge (hn _) (hs.symm h).2).elim
  exact ht.unique h (hs.symm h)

end TauCeti
