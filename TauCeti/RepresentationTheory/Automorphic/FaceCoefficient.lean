/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Basic
public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Facet
public import TauCeti.RepresentationTheory.Automorphic.ChamberExpansion
import TauCeti.LinearAlgebra.Basis.Block

/-!
# Common face coefficients in Arthur's splitting formula

In the chamber expansion (17.9) the coefficient indexed by a parabolic `Q` must be
independent of the choice of chamber inside `Q` before it can be taken outside the
inner sum in (17.8). We compare two expansions on a shared face. The coroots normal
to the face span the same subspace, and the remaining coroots match up to positive
rescaling modulo that subspace.

The two changes of lattice, for the full denominator and for a partial denominator,
have a common determinant factor on the partial coroot space. Their ratio cancels
the rescaling of the free coordinates on the face. Thus equality of the members on
the linear span of the face gives equality of the coefficients of all its subfaces.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.4, (17.8)–(17.9), pp. 97–98.
-/

public noncomputable section

open Finset MeasureTheory Module Submodule ZLattice TauCeti.ArthurFamily
open scoped RealInnerProductSpace

-- A fixed Haar measure is needed only on finite-dimensional subspaces, even if
-- the ambient parameter space is infinite-dimensional.
local instance {V I : Type*} [AddCommMonoid V] [Module ℝ V] [Finite I]
    (v : I → V) : Module.Finite ℝ (span ℝ (Set.range v)) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range v)

-- Compare the two finite families inside the ambient space, where the projection
-- and the measure on their span are defined.
private theorem Module.Basis.span_eq_of_mem_span_image {E ι κ : Type*} [AddCommGroup E] [Module ℝ E]
    {W : Submodule ℝ E} (b : Basis ι ℝ W) (c : Basis κ ℝ W) (e : ι ≃ κ) {s : Finset ι}
    (h : ∀ i ∈ s, c (e i) ∈ span ℝ (b '' (s : Set ι))) :
    span ℝ (Set.range ((fun i ↦ (c (e i) : E)) ∘ (Subtype.val : ↥s → ι))) =
      span ℝ (Set.range ((fun i ↦ (b i : E)) ∘ (Subtype.val : ↥s → ι))) := by
  have hb := b.linearIndependent_coe_basis.comp (Subtype.val : ↥s → ι) Subtype.val_injective
  have hc := c.linearIndependent_coe_basis.comp (e ∘ (Subtype.val : ↥s → ι))
    (e.injective.comp Subtype.val_injective)
  refine eq_of_le_of_finrank_eq (span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)) ?_
  · rw [Set.range_comp, Subtype.range_coe]
    have hm := apply_mem_span_image_of_mem_span W.subtype (h i i.property)
    rw [Set.image_image] at hm
    exact hm
  · exact (finrank_span_eq_card hc).trans (finrank_span_eq_card hb).symm

section Normalization

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Submodule ℝ E}
  (μ : ∀ U : Submodule ℝ E, Measure U)

/-- Compute the normalization using any basis of the same set of coroots in the
ambient space. This transports the lattice and the fixed measure together. -/
theorem LinearIndependent.arthurNormalization_eq_of_range {v : ι → E}
    (hv : LinearIndependent ℝ v) (s : Finset ι)
    [(μ (span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι))))).IsAddHaarMeasure] (a : Basis κ ℝ W)
    (ha : Set.range (W.subtype ∘ a) = v '' (s : Set ι)) :
    (hv.arthurNormalization s (μ _) : ℂ) =
      Complex.I ^ #s / (covolume (span ℤ (Set.range a)) (μ W) : ℂ) := by
  have hW : span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι))) = W := by
    rw [Set.range_comp, Subtype.range_coe, ← ha]
    exact a.span_range_coe
  subst W
  let b := Basis.span (hv.comp (Subtype.val : ↥s → ι) Subtype.val_injective)
  have hab : Set.range a = Set.range b := by
    apply Subtype.val_injective.image_injective
    rw [← Set.range_comp, ← Set.range_comp]
    refine ha.trans ?_
    rw [← (Subtype.range_coe (s := (s : Set ι))), ← Set.range_comp]
    congr 1
    funext i
    exact (Basis.coe_span_apply _ _).symm
  rw [hab, hv.coe_arthurNormalization]

namespace Module.Basis

variable [hμ : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], (μ U).IsAddHaarMeasure]
  (b : Basis ι ℝ W) (c : Basis κ ℝ W) (e : ι ≃ κ) {r : ι → ℝ} {t s : Finset ι}
  [Fintype ι] [DecidableEq ι]

/-- The change of the partial normalization for a set `s` of coroots when the remaining
coroots change diagonally modulo their span. The determinant of the full change of basis
is taken after matching the indices. The absolute value allows either orientation. -/
theorem arthurNormalization_mul_abs_det
    (h : ∀ i, c (e i) - r i • b i ∈ span ℝ (b '' (s : Set ι))) :
    (c.linearIndependent_coe_basis.arthurNormalization (s.map e.toEmbedding) (μ _) : ℂ) *
        ↑|b.det (c.reindex e.symm)| =
      (b.linearIndependent_coe_basis.arthurNormalization s (μ _) : ℂ) * ↑|∏ i ∈ sᶜ, r i| := by
  -- Compute both partial covolumes in the same normal space.
  let V := span ℝ (Set.range ((fun i ↦ (b i : E)) ∘ (Subtype.val : ↥s → ι)))
  have hV : V ≤ W := span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (b i).property)
  let a := Basis.span (b.linearIndependent_coe_basis.comp
    (Subtype.val : ↥s → ι) Subtype.val_injective)
  let a' : Basis s ℝ V := Basis.ofSpanEq (c.linearIndependent_coe_basis.comp
    (e ∘ (Subtype.val : ↥s → ι)) (e.injective.comp Subtype.val_injective))
    (b.span_eq_of_mem_span_image c e fun i hi ↦
      (sub_mem_iff_left _ (smul_mem _ (r i) (subset_span (Set.mem_image_of_mem b hi)))).mp (h i))
  have ha (i : s) : inclusion hV (a i) = b i := Subtype.ext (Basis.coe_span_apply _ _)
  have ha' (i : s) : inclusion hV (a' i) = c (e i) := by
    ext
    simp [a']
  have hra : Set.range (V.subtype ∘ a) = (fun i ↦ (b i : E)) '' (s : Set ι) := by
    have he : V.subtype ∘ a = (fun i ↦ (b i : E)) ∘ (Subtype.val : ↥s → ι) :=
      funext fun i ↦ congrArg Subtype.val (ha i)
    rw [he, Set.range_comp, Subtype.range_coe]
  have hra' : Set.range (V.subtype ∘ a') =
      (fun i ↦ (c i : E)) '' (s.map e.toEmbedding : Set κ) := by
    have he : V.subtype ∘ a' = (fun i ↦ (c (e i) : E)) ∘ (Subtype.val : ↥s → ι) :=
      funext fun i ↦ congrArg Subtype.val (ha' i)
    rw [he, Set.range_comp, Subtype.range_coe, Finset.coe_map, Set.image_image]
    rfl
  -- The determinant on this space is the block shared by the two changes of lattice.
  have hd : b.det (c.reindex e.symm) = a.det a' * ∏ i ∈ sᶜ, r i :=
    b.det_eq_det_mul_prod_of_sub_smul_mem_span_image a (inclusion hV) ha
      (fun i ↦ by simpa only [reindex_apply, Equiv.symm_symm] using ha' i)
      (fun i _ ↦ by simpa only [reindex_apply, Equiv.symm_symm] using h i)
  rw [LinearIndependent.arthurNormalization_eq_of_range μ _ _ a' hra',
    LinearIndependent.arthurNormalization_eq_of_range μ _ _ a hra, card_map,
    covolume_span_eq_abs_det_mul a, hd, abs_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  have hn := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (a.isUnit_det a').ne_zero)
  rw [div_mul_eq_div_div, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hn]

variable [Fintype κ] [DecidableEq κ]

private theorem arthurNormalization_div_mul_prod
    (h : ∀ i, c (e i) - r i • b i ∈ span ℝ (b '' (↑(tᶜ) : Set ι)))
    (hr : 0 < ∏ i ∈ t, r i) :
    (c.linearIndependent_coe_basis.arthurNormalization univ (μ _) : ℂ) /
        c.linearIndependent_coe_basis.arthurNormalization (e.finsetCongr t)ᶜ (μ _) *
        ↑(∏ i ∈ t, r i) =
      (b.linearIndependent_coe_basis.arthurNormalization univ (μ _) : ℂ) /
        b.linearIndependent_coe_basis.arthurNormalization tᶜ (μ _) := by
  have hfull := b.arthurNormalization_mul_abs_det μ (hμ := hμ) c e (s := univ) (r := r)
    (by simp [b.span_eq])
  have hp := b.arthurNormalization_mul_abs_det μ (hμ := hμ) c e h
  have he : (e.finsetCongr t)ᶜ = (tᶜ).map e.toEmbedding := by
    ext j
    simp
  rw [Finset.map_univ_equiv, compl_univ, prod_empty, abs_one, Complex.ofReal_one, mul_one] at hfull
  rw [compl_compl, abs_of_pos hr, ← he] at hp
  have hd := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (b.isUnit_det (c.reindex e.symm)).ne_zero)
  rw [← mul_div_mul_right _ _ hd, hfull, hp, div_mul_eq_div_div,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

end Module.Basis

end Normalization

namespace Module.Basis

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Submodule ℝ E}
  (μ : ∀ U : Submodule ℝ E, Measure U)
  [hμ : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], (μ U).IsAddHaarMeasure]
  (b : Basis ι ℝ W) (c : Basis κ ℝ W) (e : ι ≃ κ) {r : ι → ℝ} {t : Finset ι}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [MeasurableSpace E] [BorelSpace E] in
/-- If each omitted coroot of the second system is in the span of the omitted coroots
of the first, the face projections coincide. -/
theorem faceProjection_eq_of_mem_span_image
    (h : ∀ i ∈ tᶜ, c (e i) ∈ span ℝ (b '' (↑(tᶜ) : Set ι))) :
    faceProjection (fun i ↦ (b i : E)) t =
      faceProjection (fun i ↦ (c i : E)) (e.finsetCongr t) := by
  rw [faceProjection_def, faceProjection_def]
  congr! 2
  rw [← b.span_eq_of_mem_span_image c e h]
  have he : (e.finsetCongr t)ᶜ = (tᶜ).map e.toEmbedding := by ext; simp
  rw [Set.range_comp, Subtype.range_coe, Set.range_comp, Subtype.range_coe, he,
    Finset.coe_map, Set.image_image]
  rfl

variable [NormedAddCommGroup F] [NormedSpace ℂ F]
  {d d' : E → F} {q : Finset ι → E → F} {q' : Finset κ → E → F}

/-- **Gluing the chamber coefficients along a common face.** Suppose that, modulo
the span of the omitted coroots, the two systems agree up to positive scaling of each
free coordinate. Agreement of the members on the linear span of the face is equivalent
to equality of the coefficients for this face and every subface, as functions on the
whole parameter space. Measures are fixed per subspace, independently of the bases. -/
theorem eqOn_iff_forall_eq_of_isCorootExpansion
    (h : ∀ i, c (e i) - r i • b i ∈ span ℝ (b '' (↑(tᶜ) : Set ι))) (hr : ∀ i ∈ t, 0 < r i)
    (hb : IsCorootExpansion b.linearIndependent_coe_basis (fun _ ↦ μ _) d q)
    (hc : IsCorootExpansion c.linearIndependent_coe_basis (fun _ ↦ μ _) d' q') :
    Set.EqOn d d' {x | ∀ i ∉ t, ⟪(b i : E), x⟫ = 0} ↔
      ∀ u ⊆ t, q u = q' (e.finsetCongr u) := by
  have hu (u : Finset ι) (hut : u ⊆ t) (i : ι) :
      c (e i) - r i • b i ∈ span ℝ (b '' (↑(uᶜ) : Set ι)) :=
    span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.compl_subset_compl.mpr hut))) (h i)
  have hval (x : E) (hx : ∀ i ∉ t, ⟪(b i : E), x⟫ = 0) (i : ι) :
      ⟪(c (e i) : E), x⟫ = r i * ⟪(b i : E), x⟫ := by
    have hk : span ℝ (b '' (↑(tᶜ) : Set ι)) ≤ LinearMap.ker ((innerₗ E x).comp W.subtype) := by
      refine span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      exact (real_inner_comm _ _).trans (hx j (mem_compl.mp hj))
    have hz := LinearMap.mem_ker.mp (hk (h i))
    simpa [real_inner_comm x, real_inner_smul_right, inner_sub_right, sub_eq_zero] using hz
  have hface (x : E) (hx : ∀ i ∉ t, ⟪(b i : E), x⟫ = 0) (i : ι) (hi : i ∉ t) :
      ⟪(c (e i) : E), x⟫ = 0 := by rw [hval x hx, hx i hi, mul_zero]
  let a := fun u : Finset ι ↦ b.linearIndependent_coe_basis.arthurNormalization uᶜ (μ _)
  let a' := fun u : Finset ι ↦
    c.linearIndependent_coe_basis.arthurNormalization (e.finsetCongr u)ᶜ (μ _)
  -- The positive factors in the evaluations cancel those in the covolume ratio.
  have hθ (x : E) (hx : ∀ i ∉ t, ⟪(b i : E), x⟫ = 0) (u : Finset ι) (hut : u ⊆ t) :
      theta (fun i ↦ _root_.innerSL ℝ (b i : E)) u ((a ∅ : ℂ) / a u) x =
        theta (fun i ↦ _root_.innerSL ℝ (c (e i) : E)) u ((a' ∅ : ℂ) / a' u) x := by
    have he := b.arthurNormalization_div_mul_prod μ (hμ := hμ) c e (hu u hut)
      (prod_pos fun i hi ↦ hr i (hut hi))
    simp only [theta_def, innerSL_apply_apply, hval x hx, Complex.ofReal_mul, prod_mul_distrib,
      ← Complex.ofReal_prod, ← mul_assoc]
    dsimp only [a, a']
    rw [Equiv.finsetCongr_apply e ∅, map_empty, compl_empty, compl_empty, he]
  have hc' := hc.reindex e
  constructor
  · exact fun hd ↦ hb.eq_of_eqOn hc'
      (fun u _ ↦ b.linearIndependent_coe_basis.innerSL_comp_faceProjection_eq_zero_iff u)
      (fun u hut ↦ b.faceProjection_eq_of_mem_span_image c e fun i hi ↦
        (sub_mem_iff_left _ (smul_mem _ (r i) (subset_span (Set.mem_image_of_mem b hi)))).mp
          (hu u hut i)) hface hθ hd
  · intro hq x hx
    rw [hb.eq_sum_powerset (t := t) hx, hc'.eq_sum_powerset (t := t) (hface x hx)]
    exact sum_congr rfl fun u hu ↦ congrArg₂ (· • ·)
      (hθ x hx u (mem_powerset.mp hu)) (congrFun (hq u (mem_powerset.mp hu)) x)

/-- **Independence of the chamber containing a face.** If the two closed dual faces
agree and the two members agree on the corresponding linear space, their coefficients
are identical. This identifies the common function `d'_Q` in the chamber expansions
without choosing any identification of the two systems of simple coroots. -/
theorem eq_of_dualFace_eq_of_isCorootExpansion {t' : Finset κ}
    (h : b.dualFace ↑(tᶜ) = c.dualFace ↑(t'ᶜ))
    (hd : Set.EqOn d d' {x | ∀ i ∉ t, ⟪(b i : E), x⟫ = 0})
    (hb : IsCorootExpansion b.linearIndependent_coe_basis (fun _ ↦ μ _) d q)
    (hc : IsCorootExpansion c.linearIndependent_coe_basis (fun _ ↦ μ _) d' q') :
    q t = q' t' := by
  -- Any matching of the normal indices suffices. The face determines the free rays.
  have hs := le_antisymm (c.span_image_le_of_dualFace_subset b h.symm.subset)
    (b.span_image_le_of_dualFace_subset c h.subset)
  have hcard : Fintype.card ↥(tᶜ) = Fintype.card ↥(t'ᶜ) := by
    rw [← finrank_span_eq_card (b.linearIndependent.comp (Subtype.val : ↥(tᶜ) → ι)
        Subtype.val_injective),
      ← finrank_span_eq_card (c.linearIndependent.comp (Subtype.val : ↥(t'ᶜ) → κ)
        Subtype.val_injective)]
    apply congrArg (fun V : Submodule ℝ W ↦ finrank ℝ V)
    rw [Set.range_comp, Subtype.range_coe, Set.range_comp, Subtype.range_coe, hs]
  let n := Fintype.equivOfCardEq hcard
  obtain ⟨e, he, hp, hz⟩ := b.exists_equiv_of_dualFace_eq c h n
  have ht : e.finsetCongr t = t' := by
    have hmap : (tᶜ).map e.toEmbedding = t'ᶜ := by
      apply eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        exact (he ⟨i, hi⟩).symm ▸ (n ⟨i, hi⟩).property
      · simpa only [card_map, Fintype.card_coe] using hcard.ge
    apply compl_injective
    rw [← hmap]
    ext
    simp
  let r := fun i ↦ b.repr (c (e i)) i
  have hr (i : ι) (hi : i ∈ t) : 0 < r i := hp i (by simpa using hi)
  have hm (i : ι) : c (e i) - r i • b i ∈ span ℝ (b '' (↑(tᶜ) : Set ι)) := by
    apply b.mem_span_image_iff_repr_eq_zero.mpr
    intro k hk
    by_cases hki : k = i
    · simp [hki, r]
    simp [hki, hz i k hk hki]
  have heq := (b.eqOn_iff_forall_eq_of_isCorootExpansion μ (hμ := hμ) c e hm hr hb hc).mp hd
  exact (heq t (Subset.refl _)).trans (congrArg q' ht)

end Module.Basis
