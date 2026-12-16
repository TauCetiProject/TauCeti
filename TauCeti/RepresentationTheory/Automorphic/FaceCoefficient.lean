/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Facet
public import TauCeti.RepresentationTheory.Automorphic.ChamberExpansion
import TauCeti.Data.Finset.Equiv
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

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

open Finset MeasureTheory Module Submodule TauCeti.ArthurFamily
open scoped RealInnerProductSpace

attribute [local instance] Module.Finite.span_range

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
  rw [← b.span_eq_of_mem_span_image c e h, e.compl_finsetCongr,
    Set.range_comp (fun i ↦ (c i : E)), Subtype.range_coe, image_coe_map_equiv]
  simp only [Function.comp_def]

variable [NormedAddCommGroup F] [NormedSpace ℂ F]
  {d d' : E → F} {q : Finset ι → E → F} {q' : Finset κ → E → F}

/-- **Gluing the chamber coefficients along a common face.** Suppose that, modulo
the span of the omitted coroots, the two systems agree up to positive scaling of each
free coordinate. Agreement of the members on the linear span of the face is equivalent
to equality of the coefficients for this face and every subface, as functions on the
whole parameter space. Measures are fixed per subspace, independently of the bases. -/
theorem eqOn_iff_forall_eq_of_isCorootExpansion
    (h : ∀ i, c (e i) - r i • b i ∈ span ℝ (b '' (↑(tᶜ) : Set ι))) (hr : ∀ i ∈ t, 0 < r i)
    (hb : b.linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _) d q)
    (hc : c.linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _) d' q') :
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
  let a := fun u : Finset ι ↦
    (b.linearIndependent_coe_basis.comp (Subtype.val : ↥(uᶜ) → ι)
      Subtype.val_injective).arthurNormalization (μ _)
  let a' := fun u : Finset ι ↦
    (c.linearIndependent_coe_basis.comp (Subtype.val : ↥((e.finsetCongr u)ᶜ) → κ)
      Subtype.val_injective).arthurNormalization (μ _)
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
    (hb : b.linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _) d q)
    (hc : c.linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _) d' q') :
    q t = q' t' := by
  -- Any matching of the normal indices suffices. The face determines the free rays.
  have hs := le_antisymm (c.span_image_le_of_dualFace_subset b h.symm.subset)
    (b.span_image_le_of_dualFace_subset c h.subset)
  have hcard : Fintype.card ↥(tᶜ) = Fintype.card ↥(t'ᶜ) := by
    simpa only [b.linearIndependent.finrank_span_image, c.linearIndependent.finrank_span_image,
      Set.ncard_coe_finset, Fintype.card_coe] using
      congrArg (fun V : Submodule ℝ W ↦ finrank ℝ V) hs
  let n := Fintype.equivOfCardEq hcard
  obtain ⟨e, he, hp, hz⟩ := b.exists_equiv_of_dualFace_eq c h n
  have ht : e.finsetCongr t = t' := by
    have hmap : (tᶜ).map e.toEmbedding = t'ᶜ := by
      apply eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        exact (he ⟨i, hi⟩).symm ▸ (n ⟨i, hi⟩).property
      · simpa only [card_map, Fintype.card_coe] using hcard.ge
    exact compl_injective ((e.compl_finsetCongr t).trans hmap)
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
