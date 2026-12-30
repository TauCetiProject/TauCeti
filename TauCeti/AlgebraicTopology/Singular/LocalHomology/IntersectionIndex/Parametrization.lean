/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex

/-!
# Intersection indices in a local parametrization

The intersection index of two maps `f, g : P → X` at a coincidence is defined through a chart of
`X`, as the local index of a difference of coordinates
(`TauCeti.HomologicalOrientation.intersectionIndex`). This file computes it when `X` is given near
the common value by a parametrization instead: a map `τ : G → X` from an oriented normed space
which is a local homeomorphism at a point `y`, with local index `1` there. If `f = τ ∘ f'` and
`g = τ ∘ g'` near `p`, then the intersection index of `f` and `g` at `p` is the local index of the
difference `f' - g'`
(`TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub_of_parametrization`). Only the
orientation at the single point `y` enters.

## Main results

* `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub_of_parametrization`: the
  intersection index in a local parametrization of the target.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §4 (intersection numbers
  through the difference map) and Chapter VIII, §4 (local indices).
-/

public section

noncomputable section

open Filter Module Set Topology TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

variable {P E G : Type} [TopologicalSpace P] [T2Space P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E P] {n : ℕ} (o : HomologicalOrientation P E n)
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (oG : HomologicalOrientation G G n)

variable {X EX : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [FiniteDimensional ℝ EX] [ChartedSpace EX X] (oX : HomologicalOrientation X EX n)

/-- A parametrization `τ` with local inverse `e.symm` and local index `1` at `y` gives an oriented
chart `L ∘ e.symm` of `X`, for any linear equivalence `L` to the model space: some orientation of
the model space is preserved by the chart at `τ y` and by `L` at the origin. -/
private theorem exists_localIndex_chart_eq_one (hG : finrank ℝ G = n) (hX : finrank ℝ EX = n)
    {τ : C(G, X)} (e : OpenPartialHomeomorph G X) (hτe : ⇑τ = e) {y : G} (hye : y ∈ e.source)
    (hτ₁ : oG.localIndex oX τ y = 1) (L : G ≃L[ℝ] EX)
    (φS : C((⟨e.target, e.open_target⟩ : Opens X), EX)) (hφS : ∀ x, φS x = L (e.symm x)) :
    ∃ oF : HomologicalOrientation EX EX n, oG.localIndex oF ⟨L, L.continuous⟩ 0 = 1 ∧
      ∀ hy : τ y ∈ e.target, (oX.comap (⟨e.target, e.open_target⟩ :
        Opens X).isOpenEmbedding').localIndex oF φS ⟨τ y, hy⟩ = 1 := by
  let S : Opens X := ⟨e.target, e.open_target⟩
  let T : Opens G := ⟨e.source, e.open_source⟩
  let τS : C(T, S) := ⟨fun z ↦ ⟨τ z, by rw [hτe]; exact e.map_source z.property⟩, by fun_prop⟩
  -- Orient the model space so that `L` preserves orientations.
  obtain ⟨oF, hoF⟩ : ∃ oF : HomologicalOrientation EX EX n,
      oG.localIndex oF ⟨L, L.continuous⟩ y = 1 := by
    obtain ⟨oF⟩ := nonempty_of_simplyConnectedSpace (M := EX) hX
    rcases oG.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oF hX
      (f := ⟨L, L.continuous⟩) L.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn
      (mem_univ y) with h | h
    · exact ⟨oF, h⟩
    · exact ⟨-oF, by rw [localIndex_neg_right _ _ hX, h, neg_neg]⟩
  refine ⟨oF, (oG.localIndex_continuousLinearEquiv_eq oF hG hX L 0 y).trans hoF, fun _ ↦ ?_⟩
  -- Near `y`, `L` is the chart after `τ`.
  have h₁ := oG.localIndex_comap oX hX T.isOpenEmbedding' S.isOpenEmbedding' (f := τS) (g := τ)
    (x := ⟨y, hye⟩) (.of_forall fun _ ↦ rfl)
  have h₂ := oG.localIndex_comap oF hX T.isOpenEmbedding' .id (f := φS.comp τS)
    (g := ⟨L, L.continuous⟩) (x := ⟨y, hye⟩) (.of_forall fun z ↦ by
      simp [hφS, τS, hτe, e.left_inv z.property])
  have hinj : Function.Injective φS := fun x x' h ↦ Subtype.ext
    (e.symm.injOn x.property x'.property (L.injective (by simpa only [hφS] using h)))
  rw [comap_id, localIndex_comp _ (oX.comap S.isOpenEmbedding') oF hX
    (eventually_nhdsWithin_of_forall fun z hz h ↦ hz (hinj h)), h₁, hτ₁, mul_one] at h₂
  exact h₂.trans hoF

/-- **The intersection index in a local parametrization.** Let `τ : G → X` be a map from an oriented
normed space which is a local homeomorphism at `y`, with local index `1` there. If `f` and `g` are
given near `p` by `τ ∘ f'` and `τ ∘ g'`, with `f' p = g' p = y`, then the intersection index of `f`
and `g` at `p` is the local index of `f' - g'`. -/
theorem intersectionIndex_eq_localIndex_sub_of_parametrization (hG : finrank ℝ G = n)
    (hX : finrank ℝ EX = n) {τ : C(G, X)} {y : G} (hτ : IsLocalHomeomorphOn τ {y})
    (hτ₁ : oG.localIndex oX τ y = 1) {f g : C(P, X)} {f' g' : C(P, G)} {p : P}
    (hf : ∀ᶠ q in 𝓝 p, f q = τ (f' q)) (hg : ∀ᶠ q in 𝓝 p, g q = τ (g' q)) (hfy : f' p = y)
    (hgy : g' p = y) : o.intersectionIndex oX f g p = o.localIndex oG (f' - g') p := by
  obtain ⟨e, hye, hτe⟩ := hτ y rfl
  let L : G ≃L[ℝ] EX := .ofFinrankEq (hG.trans hX.symm)
  let Lc : C(G, EX) := ⟨L, L.continuous⟩
  -- Read `X` near `τ y` in the chart `φ = L ∘ τ⁻¹` with values in the model space.
  let φ : OpenPartialHomeomorph X EX := e.symm.trans L.toHomeomorph.toOpenPartialHomeomorph
  let S : Opens X := ⟨e.target, e.open_target⟩
  have hyS : τ y ∈ S := by
    rw [hτe]
    exact e.map_source hye
  have hSφ : (S : Set X) ⊆ φ.source := by simp [φ, S]
  obtain ⟨oF, hL₀, hoF⟩ := exists_localIndex_chart_eq_one oG oX hG hX e hτe hye hτ₁ L
    ⟨fun x ↦ φ x, (φ.continuousOn.mono hSφ).domRestrict⟩ fun x ↦ by simp [φ]
  have hfp : f p = τ y := hf.self_of_nhds.trans (congrArg τ hfy)
  have hgp : g p = τ y := hg.self_of_nhds.trans (congrArg τ hgy)
  have hφp : (oX.comap S.isOpenEmbedding').localIndex oF
      ⟨fun x ↦ φ x, (φ.continuousOn.mono hSφ).domRestrict⟩ ⟨f p, hfp ▸ hyS⟩ = 1 := by
    simpa only [hfp] using hoF hyS
  have hf'e : ∀ᶠ q in 𝓝 p, f' q ∈ e.source :=
    f'.continuous.continuousAt.eventually_mem (hfy ▸ e.open_source.mem_nhds hye)
  have hg'e : ∀ᶠ q in 𝓝 p, g' q ∈ e.source :=
    g'.continuous.continuousAt.eventually_mem (hgy ▸ e.open_source.mem_nhds hye)
  have hδ : ∀ᶠ q in 𝓝 p, Lc ((f' - g') q) = φ (f q) - φ (g q) := by
    filter_upwards [hf, hg, hf'e, hg'e] with q h₁ h₂ h₃ h₄
    simp [h₁, h₂, φ, Lc, hτe, e.left_inv h₃, e.left_inv h₄]
  have h₀ : (f' - g') p = 0 := by simp [hfy, hgy]
  have hδ' : ∀ᶠ q : (⊤ : Opens P) in 𝓝 ⟨p, mem_univ p⟩,
      Lc ((f' - g') q) = φ (f q) - φ (g q) :=
    (continuous_subtypeVal.tendsto (⟨p, mem_univ p⟩ : (⊤ : Opens P))).eventually hδ
  rw [o.intersectionIndex_eq_localIndex_sub oX f g hX oF hSφ (fun _ ↦ rfl) (hfp ▸ hyS) hφp
    (hfp.trans hgp.symm) (W := ⊤) (mem_univ p)
    (δ := (Lc.comp (f' - g')).comp ⟨Subtype.val, continuous_subtypeVal⟩) hδ']
  have h := o.localIndex_comap oF hX (⊤ : Opens P).isOpenEmbedding' .id
    (f := (Lc.comp (f' - g')).comp ⟨Subtype.val, continuous_subtypeVal⟩) (g := Lc.comp (f' - g'))
    (x := ⟨p, mem_univ _⟩) (.of_forall fun _ ↦ rfl)
  rw [comap_id] at h
  rw [h, localIndex_comp _ oG oF hX (eventually_nhdsWithin_of_forall
    fun z hz h ↦ hz (L.injective h)), h₀, hL₀, one_mul]

end HomologicalOrientation

end TauCeti
