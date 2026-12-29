/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Degree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Topology.ContinuousOn.PuncturedNhds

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

In a parametrization of the form `E × F → X` in which `f` is the inclusion of `E × {0}` and `g` is a
graph `w ↦ (a w, c w)`, the difference is `(z, w) ↦ (z - a w, -c w)`. Its local index at
`(a w₀, w₀)` is that of `-c` at `w₀` (`TauCeti.HomologicalOrientation.localIndex_sub_prodMk`): the
shear by `a` is removed by a homotopy. Negation multiplies the local index of a map to an
`n`-dimensional space by `(-1)ⁿ` (`TauCeti.HomologicalOrientation.localIndex_neg_map`).

## Main results

* `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub_of_apply_eq`: the
  intersection index of two maps to a normed space is the local index of their difference.
* `TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub_of_parametrization`: the
  intersection index in a local parametrization of the target.
* `TauCeti.HomologicalOrientation.localIndex_sub_prodMk`: the local index of a sheared product.
* `TauCeti.HomologicalOrientation.localIndex_neg_map`: the local index of a negated map.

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

/-- **The intersection index of two maps into a normed space** at a coincidence is the local index
of their difference. -/
theorem intersectionIndex_eq_localIndex_sub_of_apply_eq (hG : finrank ℝ G = n) {f g : C(P, G)}
    {p : P} (h : f p = g p) : o.intersectionIndex oG f g p = o.localIndex oG (f - g) p := by
  have h₁ := oG.localIndex_comap oG hG (⊤ : Opens G).isOpenEmbedding' .id
    (f := ⟨Subtype.val, continuous_subtypeVal⟩) (g := .id G) (x := ⟨f p, mem_univ _⟩)
    (.of_forall fun _ ↦ rfl)
  rw [comap_id, localIndex_id _ hG] at h₁
  rw [o.intersectionIndex_eq_localIndex_sub oG f g hG oG (φ := .refl G) (S := ⊤) (subset_univ _)
    (fun _ ↦ rfl) (mem_univ _) h₁ h (W := ⊤) (mem_univ p)
    (δ := (f - g).comp ⟨Subtype.val, continuous_subtypeVal⟩) (.of_forall fun _ ↦ rfl)]
  have h₂ := o.localIndex_comap oG hG (⊤ : Opens P).isOpenEmbedding' .id
    (f := (f - g).comp ⟨Subtype.val, continuous_subtypeVal⟩) (g := f - g) (x := ⟨p, mem_univ _⟩)
    (.of_forall fun _ ↦ rfl)
  rwa [comap_id] at h₂

variable {X EX : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [FiniteDimensional ℝ EX] [ChartedSpace EX X] (oX : HomologicalOrientation X EX n)

/-- A linear equivalence between oriented normed spaces has the same local index everywhere. -/
private theorem localIndex_continuousLinearEquiv_zero (hG : finrank ℝ G = n)
    (hX : finrank ℝ EX = n) (oF : HomologicalOrientation EX EX n)
    (L : G ≃L[ℝ] EX) (y : G) :
    oG.localIndex oF ⟨L, L.continuous⟩ 0 = oG.localIndex oF ⟨L, L.continuous⟩ y := by
  let Lc : C(G, EX) := ⟨L, L.continuous⟩
  -- `L` commutes with translations, which have local index `1`.
  have h := congrArg (oG.localIndex oF · 0) (show Lc.comp (.addRight y) =
    (ContinuousMap.addRight (L y)).comp Lc from ContinuousMap.ext fun z ↦ map_add L z y)
  rw [localIndex_comp _ oG oF hX (eventually_nhdsWithin_of_forall
      fun z hz h ↦ hz (L.injective h)), localIndex_comp _ oF oF hX
      (eventually_nhdsWithin_of_forall fun z hz h ↦ hz (add_right_cancel h)),
    localIndex_addRight oG hG, localIndex_addRight oF hX, mul_one, one_mul] at h
  simpa using h.symm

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
  refine ⟨oF, (localIndex_continuousLinearEquiv_zero oG hG hX oF L y).trans hoF, fun _ ↦ ?_⟩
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

/-- **The local index of a sheared product.** For maps `a : N → E` and `c : N → F` from an oriented
manifold `N`, the map `(z, w) ↦ (z - a w, c w)` has at `(a w₀, w₀)` the local index of `c` at
`w₀`. -/
theorem localIndex_sub_prodMk {N EN F : Type} [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [ChartedSpace EN N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m n : ℕ}
    [ChartedSpace (E × EN) (E × N)]
    (oE : HomologicalOrientation E E m) (oN : HomologicalOrientation N EN n)
    (oF : HomologicalOrientation F F n) (hE : finrank ℝ E = m) (hN : finrank ℝ EN = n)
    (hF : finrank ℝ F = n) (a : C(N, E)) (c : C(N, F)) (w₀ : N) {δ : C(E × N, E × F)}
    (hδ : ∀ q, δ q = (q.1 - a q.2, c q.2)) :
    (oE.prod hE oN).localIndex (oE.prod hE oF) δ (a w₀, w₀) = oN.localIndex oF c w₀ := by
  have hEF : finrank ℝ (E × F) = m + n := by rw [finrank_prod, hE, hF]
  -- The translate of the first factor by `-a w₀`, times `c`.
  let δ₀ : C(E × N, E × F) := (ContinuousMap.addRight (-a w₀)).prodMap c
  have h₀ : (oE.prod hE oN).localIndex (oE.prod hE oF) δ₀ (a w₀, w₀) = oN.localIndex oF c w₀ := by
    rw [localIndex_prodMap oE oE oN oF hE hN hE hF, localIndex_addRight oE hE, one_mul]
  rw [← h₀]
  by_cases hc : ∀ᶠ w in 𝓝[≠] w₀, c w ≠ c w₀
  swap
  · have hc' : ∃ᶠ w in 𝓝[≠] w₀, c w = c w₀ := by simpa using not_eventually.1 hc
    rw [h₀, localIndex_of_frequently_eq _ _ c hc']
    refine localIndex_of_frequently_eq _ _ _ ?_
    have ht : Tendsto (fun w ↦ (a w, w)) (𝓝[≠] w₀) (𝓝[≠] (a w₀, w₀)) :=
      (a.continuous.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
        fun w hw h ↦ hw (congrArg Prod.snd h)
    exact ht.frequently (hc'.mono fun w hw ↦ by simp [hδ, hw])
  -- Restrict to a neighbourhood of `w₀` on which `c` takes the value `c w₀` only at `w₀`, and
  -- scale the shear to zero.
  obtain ⟨U, hUo, hwU, hU⟩ := eventually_nhdsNE_ne_iff_exists_isOpen.1 hc
  let W : Opens (E × N) := ⟨Prod.snd ⁻¹' U, hUo.preimage continuous_snd⟩
  let i : C(W, E × N) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hW (d : C(E × N, E × F)) := (oE.prod hE oN).localIndex_comap (oE.prod hE oF) hEF
    W.isOpenEmbedding' .id (f := d.comp i) (g := d) (x := ⟨(a w₀, w₀), hwU⟩)
    (.of_forall fun _ ↦ rfl)
  simp only [comap_id] at hW
  rw [← hW, ← hW]
  let H : (δ.comp i).Homotopy (δ₀.comp i) :=
    { toFun z := (z.2.val.1 - ((1 - (z.1 : ℝ)) • a z.2.val.2 + (z.1 : ℝ) • a w₀), c z.2.val.2)
      continuous_toFun := by fun_prop
      map_zero_left q := by simp [i, hδ]
      map_one_left q := by simp [i, δ₀, sub_eq_add_neg, Prod.map] }
  refine localIndex_eq_of_homotopy _ _ hEF H (y := (0, c w₀)) (by simp [i, hδ]) (by simp [i, δ₀])
    fun t q hq h ↦ hq ?_
  have h₂ : q.val.2 = w₀ := hU _ q.property (congrArg Prod.snd h)
  have h₁ : q.val.1 - ((1 - (t : ℝ)) • a q.val.2 + (t : ℝ) • a w₀) = 0 := congrArg Prod.fst h
  rw [h₂, ← add_smul, sub_add_cancel, one_smul, sub_eq_zero] at h₁
  exact Subtype.ext (Prod.ext h₁ h₂)

/-- **The local index of a negated map**: negation multiplies the local index of a map into an
`n`-dimensional normed space by `(-1) ^ n`. -/
theorem localIndex_neg_map (hG : finrank ℝ G = n) (f : C(P, G)) (p : P) :
    o.localIndex oG (-f) p = (-1) ^ n * o.localIndex oG f p := by
  let ν : C(G, G) := ⟨Neg.neg, continuous_neg⟩
  have hν : oG.localIndex oG ν (f p) = (-1) ^ n := by
    have hdet : (-ContinuousLinearMap.id ℝ G).det = (-1) ^ n := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg, ← neg_one_smul ℝ,
        LinearMap.det_smul, hG]
      simp
    rw [oG.localIndex_eq_sign_det hG (f := ν) (hasFDerivAt_id (f p)).neg (by simp [hdet]), hdet]
    rcases n.even_or_odd with h | h <;> simp [h.neg_one_pow]
  exact (o.localIndex_comp oG oG hG (f := f) (g := ν) (eventually_nhdsWithin_of_forall
    fun z hz h ↦ hz (neg_injective h))).trans (by rw [hν])

end HomologicalOrientation

end TauCeti
