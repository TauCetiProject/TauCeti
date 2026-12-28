/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Naturality of the local evaluation, and classes of the diagonal

Let `N` be a manifold of dimension `n` with an orientation `o`, let `c ∈ Hⁿ(X, A; V)` be a relative
class and `g : N → X` a map. The local evaluation `o.localEval V c g z`
(`TauCeti.HomologicalOrientation.localEval`) of `c` along `g` at `z` is defined when `g` sends a
punctured neighbourhood of `z` into `A`. This file proves its three basic functorial properties: it
can be computed after restriction along an open embedding, it is unchanged by a homotopy keeping the
points other than `z` in `A`, and precomposition with a map of oriented manifolds multiplies it by
the local index (`TauCeti.HomologicalOrientation.localIndex`).

They give the local evaluations of a class `c ∈ Hⁿ(X × X, X × X ∖ Δ; V)` supported on the diagonal
of an oriented `n`-manifold `X`, such as the Thom class of a tube around the diagonal. Along a pair
of maps `(f, g) : P → X × X`, the local evaluation of `c` at `p` is

`o.intersectionIndex oX f g p • oX.localEval V c (x ↦ (x, f p)) (f p)`

(`TauCeti.HomologicalOrientation.localEval_prodMk`). Indeed, near a coincidence `p` of `f` and `g`
with value `x₀`, the pair `(f, g)` is homotopic to `(d, x₀)` for `d` the difference of `f` and `g`
in a chart (`TauCeti.exists_homotopy_chartDifference`), and the intersection index is by definition
the local index of `d` (`TauCeti.HomologicalOrientation.intersectionIndex`).

## Main results

* `TauCeti.HomologicalOrientation.localEval_eq_of_isOpenEmbedding`: the local evaluation computed
  along an open embedding.
* `TauCeti.HomologicalOrientation.localEval_comap`: the local evaluation is natural under open
  embeddings.
* `TauCeti.HomologicalOrientation.localEval_eq_of_homotopy`: homotopy invariance.
* `TauCeti.HomologicalOrientation.localEval_comp`: the local evaluation along a composite.
* `TauCeti.HomologicalOrientation.localEval_prodMk`: the local evaluations of a class of the
  diagonal are the intersection indices, up to a factor which does not depend on the two maps.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VIII, §4.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11.
-/

public section

noncomputable section

open CategoryTheory Filter Module Set Topology TopologicalSpace

namespace TauCeti

/-- A map `g` sending every point other than `z` into `A` is a map of pairs
`(N, N ∖ {z}) ⟶ (X, A)`. -/
theorem _root_.ContinuousMap.mapsTo_compl_singleton {N X : Type} [TopologicalSpace N]
    [TopologicalSpace X] {g : C(N, X)} {A : Set X} {z : N}
    (hz : ∀ x, g x ∉ A → x = z) :
    MapsTo (TopCat.ofHom g) ({z}ᶜ : Set (TopCat.of N)) (A : Set (TopCat.of X)) :=
  fun x hx ↦ by_contra fun h ↦ hx (hz x h)

namespace HomologicalOrientation

section Naturality

variable {N E : Type} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E N] {n : ℕ} (o : HomologicalOrientation N E n)
  {X : Type} [TopologicalSpace X] {A : Set X} (V : ModuleCat.{0} ℤ)
  (c : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) (g : C(N, X))

/-- **The local evaluation along an open embedding.** Let `j : W → N` be an open embedding, let `f`
be the composite `g ∘ j`, and suppose that `f` maps `W` into `A` except at `w`. The local evaluation
of `c` along `g` at `j w` is the Kronecker pairing of the pull-back of `c` along `f : (W, W ∖ {w}) ⟶
(X, A)` with the local orientation `o (j w)`, read in `Hₙ(W, W ∖ {w}; ℤ)` through excision. -/
theorem localEval_eq_of_isOpenEmbedding {W : Type} [TopologicalSpace W] {j : W → N}
    (hj : IsOpenEmbedding j) {f : C(W, X)} (hf : ∀ x, g (j x) = f x) {w : W}
    (hw : ∀ x, f x ∉ A → x = w) :
    o.localEval V c g (j w) =
      ((TopPair.ofSubset ({w}ᶜ : Set (TopCat.of W))).singularKronecker ℤ n
        (TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap _ (ContinuousMap.mapsTo_compl_singleton hw)) n c)).hom
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hj w n).inv
          (o (j w)).val) := by
  have hU : IsOpen (range j) := hj.isOpen_range
  have hUz : ∀ x ∈ range j, g x ∉ A → x = j w := by
    rintro _ ⟨x, rfl⟩ hx
    rw [hw x (hf x ▸ hx)]
  let e : C(W, range j) := ⟨rangeFactorization j, hj.continuous.subtype_mk _⟩
  have he : e ⁻¹' {⟨j w, mem_range_self w⟩} ⊆ {w} := fun x hx ↦
    hj.injective (congrArg Subtype.val hx)
  have hexc : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
      hU.isOpenEmbedding_subtypeVal ⟨j w, mem_range_self w⟩ n).inv (o (j w)).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) e he n
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hj w n).inv
          (o (j w)).val) := by
    refine (ConcreteCategory.bijective_of_isIso (localHomologyIsoOfIsOpenEmbedding
      (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) hU.isOpenEmbedding_subtypeVal
      ⟨j w, mem_range_self w⟩ n).hom).1 ?_
    rw [Iso.inv_hom_id_apply, localHomologyIsoOfIsOpenEmbedding_hom,
      ← ConcreteCategory.comp_apply, localHomologyMap_comp]
    have := hj.localHomologyMap_localOrientationEquiv_symm w (o (j w))
      fun x hx ↦ hj.injective hx
    rw [IsOpenEmbedding.coe_localOrientationEquiv_symm] at this
    exact this.symm
  rw [localEval_eq o V c g hU (mem_range_self w) hUz, hexc, localHomologyMap_def,
    ← ModuleCat.comp_apply, ← TopPair.singularKronecker_naturality,
    ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
      (ContinuousMap.mapsTo_compl_singleton hw) (TopCat.ext hf)]

/-- **The local evaluation is natural under open embeddings.** For an open embedding `j : W → N`,
the local evaluation along `f = g ∘ j` at `w`, for the orientation pulled back from `N`, is the
local evaluation along `g` at `j w`. -/
theorem localEval_comap {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace E W]
    {j : W → N} (hj : IsOpenEmbedding j) {f : C(W, X)} (hf : ∀ x, g (j x) = f x) (w : W) :
    (o.comap hj).localEval V c f w = o.localEval V c g (j w) := by
  by_cases h : ∃ U, IsOpen U ∧ w ∈ U ∧ ∀ x ∈ U, f x ∉ A → x = w
  · obtain ⟨U, hU, hw, hUw⟩ := h
    have hU' := hU.isOpenEmbedding_subtypeVal
    rw [(o.comap hj).localEval_eq_of_isOpenEmbedding V c f hU' (f := f.restrict U) (fun _ ↦ rfl)
      (w := ⟨w, hw⟩) fun x hx ↦ Subtype.ext (hUw x x.property hx)]
    have := o.localEval_eq_of_isOpenEmbedding V c g (hj.comp hU') (f := f.restrict U)
      (fun x ↦ hf x) (w := ⟨w, hw⟩) fun x hx ↦ Subtype.ext (hUw x x.property hx)
    refine Eq.trans ?_ this.symm
    congr 1
    have := IsOpenEmbedding.localOrientationEquiv_trans hU' hj ⟨w, hw⟩ n
    have := congrArg (fun e ↦ (e.symm (o (j w))).val) this
    simp only [Equiv.symm_trans_apply, IsOpenEmbedding.coe_localOrientationEquiv_symm] at this
    rw [comap_apply, IsOpenEmbedding.coe_localOrientationEquiv_symm]
    exact this
  · rw [localEval_of_not_isolated _ _ _ _ h, localEval_of_not_isolated]
    rintro ⟨U, hU, hw, hUw⟩
    exact h ⟨j ⁻¹' U, hU.preimage hj.continuous, hw, fun x hx hfx ↦
      hj.injective (hUw _ hx (by rwa [hf]))⟩

/-- **Homotopy invariance of the local evaluation.** Maps joined by a homotopy which sends every
point other than `z` into `A` at all times have the same local evaluation at `z`. -/
theorem localEval_eq_of_homotopy {g₀ g₁ : C(N, X)} (F : g₀.Homotopy g₁) {z : N}
    (hF : ∀ t x, x ≠ z → F (t, x) ∈ A) : o.localEval V c g₀ z = o.localEval V c g₁ z := by
  have h₀ : ∀ x, g₀ x ∉ A → x = z := fun x hx ↦
    by_contra fun h ↦ hx (F.apply_zero x ▸ hF 0 x h)
  have h₁ : ∀ x, g₁ x ∉ A → x = z := fun x hx ↦
    by_contra fun h ↦ hx (F.apply_one x ▸ hF 1 x h)
  have e₀ := o.localEval_eq_of_isOpenEmbedding V c g₀ IsOpenEmbedding.id (fun _ ↦ rfl) h₀
  have e₁ := o.localEval_eq_of_isOpenEmbedding V c g₁ IsOpenEmbedding.id (fun _ ↦ rfl) h₁
  refine e₀.trans (Eq.trans ?_ e₁.symm)
  rw [(TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom g₀) (g₁ := TopCat.ofHom g₁) F
    fun t x hx ↦ hF t x hx).congr_singularCohomologyMap]

variable {M F : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F M] (o' : HomologicalOrientation M F n)

/-- **The local evaluation along a composite.** If `s` maps a punctured neighbourhood of `f z` into
`A`, the local evaluation of `c` along `s ∘ f` at `z` is the local index of `f` at `z` times the
local evaluation of `c` along `s` at `f z`. The point `z` need not be isolated in its fibre under
`f`; if it is not, both sides vanish. -/
theorem localEval_comp (f : C(N, M)) (s : C(M, X)) {z : N}
    (hs : ∀ᶠ x in 𝓝[≠] f z, s x ∈ A) :
    o.localEval V c (s.comp f) z = o.localIndex o' f z • o'.localEval V c s (f z) := by
  by_cases hsz : s (f z) ∈ A
  · rw [o.localEval_of_mem V c _ (by exact hsz), o'.localEval_of_mem V c _ hsz]
    exact (zsmul_zero _).symm
  by_cases hf : ∀ᶠ x in 𝓝[≠] z, f x ≠ f z
  swap
  · have hf' : ∃ᶠ x in 𝓝[≠] z, f x = f z := by simpa using not_eventually.1 hf
    rw [o.localIndex_of_frequently_eq o' f hf', zero_smul, localEval_of_not_isolated]
    rintro ⟨U, hU, hz, hUz⟩
    refine hf' (eventually_nhdsWithin_iff.2 ?_)
    filter_upwards [hU.mem_nhds hz] with x hx hxz hfx
    exact hxz (hUz x hx (by simpa [hfx] using hsz))
  obtain ⟨V₀, hV₀, hVo, hzV⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hs)
  obtain ⟨U₀, hU₀o, hzU₀, hU₀⟩ := eventually_nhdsNE_ne_iff_exists_isOpen.1 hf
  have hUo : IsOpen (U₀ ∩ f ⁻¹' V₀) := hU₀o.inter (hVo.preimage f.continuous)
  have hU₁ : ∀ x : ↥(U₀ ∩ f ⁻¹' V₀), f x = f z → x = ⟨z, hzU₀, hzV⟩ := fun x hx ↦
    Subtype.ext (hU₀ x x.property.1 hx)
  have hV₁ : ∀ x : V₀, s x ∉ A → x = ⟨f z, hzV⟩ := fun x hx ↦
    by_contra fun h ↦ hx (hV₀ x x.property fun h' ↦ h (Subtype.ext h'))
  let φ : C(↥(U₀ ∩ f ⁻¹' V₀), V₀) :=
    ⟨fun x ↦ ⟨f x, x.property.2⟩, (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hφ : φ ⁻¹' {⟨f z, hzV⟩} ⊆ {⟨z, hzU₀, hzV⟩} := fun x hx ↦
    hU₁ x (congrArg Subtype.val hx)
  have hexc : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hφ n
      ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
        hUo.isOpenEmbedding_subtypeVal ⟨z, hzU₀, hzV⟩ n).inv (o z).val) =
      o.localIndex o' f z • (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
        hVo.isOpenEmbedding_subtypeVal ⟨f z, hzV⟩ n).inv (o' (f z)).val := by
    refine (ConcreteCategory.bijective_of_isIso (localHomologyIsoOfIsOpenEmbedding
      (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) hVo.isOpenEmbedding_subtypeVal
      ⟨f z, hzV⟩ n).hom).1 ?_
    rw [map_zsmul, Iso.inv_hom_id_apply, localHomologyIsoOfIsOpenEmbedding_hom,
      ← ConcreteCategory.comp_apply, localHomologyMap_comp]
    have := o.localHomologyMap_restrict_localOrientationEquiv_symm o' f rfl hUo ⟨hzU₀, hzV⟩
      fun x hx ↦ hU₀ x hx.1
    rwa [IsOpenEmbedding.coe_localOrientationEquiv_symm] at this
  rw [o.localEval_eq V c (s.comp f) hUo ⟨hzU₀, hzV⟩ fun x hx hsx ↦
      congrArg Subtype.val (hU₁ ⟨x, hx⟩ (congrArg Subtype.val (hV₁ ⟨f x, hx.2⟩ hsx))),
    o'.localEval_eq V c s hVo hzV fun x hx hsx ↦ congrArg Subtype.val (hV₁ ⟨x, hx⟩ hsx),
    ← map_zsmul, ← hexc, localHomologyMap_def]
  symm
  rw [← ModuleCat.comp_apply,
    ← TopPair.singularKronecker_naturality, ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl]
  rfl

end Naturality

section Diagonal

variable {P E : Type} [TopologicalSpace P] [T2Space P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E P] {n : ℕ} (o : HomologicalOrientation P E n)
  {X F : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F X] (oX : HomologicalOrientation X F n) (f g : C(P, X))

/-- **The local evaluation of a class of the diagonal.** For `c ∈ Hⁿ(X × X, X × X ∖ Δ; V)` and
`f, g : P → X`, the local evaluation of `c` along `(f, g)` at `p` is the intersection index of `f`
and `g` at `p` times the local evaluation of `c` along the slice `x ↦ (x, f p)` at `f p`. -/
theorem localEval_prodMk (hF : finrank ℝ F = n) (V : ModuleCat.{0} ℤ)
    (c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) (p : P) :
    o.localEval V c (f.prodMk g) p = o.intersectionIndex oX f g p •
      oX.localEval V c ((ContinuousMap.id X).prodMk (.const X (f p))) (f p) := by
  by_cases h : f p = g p
  swap
  · rw [o.localEval_of_mem V c _ (by exact h), o.intersectionIndex_of_ne oX f g h, zero_smul]
  by_cases hfg : ∀ᶠ q in 𝓝[≠] p, f q ≠ g q
  swap
  · have hfg' : ∃ᶠ q in 𝓝[≠] p, f q = g q := by simpa using not_eventually.1 hfg
    rw [o.intersectionIndex_of_frequently_eq oX f g hfg', zero_smul, localEval_of_not_isolated]
    rintro ⟨U, hU, hz, hUz⟩
    refine hfg' (eventually_nhdsWithin_iff.2 ?_)
    filter_upwards [hU.mem_nhds hz] with q hq hqp hfq
    exact hqp (hUz q hq (by simpa using hfq))
  obtain ⟨V₀, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfg)
  have hφ := mem_chart_source F (f p)
  obtain ⟨W, hW, H, hpW, hH0, hH1, hHeq, _⟩ :=
    exists_homotopy_chartDifference (φ := chartAt F (f p)) (f := f) (g := g) (p := p) rfl h.symm hφ
  let W' : Opens W := ⟨Subtype.val ⁻¹' V₀, hVo.preimage continuous_subtypeVal⟩
  have hj := W.isOpenEmbedding'.comp W'.isOpenEmbedding'
  let i : C(W', chartDifferenceDomain (chartAt F (f p)) f g (f p)) :=
    ⟨fun q ↦ ⟨q, hW q.val.property⟩, by fun_prop⟩
  let κ := (chartDifference (chartAt F (f p)) f g (f p)).comp i
  let s : C(X, X × X) := (ContinuousMap.id X).prodMk (.const X (f p))
  let p' : W' := ⟨⟨p, hpW⟩, hpV⟩
  have hκ : κ p' = f p := (chartDifference_eq_iff hφ _).2 h
  let G : ((f.prodMk g).comp ⟨_, hj.continuous⟩).Homotopy (s.comp κ) :=
    { toFun z := H (z.1, z.2)
      continuous_toFun := by fun_prop
      map_zero_left q := hH0 q
      map_one_left q := hH1 q }
  have h₁ := (o.comap hj).localEval_eq_of_homotopy V c G (z := p') fun t q hq hG ↦
    hV q q.property (fun h ↦ hq (Subtype.ext (Subtype.ext h))) ((hHeq t q).1 hG)
  have h₂ := (o.comap hj).localEval_comp V c oX κ s (z := p') (by
    rw [hκ]
    exact eventually_nhdsWithin_of_forall fun x hx ↦ hx)
  rw [hκ, o.localIndex_comap_opens oX hF hj (i := i) (fun _ ↦ rfl)
    (f := chartDifference (chartAt F (f p)) f g (f p)) (f' := κ) fun _ ↦ rfl] at h₂
  rw [o.localEval_comap V c (f.prodMk g) hj (fun _ ↦ rfl) p'] at h₁
  exact h₁.trans (h₂.trans (congrArg (· • _)
    (o.intersectionIndex_eq_localIndex_chartDifference oX f g hF hφ h).symm))

end Diagonal

end HomologicalOrientation

end TauCeti
