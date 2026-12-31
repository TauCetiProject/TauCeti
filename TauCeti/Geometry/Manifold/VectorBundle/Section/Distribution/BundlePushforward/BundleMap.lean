/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Fiberwise
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.Contraction

/-!
# Pushforward of distribution densities through a bundle morphism

Let `f : X → Y` be a smooth map of manifolds, `B₁ → X` and `B₂ → Y` smooth real vector bundles and
`A : B₁ → f*B₂` a smooth bundle morphism, a smooth family of linear maps `A x : B₁ x → B₂ (f x)`.
A distribution density `T` on `X` with values in `B₁` is pushed forward to a distribution density on
`Y` with values in `B₂`, when `f` is proper on the support of `T`: first apply `A`, which gives a
distribution density with values in `f*B₂`, then push forward along `f`
(`TauCeti.BundleTest.Pullback.pushforward`). When `B₁` is not of the form `f*B₂`, a morphism `A` is
needed for the pushforward to make sense: the fibres `B₁ x` over the different points `x` of a fibre
`f⁻¹(y)` are otherwise unrelated to `B₂ y`.

Distribution densities with values in `B` are the functionals on the tests of the dual `B*`, so
this file works on the test side. There a morphism `A` is a family of linear maps from
`(f*B₂*)_x = (B₂ (f x))*` to `(B₁ x)*`, the transposes `τ ↦ τ ∘ A x`
(`Bundle.Pullback.precompAlong`), and the pushforward is

`(f_*^ϕ T) s = T (χ ϕ(f^*s))`, `ϕ(f^*s) x = ϕ x (s (f x))`,

with `χ` a cutoff equal to one near `supp T ∩ f⁻¹(supp s)`. The construction
`TauCeti.BundleTest.Pullback.mapPushforward` takes any smooth family of linear maps
`ϕ x : V (f x) → U x`, for bundles `V` over `Y` and `U` over `X` which need not be dual bundles. For
`ϕ = id` it is the pushforward of functionals on the tests of `f*V`.

The pushforward does not depend on the cutoff, is linear in `T`, is supported in `f (supp T)`, and
commutes with contraction by smooth sections: `⟨f_*^ϕ T, s⟩ = f_* ⟨T, ϕ(f^*s)⟩`. It is functorial:
pushing forward through `ϕ` along `f` and then through `ψ` along `g` is pushing forward along
`g ∘ f` through `x ↦ ϕ x ∘ ψ (f x)`. For a morphism `A` as above and a vector `e ∈ B₁ x`, the point
mass `δ_x e` with values in `B₁` is sent to the point mass `δ_(f x) (A x e)` with values in `B₂`.
The compatibility with external tensor products,
`TauCeti.BundleTest.Pullback.mapPushforward_externalTensorProduct`, is in
`TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.ExternalTensor`.

## Main declarations

* `TauCeti.BundleTest.Pullback.mapPushforward`: the pushforward `f_*^ϕ T`, with
  `TauCeti.BundleTest.Pullback.mapPushforward_apply_eq_cutoffCompCLM` and
  `TauCeti.BundleTest.Pullback.mapPushforward_apply_of_eventuallyEq`.
* `TauCeti.BundleTest.Pullback.dsupport_mapPushforward_subset`: `supp (f_*^ϕ T) ⊆ f (supp T)`.
* `TauCeti.BundleTest.Pullback.smulSectionDualCLM_mapPushforward`: contraction with a section.
* `TauCeti.BundleTest.Pullback.precompCompactConvergenceCLM_mapCLM_mapPushforward`,
  `TauCeti.BundleTest.Pullback.mapPushforward_precompCompactConvergenceCLM_mapCLM`: compatibility
  with bundle maps over `Y` and over `X`.
* `TauCeti.BundleTest.Pullback.mapPushforward_mapPushforward`,
  `TauCeti.BundleTest.Pullback.mapPushforward_id`: functoriality.
* `TauCeti.BundleTest.Pullback.mapPushforward_delta`,
  `TauCeti.BundleTest.Pullback.mapPushforward_precompAlong_delta`: point masses,
  `δ_x ℓ ↦ δ_(f x) (ℓ ∘ ϕ x)` and `δ_x e ↦ δ_(f x) (A x e)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds, with values in vector bundles)
  and §8.2 (the pushforward of a distribution along a map proper on its support).
-/

public section

noncomputable section

open Bundle Set Filter ContMDiffSection
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti.BundleTest.Pullback

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [LocallyCompactSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold J ∞ Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : X → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U I]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]

/-! ### The pushforward through a family of fibre maps -/

section MapPushforward

variable {f : C^∞⟮I, X; J, Y⟯} (ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →ₗ[ℝ] U x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F ((ContinuousMap.ofClass f) *ᵖ V) ↦
      (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
  {T : BundleTest I G U →L_c[ℝ] W}

variable (T) in
/-- The **pushforward through a bundle morphism** `f_*^ϕ T` of a functional `T` on the tests of a
bundle `U` over `X`, along a smooth map `f : X → Y` proper on the support of `T` and through a
smooth family of linear maps `ϕ x : V (f x) → U x`, for a bundle `V` over `Y`: the functional
`s ↦ T (χ ϕ(f^*s))` on the tests of `V`, where `χ` is a cutoff equal to one near
`supp T ∩ f⁻¹(supp s)` (`TauCeti.BundleTest.Pullback.mapPushforward_apply_eq_cutoffCompCLM`). It is
the pushforward along `f` of the transpose `T ∘ ϕ`, a functional on the tests of `f*V`.

For `U = B₁*` and `V = B₂*` the duals of vector bundles over `X` and `Y`, `T` is a distribution
density with values in `B₁` and `f_*^ϕ T` is one with values in `B₂`. A bundle morphism
`A : B₁ → f*B₂` gives such a family, its fibrewise transposes `τ ↦ τ ∘ A x`
(`Bundle.Pullback.precompAlong f A`), and then `A` is applied to `T` before pushing forward. -/
def mapPushforward (hT : IsProperOnSupport ⇑T f) : BundleTest J F V →L_c[ℝ] W :=
  pushforward ((mapCLM ϕ hϕ).precompCompactConvergenceCLM W T)
    (hT.mono (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ T))

/-- The pushforward through `ϕ` is the pushforward along `f` of the transpose `T ∘ ϕ`. -/
theorem mapPushforward_eq_pushforward (hT : IsProperOnSupport ⇑T f) :
    mapPushforward ϕ hϕ T hT =
      pushforward ((mapCLM ϕ hϕ).precompCompactConvergenceCLM W T)
        (hT.mono (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ T)) :=
  (rfl)

/-- **Values of the pushforward with a cutoff.** `(f_*^ϕ T) s = T (ϕ (χ f^*s))` for every smooth
compactly supported `χ` equal to one near `supp T ∩ f⁻¹(supp s)`. -/
theorem mapPushforward_apply_eq_cutoffCompCLM (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑T ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) :
    mapPushforward ϕ hϕ T hT s = T (mapCLM ϕ hϕ (cutoffCompCLM χ hχc f s)) := by
  rw [mapPushforward_eq_pushforward, pushforward_apply_eq_cutoffCompCLM _ s hχc
    (hχ.filter_mono (nhdsSet_mono (inter_subset_inter_left _
      (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ T))))]
  exact ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ T _

/-- **Values of the pushforward.** `(f_*^ϕ T) s = T t` for every test `t` of `U` which agrees with
`x ↦ ϕ x (s (f x))` near each point of the support of `T`. -/
theorem mapPushforward_apply_of_eventuallyEq (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {t : BundleTest I G U} (ht : ∀ x ∈ dsupport ⇑T, ∀ᶠ z in 𝓝 x, t z = ϕ z (s (f z))) :
    mapPushforward ϕ hϕ T hT s = T t := by
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [mapPushforward_apply_eq_cutoffCompCLM ϕ hϕ hT s hχc hχ]
  refine map_eq_map_of_eventuallyEq T (eventually_nhdsSet_iff_forall.2 fun x hx ↦ ?_)
  filter_upwards [cutoffCompCLM_eventuallyEq hχc f s hχ hx, ht x hx] with z hz hz'
  -- The fibre of `f*V` at `z` is `V (f z)` by definition, so `rw` does not apply to `hz` and the
  -- equations are composed as terms.
  exact (mapCLM_apply ϕ hϕ _ z).trans ((congrArg (ϕ z) hz).trans hz'.symm)

/-- **The support of the pushforward** lies in the image of the support:
`supp (f_*^ϕ T) ⊆ f (supp T)`. -/
theorem dsupport_mapPushforward_subset [T2Space Y] (hT : IsProperOnSupport ⇑T f) :
    dsupport ⇑(mapPushforward ϕ hϕ T hT) ⊆ f '' dsupport ⇑T :=
  (dsupport_pushforward_subset _).trans
    (image_mono (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ T))

/-- If `f` is proper on the support of `T` and `g ∘ f` is too, then `g` is proper on the support of
the pushforward `f_*^ϕ T`. -/
theorem isProperOnSupport_mapPushforward [T2Space Y] {Z : Type*} [TopologicalSpace Z] {g : Y → Z}
    (hT : IsProperOnSupport ⇑T f) (hgfT : IsProperOnSupport ⇑T (g ∘ f)) :
    IsProperOnSupport ⇑(mapPushforward ϕ hϕ T hT) g :=
  isProperOnSupport_pushforward _
    (hgfT.mono (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ T))

/-- The pushforward of the zero functional is zero. -/
@[simp]
theorem mapPushforward_zero (h0 : IsProperOnSupport ⇑(0 : BundleTest I G U →L_c[ℝ] W) f) :
    mapPushforward ϕ hϕ 0 h0 = 0 := by
  simp only [mapPushforward_eq_pushforward, map_zero, pushforward_zero]

/-- The pushforward is additive. -/
theorem mapPushforward_add {S : BundleTest I G U →L_c[ℝ] W} (hS : IsProperOnSupport ⇑S f)
    (hT : IsProperOnSupport ⇑T f) (hST : IsProperOnSupport ⇑(S + T) f := hS.add hT) :
    mapPushforward ϕ hϕ (S + T) hST = mapPushforward ϕ hϕ S hS + mapPushforward ϕ hϕ T hT := by
  simp only [mapPushforward_eq_pushforward, map_add]
  exact pushforward_add _ _ _

/-- The pushforward commutes with every scalar multiplication on the values. -/
theorem mapPushforward_smul {R : Type*} [Monoid R] [DistribMulAction R W] [SMulCommClass ℝ R W]
    [ContinuousConstSMul R W] (hT : IsProperOnSupport ⇑T f) (c : R)
    (hcT : IsProperOnSupport ⇑(c • T) f := hT.smul c) :
    mapPushforward ϕ hϕ (c • T) hcT = c • mapPushforward ϕ hϕ T hT := by
  simp only [mapPushforward_eq_pushforward, ContinuousLinearMap.precompCompactConvergenceCLM_smul]
  exact pushforward_smul _ c _

/-- **The pushforward of a point mass** `δ_x ℓ` through `ϕ` is the point mass
`δ_(f x) (ℓ ∘ ϕ x)`. -/
@[simp]
theorem mapPushforward_delta (x : X) (ℓ : U x →L[ℝ] W)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := G) (V := U) x ℓ) f) :
    mapPushforward ϕ hϕ (delta (I := I) (F := G) (V := U) x ℓ) h =
      delta (I := J) (F := F) (V := V) (f x) (ℓ ∘L fiberCLM ϕ hϕ.continuous x) := by
  simp only [mapPushforward_eq_pushforward, precompCompactConvergenceCLM_mapCLM_delta]
  exact pushforward_delta x _ _

/-- **Values of the pushforward of a point mass** at `x`, with a continuous linear map `ℓ` on the
fibre `U x`: it is the functional `s ↦ ℓ (ϕ x (s (f x)))`. -/
theorem mapPushforward_delta_apply (x : X) (ℓ : U x →L[ℝ] W)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := G) (V := U) x ℓ) f) (s : BundleTest J F V) :
    mapPushforward ϕ hϕ (delta (I := I) (F := G) (V := U) x ℓ) h s = ℓ (ϕ x (s (f x))) := by
  rw [mapPushforward_delta, delta_apply]
  -- The fibre of `f*V` at `x` is `V (f x)` by definition, so `rw` does not apply to `fiberCLM`.
  exact congrArg ℓ (fiberCLM_apply ϕ hϕ.continuous x _)

/-- Through the identity maps of the fibres `(f*V) x = V (f x)`, the pushforward is the pushforward
`TauCeti.BundleTest.Pullback.pushforward` of functionals on the tests of `f*V`. -/
@[simp]
theorem mapPushforward_linearMapId_eq_pushforward
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T f) :
    mapPushforward (U := (ContinuousMap.ofClass f) *ᵖ V) (fun _ ↦ LinearMap.id) contMDiff_id T hT =
      pushforward T hT := by
  have h : (mapCLM (fun x ↦ (LinearMap.id : ((ContinuousMap.ofClass f) *ᵖ V) x →ₗ[ℝ] _))
      contMDiff_id).precompCompactConvergenceCLM W T = T :=
    ContinuousLinearMap.ext fun s ↦
      (ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ T s).trans
        (congrArg T (mapCLM_id s))
  simp only [mapPushforward_eq_pushforward, h]

/-- **Contracting a pushforward with a section.** The contraction of `f_*^ϕ T` with a smooth section
`s` of `V` is the scalar pushforward of the contraction of `T` with the smooth section
`x ↦ ϕ x (s (f x))` of `U`: `⟨f_*^ϕ T, s⟩ = f_* ⟨T, ϕ(f^*s)⟩`. -/
theorem smulSectionDualCLM_mapPushforward [FiniteDimensional ℝ E'] (s : Cₛ^∞⟮J; F, V⟯)
    (hT : IsProperOnSupport ⇑T f) :
    smulSectionDualCLM s (mapPushforward ϕ hϕ T hT) =
      BundleTest.pushforward (smulSectionDualCLM (mapLinearMap ϕ hϕ (s.pullback f)) T) f
        (hT.mono (dsupport_smulSectionDualCLM_subset _ T)) := by
  simp only [mapPushforward_eq_pushforward, smulSectionDualCLM_pushforward,
    smulSectionDualCLM_precompCompactConvergenceCLM_mapCLM]

/-- **Naturality of the pushforward in the bundle over `Y`.** For a smooth bundle map `α` from `V₀`
to `V` over `Y`, transposing `f_*^ϕ T` by `α` is pushing `T` forward through the family
`β x = ϕ x ∘ α (f x)`. -/
theorem precompCompactConvergenceCLM_mapCLM_mapPushforward {F₀ : Type*}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {V₀ : Y → Type*} [∀ y, AddCommGroup (V₀ y)] [∀ y, Module ℝ (V₀ y)]
    [∀ y, TopologicalSpace (V₀ y)] [TopologicalSpace (TotalSpace F₀ V₀)] [FiberBundle F₀ V₀]
    [VectorBundle ℝ F₀ V₀] [ContMDiffVectorBundle ∞ F₀ V₀ J] {α : ∀ y, V₀ y →ₗ[ℝ] V y}
    (hα : ContMDiff (J.prod 𝓘(ℝ, F₀)) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F₀ V₀ ↦ (⟨p.proj, α p.proj p.snd⟩ : TotalSpace F V)))
    {β : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V₀) x →ₗ[ℝ] U x}
    (hβϕα : ∀ x (v : V₀ (f x)), β x v = ϕ x (α (f x) v)) (hT : IsProperOnSupport ⇑T f) :
    (mapCLM α hα).precompCompactConvergenceCLM W (mapPushforward ϕ hϕ T hT) =
      mapPushforward β (Bundle.Pullback.contMDiff_fiberwise_comp (φ := fun y ↦ α y) hα
        (ContinuousMap.ofClass f) f.contMDiff hϕ hβϕα) T hT := by
  ext s
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
    mapPushforward_apply_eq_cutoffCompCLM β _ hT s hχc hχ]
  refine mapPushforward_apply_of_eventuallyEq ϕ hϕ hT _ fun x hx ↦ ?_
  filter_upwards [cutoffCompCLM_eventuallyEq hχc f s hχ hx] with z hz
  rw [mapCLM_apply, mapCLM_apply]
  -- The fibre of `f*V₀` at `z` is `V₀ (f z)` by definition, so `rw` does not apply to `hz` and the
  -- equations are composed as terms.
  exact (congrArg (β z) hz).trans (hβϕα z (s (f z)))

/-- **A bundle map over `X` applied first.** For a smooth bundle map `ψ` from `U` to `U'` over `X`,
pushing the transpose `T ∘ ψ` forward through `ϕ` is pushing `T` forward through the family
`x ↦ ψ x ∘ ϕ x`. -/
theorem mapPushforward_precompCompactConvergenceCLM_mapCLM {G' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {U' : X → Type*} [∀ x, AddCommGroup (U' x)] [∀ x, Module ℝ (U' x)]
    [∀ x, TopologicalSpace (U' x)] [TopologicalSpace (TotalSpace G' U')] [FiberBundle G' U']
    [VectorBundle ℝ G' U'] [ContMDiffVectorBundle ∞ G' U' I] (ψ : ∀ x, U x →ₗ[ℝ] U' x)
    (hψ : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G')) ∞
      (fun p : TotalSpace G U ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' U')))
    {T : BundleTest I G' U' →L_c[ℝ] W} (hT : IsProperOnSupport ⇑T f)
    (hψT : IsProperOnSupport ⇑((mapCLM ψ hψ).precompCompactConvergenceCLM W T) f :=
      hT.mono (dsupport_precompCompactConvergenceCLM_mapCLM_subset ψ hψ T)) :
    mapPushforward ϕ hϕ ((mapCLM ψ hψ).precompCompactConvergenceCLM W T) hψT =
      mapPushforward (fun x ↦ (ψ x).comp (ϕ x)) (hψ.comp hϕ) T hT := by
  have h : (mapCLM ϕ hϕ).precompCompactConvergenceCLM W
        ((mapCLM ψ hψ).precompCompactConvergenceCLM W T) =
      (mapCLM (fun x ↦ (ψ x).comp (ϕ x)) (hψ.comp hϕ)).precompCompactConvergenceCLM W T := by
    ext s
    simp only [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
    exact congrArg T (mapCLM_mapCLM ϕ hϕ ψ hψ s)
  simp only [mapPushforward_eq_pushforward, h]

end MapPushforward

/-! ### Functoriality -/

section Functoriality

variable [FiniteDimensional ℝ E'] [T2Space Y]
  {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [LocallyCompactSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' K]
  {f : C^∞⟮I, X; J, Y⟯} {ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →ₗ[ℝ] U x}
  {g : C^∞⟮J, Y; K, Z⟯} {ψ : ∀ y, ((ContinuousMap.ofClass g) *ᵖ V') y →ₗ[ℝ] V y}
  {T : BundleTest I G U →L_c[ℝ] W}

/-- **Functoriality of the pushforward through bundle morphisms.** Let `f : X → Y` and `g : Y → Z`
be smooth maps and let `ϕ x : V (f x) → U x` and `ψ y : V' (g y) → V y` be smooth families of linear
maps. If `g ∘ f` is proper on the support of `T`, then so is `f`, and pushing `T` forward through
`ϕ` along `f` and then through `ψ` along `g` is pushing it forward along `g ∘ f` through the family
`θ x = ϕ x ∘ ψ (f x)`. -/
theorem mapPushforward_mapPushforward
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F ((ContinuousMap.ofClass f) *ᵖ V) ↦
        (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
    (hψ : ContMDiff (J.prod 𝓘(ℝ, F')) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F' ((ContinuousMap.ofClass g) *ᵖ V') ↦
        (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F V)))
    {θ : ∀ x, ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') x →ₗ[ℝ] U x}
    (hθϕψ : ∀ x (v : V' (g (f x))), θ x v = ϕ x (ψ (f x) v))
    (hgfT : IsProperOnSupport ⇑T (g.comp f))
    (hT : IsProperOnSupport ⇑T f :=
      IsProperOnSupport.of_comp (g := g) hgfT f.contMDiff.continuous g.contMDiff.continuous)
    (hgT : IsProperOnSupport ⇑(mapPushforward ϕ hϕ T hT) g :=
      isProperOnSupport_mapPushforward ϕ hϕ hT hgfT) :
    mapPushforward ψ hψ (mapPushforward ϕ hϕ T hT) hgT =
      mapPushforward θ (Bundle.Pullback.contMDiff_fiberwise_comp_comp g f f.contMDiff
        (ψ := fun y ↦ ψ y) hψ (φ := fun x ↦ ϕ x) hϕ hθϕψ) T hgfT := by
  -- Move `ψ` inside the pushforward along `f`, as the family `x ↦ ϕ x ∘ ψ (f x)` out of `f*(g*V')`.
  let β (x : X) : ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) x →ₗ[ℝ] U x :=
    θ x
  simp only [mapPushforward_eq_pushforward ψ, mapPushforward_eq_pushforward θ,
    precompCompactConvergenceCLM_mapCLM_mapPushforward ϕ hϕ hψ (β := β) hθϕψ,
    mapPushforward_eq_pushforward β]
  rw [pushforward_pushforward _ (hgfT.mono
    (dsupport_precompCompactConvergenceCLM_mapCLM_subset _ _ T))]
  congr 1
  ext s
  simp only [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  refine congrArg T (BundleTest.ext fun x ↦ ?_)
  rw [mapCLM_apply, mapCLM_apply]
  -- The fibres of `f*(g*V')` and `(g ∘ f)*V'` at `x` are both `V' (g (f x))` by definition, and
  -- `(g.comp f) x = g (f x)` holds by `rfl`, so the equation is applied as a term.
  exact congrArg (θ x) (compTestCLE_apply g f s x)

/-- **The pushforward along the identity.** Pushing `T` forward along the identity of `Y` through a
smooth family of linear maps `ϕ y : (id*V) y → U₁ y` is transposing it by the same family
`ψ y : V y → U₁ y`. -/
theorem mapPushforward_id {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    {U₁ : Y → Type*} [∀ y, AddCommGroup (U₁ y)] [∀ y, Module ℝ (U₁ y)]
    [∀ y, TopologicalSpace (U₁ y)] [TopologicalSpace (TotalSpace G₁ U₁)] [FiberBundle G₁ U₁]
    [VectorBundle ℝ G₁ U₁] [ContMDiffVectorBundle ∞ G₁ U₁ J]
    {ϕ : ∀ y, ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) y →ₗ[ℝ] U₁ y}
    (hϕ : ContMDiff (J.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, G₁)) ∞
      (fun p : TotalSpace F
          ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) ↦
        (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G₁ U₁)))
    {ψ : ∀ y, V y →ₗ[ℝ] U₁ y} (hψϕ : ∀ y (v : V y), ψ y v = ϕ y v)
    {T : BundleTest J G₁ U₁ →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) :
    mapPushforward ϕ hϕ T hT =
      (mapCLM ψ (Bundle.Pullback.contMDiff_fiberwise_of_pullback_id (m := ∞)
        (φ := fun y ↦ ϕ y) hϕ hψϕ)).precompCompactConvergenceCLM W T := by
  ext s
  rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  refine mapPushforward_apply_of_eventuallyEq ϕ hϕ hT s fun _ _ ↦ Eventually.of_forall fun z ↦ ?_
  -- `ContMDiffMap.id z` is `z` and the fibre `(id*V) z` is `V z`, both by definition.
  exact (mapCLM_apply ψ _ s z).trans (hψϕ z (s z))

end Functoriality

/-! ### Bundle morphisms into a pullback bundle -/

section PrecompAlong

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {B₁ : X → Type*} [∀ x, AddCommGroup (B₁ x)] [∀ x, Module ℝ (B₁ x)]
  [∀ x, TopologicalSpace (B₁ x)] [TopologicalSpace (TotalSpace F₁ B₁)]
  [FiberBundle F₁ B₁] [VectorBundle ℝ F₁ B₁] [∀ x, ContinuousSMul ℝ (B₁ x)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {B₂ : Y → Type*} [∀ y, AddCommGroup (B₂ y)] [∀ y, Module ℝ (B₂ y)]
  [∀ y, TopologicalSpace (B₂ y)] [∀ y, IsTopologicalAddGroup (B₂ y)]
  [∀ y, ContinuousSMul ℝ (B₂ y)] [TopologicalSpace (TotalSpace F₂ B₂)]
  [FiberBundle F₂ B₂] [VectorBundle ℝ F₂ B₂]

variable [ContMDiffVectorBundle ∞ F₁ B₁ I] [ContMDiffVectorBundle ∞ F₂ B₂ J]

/-- **Pushing a vector-valued point mass forward through a bundle morphism.** For a smooth bundle
morphism `A : B₁ → f*B₂` and a vector `e` of `B₁` at `x`, the point mass `δ_x e : s ↦ s x e` on the
tests of `B₁*`, a distribution density with values in `B₁`, is pushed forward to the point mass
`δ_(f x) (A x e) : s ↦ s (f x) (A x e)` on the tests of `B₂*`. Here `δ_x e` and `δ_(f x) (A x e)`
are the point masses `TauCeti.BundleTest.delta` with the evaluations `τ ↦ τ e` and `τ ↦ τ (A x e)`
of covectors (`ContinuousLinearMap.applyₗ`). -/
theorem mapPushforward_precompAlong_delta {f : C^∞⟮I, X; J, Y⟯}
    {A : ∀ x, B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ B₂) x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂)
        (E := fun x ↦ B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ B₂) x) x (A x)))
    (x : X) (e : B₁ x)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := F₁ →L[ℝ] ℝ)
      (V := fun x ↦ B₁ x →L[ℝ] Trivial X ℝ x) x
        (ContinuousLinearMap.applyₗ (Trivial X ℝ x) (.id ℝ) e)) f) :
    mapPushforward (V := fun y ↦ B₂ y →L[ℝ] Trivial Y ℝ y)
        (Bundle.Pullback.precompAlong (ContinuousMap.ofClass f) A)
        (Bundle.Pullback.contMDiff_precompAlong (ContinuousMap.ofClass f) hA)
        (delta (I := I) (F := F₁ →L[ℝ] ℝ) (V := fun x ↦ B₁ x →L[ℝ] Trivial X ℝ x) x
          (ContinuousLinearMap.applyₗ (Trivial X ℝ x) (.id ℝ) e)) h =
      delta (I := J) (F := F₂ →L[ℝ] ℝ) (V := fun y ↦ B₂ y →L[ℝ] Trivial Y ℝ y) (f x)
        (ContinuousLinearMap.applyₗ (Trivial Y ℝ (f x)) (.id ℝ) (A x e)) := by
  refine (mapPushforward_delta _ _ x _ h).trans (congrArg _ (ContinuousLinearMap.ext fun τ ↦ ?_))
  -- Both sides are `τ (A x e)`: on the left the composition `∘L` and the evaluation
  -- `ContinuousLinearMap.applyₗ` at `e` unfold to `fiberCLM _ _ x τ e`, on the right `applyₗ` at
  -- `A x e` unfolds to `τ (A x e)`. The fibre at `x` of the pullback of `B₂*` is `(B₂ (f x))*`, and
  -- those of the trivial bundles are `ℝ`, only by definition, so `rw` with
  -- `ContinuousLinearMap.comp_apply` does not apply and the equations are composed as terms.
  exact (DFunLike.congr_fun (fiberCLM_apply
    (Bundle.Pullback.precompAlong (ContinuousMap.ofClass f) A)
    (Bundle.Pullback.contMDiff_precompAlong (ContinuousMap.ofClass f) hA).continuous x τ) e).trans
    (Bundle.Pullback.precompAlong_apply (ContinuousMap.ofClass f) A x τ e)

end PrecompAlong

end TauCeti.BundleTest.Pullback
