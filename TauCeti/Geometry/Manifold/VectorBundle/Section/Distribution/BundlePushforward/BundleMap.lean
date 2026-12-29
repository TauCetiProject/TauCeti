/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.Transpose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.Contraction
import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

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
(`TauCeti.BundleTest.Pullback.precompAlong`), and the pushforward is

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

## Main declarations

* `TauCeti.BundleTest.Pullback.mapPushforward`: the pushforward `f_*^ϕ T`, with
  `TauCeti.BundleTest.Pullback.mapPushforward_apply_eq_cutoffCompCLM` and
  `TauCeti.BundleTest.Pullback.mapPushforward_apply_of_eventuallyEq`.
* `TauCeti.BundleTest.Pullback.dsupport_mapPushforward_subset`: `supp (f_*^ϕ T) ⊆ f (supp T)`.
* `TauCeti.BundleTest.Pullback.smulSectionDualCLM_mapPushforward`: contraction with a section.
* `TauCeti.BundleTest.Pullback.mapPushforward_mapPushforward`: functoriality.
* `TauCeti.BundleTest.Pullback.precompAlong`, `TauCeti.BundleTest.Pullback.contMDiff_precompAlong`:
  the transposes `τ ↦ τ ∘ A x` of a smooth bundle morphism `A : B₁ → f*B₂`.
* `TauCeti.BundleTest.Pullback.mapPushforward_precompAlong_delta_apply`:
  `δ_x e ↦ δ_(f x) (A x e)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds, with values in vector bundles)
  and §8.2 (the pushforward of a distribution along a map proper on its support).
-/

public noncomputable section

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
density with values in `B₁` and `f_*^ϕ T` is one with values in `B₂`. The family `ϕ` then comes from
a bundle morphism `B₁ → f*B₂` (`TauCeti.BundleTest.Pullback.precompAlong`), which is applied to `T`
before pushing forward. -/
def mapPushforward (hT : IsProperOnSupport ⇑T f) : BundleTest J F V →L_c[ℝ] W :=
  pushforward (mapDualCLM ϕ hϕ T) (hT.mono (dsupport_mapDualCLM_subset ϕ hϕ T))

/-- The pushforward through `ϕ` is the pushforward along `f` of the transpose `T ∘ ϕ`. -/
theorem mapPushforward_eq_pushforward (hT : IsProperOnSupport ⇑T f) :
    mapPushforward ϕ hϕ T hT =
      pushforward (mapDualCLM ϕ hϕ T) (hT.mono (dsupport_mapDualCLM_subset ϕ hϕ T)) :=
  (rfl)

/-- **Values of the pushforward with a cutoff.** `(f_*^ϕ T) s = T (ϕ (χ f^*s))` for every smooth
compactly supported `χ` equal to one near `supp T ∩ f⁻¹(supp s)`. -/
theorem mapPushforward_apply_eq_cutoffCompCLM (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑T ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) :
    mapPushforward ϕ hϕ T hT s = T (mapCLM ϕ hϕ (cutoffCompCLM χ hχc f s)) := by
  rw [mapPushforward_eq_pushforward, pushforward_apply_eq_cutoffCompCLM _ s hχc
    (hχ.filter_mono (nhdsSet_mono (inter_subset_inter_left _
      (dsupport_mapDualCLM_subset ϕ hϕ T))))]
  exact mapDualCLM_apply ϕ hϕ T _

/-- **Values of the pushforward.** `(f_*^ϕ T) s = T t` for every test `t` of `U` which agrees with
`x ↦ ϕ x (s (f x))` near each point of the support of `T`. -/
theorem mapPushforward_apply_of_eventuallyEq (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {t : BundleTest I G U} (ht : ∀ x ∈ dsupport ⇑T, ∀ᶠ z in 𝓝 x, t z = ϕ z (s (f z))) :
    mapPushforward ϕ hϕ T hT s = T t := by
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [mapPushforward_apply_eq_cutoffCompCLM ϕ hϕ hT s hχc hχ]
  refine map_eq_map_of_eventuallyEq T (eventually_nhdsSet_iff_forall.2 fun x hx ↦ ?_)
  filter_upwards [cutoffCompCLM_eventuallyEq hχc f s hχ hx, ht x hx] with z hz hz'
  exact (mapCLM_apply ϕ hϕ _ z).trans ((congrArg (ϕ z) hz).trans hz'.symm)

/-- **The support of the pushforward** lies in the image of the support:
`supp (f_*^ϕ T) ⊆ f (supp T)`. -/
theorem dsupport_mapPushforward_subset [T2Space Y] (hT : IsProperOnSupport ⇑T f) :
    dsupport ⇑(mapPushforward ϕ hϕ T hT) ⊆ f '' dsupport ⇑T :=
  (dsupport_pushforward_subset _).trans (image_mono (dsupport_mapDualCLM_subset ϕ hϕ T))

/-- If `f` is proper on the support of `T` and `g ∘ f` is too, then `g` is proper on the support of
the pushforward `f_*^ϕ T`. -/
theorem isProperOnSupport_mapPushforward [T2Space Y] {Z : Type*} [TopologicalSpace Z] {g : Y → Z}
    (hT : IsProperOnSupport ⇑T f) (hgfT : IsProperOnSupport ⇑T (g ∘ f)) :
    IsProperOnSupport ⇑(mapPushforward ϕ hϕ T hT) g :=
  isProperOnSupport_pushforward _ (hgfT.mono (dsupport_mapDualCLM_subset ϕ hϕ T))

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
  simp only [mapPushforward_eq_pushforward, mapDualCLM_smul]
  exact pushforward_smul _ c _

/-- **The pushforward of a point mass** at `x`, with a continuous linear map `ℓ` on the fibre
`U x`, is the functional `s ↦ ℓ (ϕ x (s (f x)))`, a point mass at `f x`. -/
theorem mapPushforward_delta_apply (x : X) (ℓ : U x →L[ℝ] W)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := G) (V := U) x ℓ) f) (s : BundleTest J F V) :
    mapPushforward ϕ hϕ (delta (I := I) (F := G) (V := U) x ℓ) h s = ℓ (ϕ x (s (f x))) := by
  obtain ⟨χ, hχc, hχ⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiffMap_one_nhds_hasCompactSupport I
  rw [mapPushforward_apply_eq_cutoffCompCLM ϕ hϕ h s hχc (hχ.filter_mono (nhdsSet_mono
    (inter_subset_left.trans (dsupport_delta_subset (I := I) (F := G) x ℓ)))), delta_apply,
    mapCLM_apply]
  refine congrArg (fun v ↦ ℓ (ϕ x v)) ((cutoffCompCLM_apply χ hχc f s x).trans ?_)
  rw [hχ.self_of_nhdsSet x (mem_singleton x), one_smul]

/-- Through the identity maps of the fibres `(f*V) x = V (f x)`, the pushforward is the pushforward
`TauCeti.BundleTest.Pullback.pushforward` of functionals on the tests of `f*V`. -/
theorem mapPushforward_id {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T f) :
    mapPushforward (U := (ContinuousMap.ofClass f) *ᵖ V) (fun _ ↦ LinearMap.id) contMDiff_id T hT =
      pushforward T hT := by
  simp only [mapPushforward_eq_pushforward, mapDualCLM_id]

/-- **Contracting a pushforward with a section.** The contraction of `f_*^ϕ T` with a smooth section
`s` of `V` is the scalar pushforward of the contraction of `T` with the smooth section
`x ↦ ϕ x (s (f x))` of `U`: `⟨f_*^ϕ T, s⟩ = f_* ⟨T, ϕ(f^*s)⟩`. -/
theorem smulSectionDualCLM_mapPushforward [FiniteDimensional ℝ E'] (s : Cₛ^∞⟮J; F, V⟯)
    (hT : IsProperOnSupport ⇑T f) :
    smulSectionDualCLM s (mapPushforward ϕ hϕ T hT) =
      BundleTest.pushforward (smulSectionDualCLM (mapLinearMap ϕ hϕ (s.pullback f)) T) f
        (hT.mono (dsupport_smulSectionDualCLM_subset _ T)) := by
  simp only [mapPushforward_eq_pushforward, smulSectionDualCLM_pushforward,
    smulSectionDualCLM_mapDualCLM]

/-- **Naturality of the pushforward in the bundle over `Y`.** For a smooth bundle map `α` from `V₀`
to `V` over `Y`, transposing `f_*^ϕ T` by `α` is pushing `T` forward through the family
`β x = ϕ x ∘ α (f x)`. -/
theorem mapDualCLM_mapPushforward {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {V₀ : Y → Type*} [∀ y, AddCommGroup (V₀ y)] [∀ y, Module ℝ (V₀ y)]
    [∀ y, TopologicalSpace (V₀ y)] [TopologicalSpace (TotalSpace F₀ V₀)] [FiberBundle F₀ V₀]
    [VectorBundle ℝ F₀ V₀] [ContMDiffVectorBundle ∞ F₀ V₀ J] {α : ∀ y, V₀ y →ₗ[ℝ] V y}
    (hα : ContMDiff (J.prod 𝓘(ℝ, F₀)) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F₀ V₀ ↦ (⟨p.proj, α p.proj p.snd⟩ : TotalSpace F V)))
    {β : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V₀) x →ₗ[ℝ] U x}
    (hβ : ContMDiff (I.prod 𝓘(ℝ, F₀)) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F₀ ((ContinuousMap.ofClass f) *ᵖ V₀) ↦
        (⟨p.proj, β p.proj p.snd⟩ : TotalSpace G U)))
    (hβϕα : ∀ x (v : V₀ (f x)), β x v = ϕ x (α (f x) v)) (hT : IsProperOnSupport ⇑T f) :
    mapDualCLM α hα (mapPushforward ϕ hϕ T hT) = mapPushforward β hβ T hT := by
  ext s
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [mapDualCLM_apply, mapPushforward_apply_eq_cutoffCompCLM β hβ hT s hχc hχ]
  refine mapPushforward_apply_of_eventuallyEq ϕ hϕ hT _ fun x hx ↦ ?_
  filter_upwards [cutoffCompCLM_eventuallyEq hχc f s hχ hx] with z hz
  rw [mapCLM_apply, mapCLM_apply]
  exact (congrArg (β z) hz).trans (hβϕα z (s (f z)))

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
maps. If `f` and `g ∘ f` are proper on the support of `T`, pushing `T` forward through `ϕ` along `f`
and then through `ψ` along `g` is pushing it forward along `g ∘ f` through the family
`θ x = ϕ x ∘ ψ (f x)`. -/
theorem mapPushforward_mapPushforward
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F ((ContinuousMap.ofClass f) *ᵖ V) ↦
        (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
    (hψ : ContMDiff (J.prod 𝓘(ℝ, F')) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F' ((ContinuousMap.ofClass g) *ᵖ V') ↦
        (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F V)))
    {θ : ∀ x, ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') x →ₗ[ℝ] U x}
    (hθ : ContMDiff (I.prod 𝓘(ℝ, F')) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F' ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') ↦
        (⟨p.proj, θ p.proj p.snd⟩ : TotalSpace G U)))
    (hθϕψ : ∀ x (v : V' (g (f x))), θ x v = ϕ x (ψ (f x) v))
    (hT : IsProperOnSupport ⇑T f) (hgfT : IsProperOnSupport ⇑T (g.comp f))
    (hgT : IsProperOnSupport ⇑(mapPushforward ϕ hϕ T hT) g :=
      isProperOnSupport_mapPushforward ϕ hϕ hT hgfT) :
    mapPushforward ψ hψ (mapPushforward ϕ hϕ T hT) hgT = mapPushforward θ hθ T hgfT := by
  ext s
  -- The part `L` of the support of `T` over `supp s` is compact, and so is its image in `Y`.
  set L := dsupport ⇑T ∩ (g.comp f) ⁻¹' closure {z | s z ≠ 0}
  have hL : IsCompact L := hgfT.isCompact s.isCompact_tsupport
  obtain ⟨χ, hχc, hχ⟩ := hL.exists_contMDiffMap_one_nhds_hasCompactSupport I
  obtain ⟨χ', hχc', hχ'⟩ :=
    (hL.image f.contMDiff.continuous).exists_contMDiffMap_one_nhds_hasCompactSupport J
  -- `f (supp T) ∩ g⁻¹(supp s)` is the image of `L`.
  have hfL : f '' dsupport ⇑T ∩ g ⁻¹' closure {z | s z ≠ 0} = f '' L := by
    rw [← image_inter_preimage, preimage_preimage]
    simp_rw [L, ← ContMDiffMap.comp_apply g f]
  -- Near `f (supp T)`, the test `ψ (χ' g^*s)` of `V` is `y ↦ ψ y (s (g y))`.
  have hs' {y : Y} (hy : y ∈ f '' dsupport ⇑T) :
      ∀ᶠ z in 𝓝 y, mapCLM ψ hψ (cutoffCompCLM χ' hχc' g s) z = ψ z (s (g z)) :=
    (cutoffCompCLM_eventuallyEq hχc' g s (by rwa [hfL]) hy).mono fun z hz ↦
      (mapCLM_apply ψ hψ _ z).trans (congrArg (ψ z) hz)
  rw [mapPushforward_apply_of_eventuallyEq ψ hψ hgT s fun _ hy ↦
      hs' (dsupport_mapPushforward_subset ϕ hϕ hT hy),
    mapPushforward_apply_eq_cutoffCompCLM θ hθ hgfT s hχc hχ]
  refine mapPushforward_apply_of_eventuallyEq ϕ hϕ hT _ fun x hx ↦ ?_
  filter_upwards [cutoffCompCLM_eventuallyEq hχc (g.comp f) s hχ hx,
    (f.contMDiff.continuous.tendsto x).eventually (hs' ⟨x, hx, rfl⟩)] with z h h'
  -- Both sides are `ϕ z (ψ (f z) (s (g (f z))))` near `x`.
  exact ((mapCLM_apply θ hθ _ z).trans (congrArg (θ z) h)).trans
    ((hθϕψ z (s (g (f z)))).trans (congrArg (ϕ z) h'.symm))

end Functoriality

/-! ### Bundle morphisms into a pullback bundle -/

section PrecompAlong

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {B₁ : X → Type*} [∀ x, AddCommGroup (B₁ x)] [∀ x, Module ℝ (B₁ x)]
  [∀ x, TopologicalSpace (B₁ x)] [TopologicalSpace (TotalSpace F₁ B₁)]
  [FiberBundle F₁ B₁] [VectorBundle ℝ F₁ B₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {B₂ : Y → Type*} [∀ y, AddCommGroup (B₂ y)] [∀ y, Module ℝ (B₂ y)]
  [∀ y, TopologicalSpace (B₂ y)] [∀ y, IsTopologicalAddGroup (B₂ y)]
  [∀ y, ContinuousSMul ℝ (B₂ y)] [TopologicalSpace (TotalSpace F₂ B₂)]
  [FiberBundle F₂ B₂] [VectorBundle ℝ F₂ B₂]

/-- The **transposes of a bundle morphism** `A : B₁ → f*B₂`, a family of continuous linear maps
`A x : B₁ x → B₂ (f x)`: the linear maps `τ ↦ τ ∘ A x` from the fibres `(B₂ (f x))*` of the pullback
of the dual bundle `B₂*` to the fibres `(B₁ x)*` of the dual bundle `B₁*`. -/
def precompAlong (f : C^∞⟮I, X; J, Y⟯) (A : ∀ x, B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ B₂) x)
    (x : X) :
    ((ContinuousMap.ofClass f) *ᵖ (fun y ↦ B₂ y →L[ℝ] Trivial Y ℝ y)) x →ₗ[ℝ]
      (B₁ x →L[ℝ] Trivial X ℝ x) where
  -- The fibre of the pullback of `B₂*` at `x` is `(B₂ (f x))*`.
  toFun τ := ContinuousLinearMap.comp (show B₂ (f x) →L[ℝ] ℝ from τ) (A x)
  map_add' _ _ := ContinuousLinearMap.add_comp _ _ _
  map_smul' _ _ := ContinuousLinearMap.smul_comp _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [LocallyCompactSpace E']
  [IsManifold J ∞ Y] [∀ y, IsTopologicalAddGroup (B₂ y)] [∀ y, ContinuousSMul ℝ (B₂ y)] in
/-- The transpose of `A x` sends a covector `τ` of `B₂` at `f x` to `e ↦ τ (A x e)`. -/
theorem precompAlong_apply (f : C^∞⟮I, X; J, Y⟯)
    (A : ∀ x, B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ B₂) x) (x : X)
    (τ : B₂ (f x) →L[ℝ] Trivial Y ℝ (f x)) (e : B₁ x) :
    precompAlong f A x τ e = τ (A x e) :=
  (rfl)

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] in
/-- The transposes of a smooth bundle morphism `A : B₁ → f*B₂` are smooth, as a map of total spaces
from the pullback of `B₂*` to `B₁*`. -/
theorem contMDiff_precompAlong (f : C^∞⟮I, X; J, Y⟯)
    {A : ∀ x, B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ B₂) x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂)
        (E := fun x ↦ B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ B₂) x) x (A x))) :
    ContMDiff (I.prod 𝓘(ℝ, F₂ →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, F₁ →L[ℝ] ℝ)) ∞
      (fun p : TotalSpace (F₂ →L[ℝ] ℝ)
          ((ContinuousMap.ofClass f) *ᵖ (fun y ↦ B₂ y →L[ℝ] Trivial Y ℝ y)) ↦
        (⟨p.proj, precompAlong f A p.proj p.snd⟩ :
          TotalSpace (F₁ →L[ℝ] ℝ) (fun x ↦ B₁ x →L[ℝ] Trivial X ℝ x))) := by
  -- The identity of `ℝ` is a smooth section of `Hom(f*ℝ, ℝ)`, the trivial bundles over `Y` and `X`.
  have h₁ : ContMDiff I (I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
        (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ (Trivial Y ℝ)) x →L[ℝ] Trivial X ℝ x) x
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (TauCeti.Manifold.contMDiff_hom_iff (V := (ContinuousMap.ofClass f) *ᵖ (Trivial Y ℝ))
      (W := Trivial X ℝ) _).2 fun σ hσ ↦ Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
        (Bundle.Trivial.contMDiff_mk_iff.1
          ((Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).1 hσ).2).2⟩
  -- Read a covector of `B₂` at `f x` as a linear map between the fibres of `f*B₂` and `f*ℝ`.
  have h₂ := Bundle.Pullback.contMDiff_homEquiv_symm (E₁ := B₂) (E₂ := Trivial Y ℝ) (F₁ := F₂)
    (F₂ := ℝ) (ContinuousMap.ofClass f) f.contMDiff
  have h₃ := ContMDiff.clm_bundle_comp (V₁ := B₁) (V₂ := (ContinuousMap.ofClass f) *ᵖ B₂)
    (V₃ := (ContinuousMap.ofClass f) *ᵖ (Trivial Y ℝ)) h₂ (hA.comp (contMDiff_proj _))
  refine (ContMDiff.clm_bundle_comp (V₁ := B₁) (V₂ := (ContinuousMap.ofClass f) *ᵖ (Trivial Y ℝ))
    (V₃ := Trivial X ℝ) (h₁.comp (contMDiff_proj _)) h₃).congr fun p ↦ ?_
  rw [Bundle.Pullback.homEquiv_symm_apply]
  -- Both sides are `e ↦ p.snd (A p.proj e)`, the fibres of `f*B₂` and `f*ℝ` being those of `B₂` and
  -- `ℝ` by definition.
  rfl

variable [ContMDiffVectorBundle ∞ F₁ B₁ I] [ContMDiffVectorBundle ∞ F₂ B₂ J]

/-- **Pushing a vector-valued point mass forward through a bundle morphism.** For a smooth bundle
morphism `A : B₁ → f*B₂` and a vector `e` of `B₁` at `x`, the point mass `δ_x e : s ↦ s x e` on the
tests of `B₁*`, a distribution density with values in `B₁`, is pushed forward to the point mass
`δ_(f x) (A x e) : s ↦ s (f x) (A x e)` on the tests of `B₂*`. Here `δ_x e` is the point mass
`TauCeti.BundleTest.delta` with the evaluation `ε : τ ↦ τ e` of covectors at `e`. -/
theorem mapPushforward_precompAlong_delta_apply {f : C^∞⟮I, X; J, Y⟯}
    {A : ∀ x, B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ B₂) x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂)
        (E := fun x ↦ B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ B₂) x) x (A x)))
    {x : X} {e : B₁ x} {ε : (B₁ x →L[ℝ] Trivial X ℝ x) →L[ℝ] ℝ} (hε : ∀ τ, ε τ = τ e)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := F₁ →L[ℝ] ℝ)
      (V := fun x ↦ B₁ x →L[ℝ] Trivial X ℝ x) x ε) f)
    (s : BundleTest J (F₂ →L[ℝ] ℝ) (fun y ↦ B₂ y →L[ℝ] Trivial Y ℝ y)) :
    mapPushforward (V := fun y ↦ B₂ y →L[ℝ] Trivial Y ℝ y) (precompAlong f A)
        (contMDiff_precompAlong f hA)
        (delta (I := I) (F := F₁ →L[ℝ] ℝ) (V := fun x ↦ B₁ x →L[ℝ] Trivial X ℝ x) x ε) h s =
      s (f x) (A x e) := by
  rw [mapPushforward_delta_apply, hε]
  exact precompAlong_apply f A x (s (f x)) e

end PrecompAlong

end TauCeti.BundleTest.Pullback
