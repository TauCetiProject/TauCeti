/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.Contraction

/-!
# Pushforward of distribution densities through a bundle morphism

Let `f : X → Y` be a smooth map of manifolds, `B₁ → X` and `B₂ → Y` smooth real vector bundles and
`A : B₁ → f*B₂` a smooth bundle morphism, a smooth family of linear maps `A x : B₁ x → B₂ (f x)`.
A distribution density `T` on `X` with values in `B₁`, with `f` proper on its support, is pushed
forward to a distribution density on `Y` with values in `B₂`: first apply `A`, which gives a
distribution density with values in `f*B₂`, then push forward along `f`
(`TauCeti.BundleTest.Pullback.pushforward`).

Distribution densities with values in `B` are the functionals on the tests of the dual bundle `B*`,
so this file works on the test side. There `A` acts through its transpose, the smooth family of
linear maps `τ ↦ τ ∘ A x` from `(f*B₂*)_x = (B₂ (f x))*` to `(B₁ x)*`
(`Bundle.Pullback.transpose`). More generally, let `V → Y` and `U → X` be smooth vector bundles and
`ϕ x : V (f x) → U x` a smooth family of linear maps, a section of the Hom bundle from `f*V` to `U`.
A test `s` of `V` pulls back to the section `x ↦ ϕ x (s (f x))` of `U`, and the pushforward through
`ϕ` of a functional `T` on the tests of `U` is

`(f_*^ϕ T) s = T (χ ϕ(f^*s))`,

with `χ` a cutoff equal to one near `supp T ∩ f⁻¹(supp s)`
(`TauCeti.BundleTest.Pullback.mapPushforward`). The cutoff pullbacks `s ↦ χ ϕ(f^*s)` form a family
of cutoff pullbacks along `f`, so the independence of the cutoff, the support bound and linearity
are those of `TauCeti.BundleTest.IsCutoffPullback`.

The pushforward through `ϕ` commutes with contraction by smooth sections,
`⟨f_*^ϕ T, s⟩ = f_* ⟨T, ϕ(f^*s)⟩`, and is functorial: pushing forward through `ϕ` along `f` and then
through `ψ` along `g` is pushing forward along `g ∘ f` through `x ↦ ϕ x ∘ ψ (f x)`. For a morphism
`A` as above and `e ∈ B₁ x`, the point mass `δ_x e` is sent to `δ_(f x) (A x e)`.

## Main declarations

* `TauCeti.BundleTest.Pullback.cutoffCompMapCLM`: the cutoff pullback `s ↦ χ ϕ(f^*s)` of tests.
* `TauCeti.BundleTest.Pullback.mapPushforward`: the pushforward `f_*^ϕ T`.
* `TauCeti.BundleTest.Pullback.mapPushforward_eq_pushforward`: it is the pushforward along `f` of
  the functional `T ∘ ϕ` on the tests of `f*V`.
* `TauCeti.BundleTest.Pullback.dsupport_mapPushforward_subset`: `supp (f_*^ϕ T) ⊆ f (supp T)`.
* `TauCeti.BundleTest.Pullback.smulSectionDualCLM_mapPushforward`: contraction with a section.
* `TauCeti.BundleTest.Pullback.mapPushforward_id`,
  `TauCeti.BundleTest.Pullback.mapPushforward_mapPushforward`: functoriality.
* `TauCeti.BundleTest.Pullback.mapPushforward_delta`,
  `TauCeti.BundleTest.Pullback.mapPushforward_transpose_delta`: point masses.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds, with values in vector bundles)
  and §8.2 (the pushforward of a distribution along a map proper on its support).
-/

public noncomputable section

open Bundle Set Filter Function ContMDiffSection
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti.BundleTest.Pullback

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [LocallyCompactSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold J ∞ Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : X → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
  [∀ x, TopologicalSpace (U x)] [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul ℝ (U x)]
  [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U I]
  {f : C^∞⟮I, X; J, Y⟯}

/-! ### Pulling tests back through a family of fibre maps -/

section CutoffComp

variable (ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] U x)
  (hϕ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G)
      (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] U x) x (ϕ x)))

/-- The **pullback of tests through `ϕ`, cut off by `χ`**: for a smooth map `f : X → Y` and a smooth
family of linear maps `ϕ x : V (f x) → U x`, a test `s` of `V` is sent to the test
`x ↦ χ x • ϕ x (s (f x))` of `U`, for a smooth compactly supported function `χ` on `X`. It is a
continuous linear map for the test topologies. -/
def cutoffCompMapCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) :
    BundleTest J F V →L[ℝ] BundleTest I G U :=
  (mapCLM (fun x ↦ (ϕ x).toLinearMap)
    ((hϕ.comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id)).comp (cutoffCompCLM χ hχ f)

@[simp]
theorem cutoffCompMapCLM_apply (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (s : BundleTest J F V) (x : X) :
    cutoffCompMapCLM ϕ hϕ χ hχ s x = χ x • ϕ x (s (f x)) := by
  rw [cutoffCompMapCLM, ContinuousLinearMap.comp_apply, mapCLM_apply]
  -- The fibre of `f*V` at `x` is `V (f x)` only by definition, so `rw` does not apply to
  -- `cutoffCompCLM_apply` and the equations are composed as terms.
  exact (congrArg (ϕ x) (cutoffCompCLM_apply χ hχ f s x)).trans ((ϕ x).map_smul (χ x) (s (f x)))

/-- The cutoff pullback of a test `s` agrees with `x ↦ ϕ x (s (f x))` near every point of a set `S`,
when the cutoff is one near the points of `S` mapped into the support of `s`. -/
theorem cutoffCompMapCLM_eventuallyEq {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (s : BundleTest J F V) {S : Set X}
    (hχ : ∀ᶠ x in 𝓝ˢ (S ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) {x : X} (hx : x ∈ S) :
    ∀ᶠ z in 𝓝 x, cutoffCompMapCLM ϕ hϕ χ hχc s z = ϕ z (s (f z)) := by
  filter_upwards [cutoffCompCLM_eventuallyEq hχc f s hχ hx] with z hz
  rw [cutoffCompMapCLM, ContinuousLinearMap.comp_apply, mapCLM_apply]
  -- The fibre of `f*V` at `z` is `V (f z)` only by definition, so `rw` does not apply to `hz`.
  exact congrArg (ϕ z) hz

/-- The cutoff pullbacks `s ↦ χ ϕ(f^*s)` form a family of cutoff pullbacks along `f`, so the generic
pushforward theory of `TauCeti.BundleTest.IsCutoffPullback` applies to them. -/
theorem isCutoffPullback_cutoffCompMapCLM :
    IsCutoffPullback (I := I) (J := J) (F := F) (V := V) (F' := G) (V' := U) f
      (cutoffCompMapCLM ϕ hϕ) where
  closure_ne_zero_subset χ hχ s := by
    refine closure_minimal (fun x hx ↦ ?_)
      ((_root_.isClosed_tsupport _).inter (isClosed_closure.preimage f.contMDiff.continuous))
    rw [mem_ofPred_eq, cutoffCompMapCLM_apply, smul_ne_zero_iff] at hx
    exact ⟨subset_tsupport _ hx.1, subset_closure fun h ↦ hx.2 ((congrArg (ϕ x) h).trans
      (ϕ x).map_zero)⟩
  closure_sub_ne_zero_subset hχ hχ' s := closure_mono fun x hx ↦ by
    rw [mem_ofPred_eq, sub_apply, cutoffCompMapCLM_apply, cutoffCompMapCLM_apply, ← sub_smul,
      smul_ne_zero_iff] at hx
    exact sub_ne_zero.1 hx.1

end CutoffComp

/-! ### The pushforward through a family of fibre maps -/

section MapPushforward

variable [T2Space X] {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
  (ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] U x)
  (hϕ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G)
      (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] U x) x (ϕ x)))
  {T : BundleTest I G U →L_c[ℝ] W}

variable (T) in
/-- The **pushforward through a bundle morphism** `f_*^ϕ T` of a functional `T` on the tests of a
bundle `U` over `X`, along a smooth map `f : X → Y` proper on the support of `T` and through a
smooth family of linear maps `ϕ x : V (f x) → U x`, for a bundle `V` over `Y`: the functional
`s ↦ T (χ ϕ(f^*s))` on the tests of `V`, where `χ` is a cutoff equal to one near
`supp T ∩ f⁻¹(supp s)`.

For `U = B₁*` and `V = B₂*` the duals of vector bundles over `X` and `Y`, `T` is a distribution
density with values in `B₁` and `f_*^ϕ T` is one with values in `B₂`. The family `ϕ` is then the
transpose of a bundle morphism `B₁ → f*B₂` (`Bundle.Pullback.transpose`), which is applied to `T`
before pushing forward (`TauCeti.BundleTest.Pullback.mapPushforward_eq_pushforward`). -/
def mapPushforward (hT : IsProperOnSupport ⇑T f) : BundleTest J F V →L_c[ℝ] W :=
  (isCutoffPullback_cutoffCompMapCLM ϕ hϕ).pushforward T hT

/-- **Values of the pushforward with a cutoff.** `(f_*^ϕ T) s = T (χ ϕ(f^*s))` for every smooth
compactly supported `χ` equal to one near `supp T ∩ f⁻¹(supp s)`. -/
theorem mapPushforward_apply_eq_cutoffCompMapCLM (hT : IsProperOnSupport ⇑T f)
    (s : BundleTest J F V) {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑T ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) :
    mapPushforward ϕ hϕ T hT s = T (cutoffCompMapCLM ϕ hϕ χ hχc s) :=
  (isCutoffPullback_cutoffCompMapCLM ϕ hϕ).pushforward_apply_eq hT s hχc hχ

/-- **Values of the pushforward.** `(f_*^ϕ T) s = T t` for every test `t` of `U` which agrees with
`x ↦ ϕ x (s (f x))` near each point of the support of `T`. -/
theorem mapPushforward_apply_of_eventuallyEq (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {t : BundleTest I G U} (ht : ∀ x ∈ dsupport ⇑T, ∀ᶠ z in 𝓝 x, t z = ϕ z (s (f z))) :
    mapPushforward ϕ hϕ T hT s = T t :=
  (isCutoffPullback_cutoffCompMapCLM ϕ hϕ).pushforward_apply_of_eventuallyEq hT s
    fun _ hχc hχ x hx ↦ ((cutoffCompMapCLM_eventuallyEq ϕ hϕ hχc s hχ hx).and (ht x hx)).mono
      fun _ h ↦ h.1.trans h.2.symm

/-- **The support of the pushforward** lies in the image of the support:
`supp (f_*^ϕ T) ⊆ f (supp T)`. -/
theorem dsupport_mapPushforward_subset [T2Space Y] (hT : IsProperOnSupport ⇑T f) :
    dsupport ⇑(mapPushforward ϕ hϕ T hT) ⊆ f '' dsupport ⇑T :=
  (isCutoffPullback_cutoffCompMapCLM ϕ hϕ).dsupport_pushforward_subset f.contMDiff.continuous hT

/-- If `f` is proper on the support of `T` and `g ∘ f` is too, then `g` is proper on the support of
the pushforward `f_*^ϕ T`. -/
theorem isProperOnSupport_mapPushforward [T2Space Y] {Z : Type*} [TopologicalSpace Z] {g : Y → Z}
    (hT : IsProperOnSupport ⇑T f) (hgfT : IsProperOnSupport ⇑T (g ∘ f)) :
    IsProperOnSupport ⇑(mapPushforward ϕ hϕ T hT) g :=
  (isCutoffPullback_cutoffCompMapCLM ϕ hϕ).isProperOnSupport_pushforward f.contMDiff.continuous hT
    hgfT

/-- The pushforward of the zero functional is zero. -/
@[simp]
theorem mapPushforward_zero (h0 : IsProperOnSupport ⇑(0 : BundleTest I G U →L_c[ℝ] W) f) :
    mapPushforward ϕ hϕ 0 h0 = 0 :=
  (isCutoffPullback_cutoffCompMapCLM ϕ hϕ).pushforward_zero h0

/-- The pushforward is additive. -/
theorem mapPushforward_add {S : BundleTest I G U →L_c[ℝ] W} (hS : IsProperOnSupport ⇑S f)
    (hT : IsProperOnSupport ⇑T f) (hST : IsProperOnSupport ⇑(S + T) f := hS.add hT) :
    mapPushforward ϕ hϕ (S + T) hST = mapPushforward ϕ hϕ S hS + mapPushforward ϕ hϕ T hT :=
  (isCutoffPullback_cutoffCompMapCLM ϕ hϕ).pushforward_add hS hT hST

/-- The pushforward commutes with every scalar multiplication on the values. -/
theorem mapPushforward_smul {R : Type*} [Monoid R] [DistribMulAction R W] [SMulCommClass ℝ R W]
    [ContinuousConstSMul R W] (hT : IsProperOnSupport ⇑T f) (c : R)
    (hcT : IsProperOnSupport ⇑(c • T) f := hT.smul c) :
    mapPushforward ϕ hϕ (c • T) hcT = c • mapPushforward ϕ hϕ T hT :=
  (isCutoffPullback_cutoffCompMapCLM ϕ hϕ).pushforward_smul hT c hcT

/-! ### Applying the fibre maps first -/

/-- **The bundle morphism is applied first**: the pushforward through `ϕ` is the pushforward along
`f` of the functional `T ∘ ϕ` on the tests of `f*V`. -/
theorem mapPushforward_eq_pushforward (hT : IsProperOnSupport ⇑T f) :
    mapPushforward ϕ hϕ T hT =
      pushforward
        ((mapCLM (fun x ↦ (ϕ x).toLinearMap)
          ((hϕ.comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id)).precompCompactConvergenceCLM
            W T)
        (hT.mono (dsupport_precompCompactConvergenceCLM_mapCLM_subset _ _ T)) := by
  ext s
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [mapPushforward_apply_eq_cutoffCompMapCLM ϕ hϕ hT s hχc hχ,
    pushforward_apply_eq_cutoffCompCLM _ s hχc (hχ.filter_mono (nhdsSet_mono
      (inter_subset_inter_left _ (dsupport_precompCompactConvergenceCLM_mapCLM_subset _ _ T)))),
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, cutoffCompMapCLM,
    ContinuousLinearMap.comp_apply]

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass f *ᵖ V` in the
-- identity maps on the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- Through the identity maps of the fibres `(f*V) x = V (f x)`, the pushforward is the pushforward
`TauCeti.BundleTest.Pullback.pushforward` of functionals on the tests of `f*V`. -/
theorem mapPushforward_fiberId_eq_pushforward [∀ y, IsTopologicalAddGroup (V y)]
    [∀ y, ContinuousSMul ℝ (V y)]
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T f) :
    mapPushforward (U := (ContinuousMap.ofClass f) *ᵖ V) (fun _ ↦ .id ℝ _)
      (contMDiff_id_endomorphism (V := (ContinuousMap.ofClass f) *ᵖ V)) T hT =
        pushforward T hT := by
  ext s
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [pushforward_apply_eq_cutoffCompCLM hT s hχc hχ]
  exact mapPushforward_apply_of_eventuallyEq _
    (contMDiff_id_endomorphism (V := (ContinuousMap.ofClass f) *ᵖ V)) hT s fun x hx ↦
    cutoffCompCLM_eventuallyEq hχc f s hχ hx

/-! ### Point masses and contractions -/

/-- **The pushforward of a point mass** `δ_x ℓ` through `ϕ` is the point mass
`δ_(f x) (ℓ ∘ ϕ x)`. -/
@[simp]
theorem mapPushforward_delta (x : X) (ℓ : U x →L[ℝ] W)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := G) (V := U) x ℓ) f) :
    mapPushforward ϕ hϕ (delta (I := I) (F := G) (V := U) x ℓ) h =
      delta (I := J) (F := F) (V := V) (f x) (ℓ ∘L ϕ x) := by
  have hδ : (mapCLM (fun x ↦ (ϕ x).toLinearMap)
      ((hϕ.comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id)).precompCompactConvergenceCLM W
        (delta (I := I) (F := G) (V := U) x ℓ) =
      delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x (ℓ ∘L ϕ x) := by
    ext s
    rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, delta_apply, mapCLM_apply,
      delta_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  simp only [mapPushforward_eq_pushforward, hδ]
  exact pushforward_delta x _ _

/-- **Contracting a pushforward with a section.** The contraction of `f_*^ϕ T` with a smooth section
`s` of `V` is the scalar pushforward of the contraction of `T` with the smooth section
`x ↦ ϕ x (s (f x))` of `U`: `⟨f_*^ϕ T, s⟩ = f_* ⟨T, ϕ(f^*s)⟩`. -/
theorem smulSectionDualCLM_mapPushforward [FiniteDimensional ℝ E'] (s : Cₛ^∞⟮J; F, V⟯)
    (hT : IsProperOnSupport ⇑T f) :
    smulSectionDualCLM s (mapPushforward ϕ hϕ T hT) =
      BundleTest.pushforward (smulSectionDualCLM
          (mapLinearMap (fun x ↦ (ϕ x).toLinearMap)
            ((hϕ.comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id) (s.pullback f)) T) f
        (hT.mono (dsupport_smulSectionDualCLM_subset _ T)) := by
  rw [mapPushforward_eq_pushforward, smulSectionDualCLM_pushforward]
  congr 1
  ext φ
  rw [smulSectionDualCLM_apply, smulSectionDualCLM_apply,
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  refine congrArg T (BundleTest.ext fun x ↦ ?_)
  rw [mapCLM_apply, smulSectionCLM_apply, smulSectionCLM_apply, map_smul, mapLinearMap_apply]

end MapPushforward

/-! ### Functoriality -/

section Functoriality

variable [FiniteDimensional ℝ E'] [T2Space X] [T2Space Y] {W : Type*} [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]

/-- **The pushforward along the identity.** Pushing `T` forward along the identity of `Y` through a
smooth family of linear maps `ϕ y : (id*V) y → U' y` is applying `ϕ` to the tests, read on the tests
of `V` through the identification `TauCeti.BundleTest.Pullback.idTestCLE` of the fibres
`(id*V) y = V y`. -/
theorem mapPushforward_id {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {U' : Y → Type*} [∀ y, AddCommGroup (U' y)] [∀ y, Module ℝ (U' y)]
    [∀ y, TopologicalSpace (U' y)] [∀ y, IsTopologicalAddGroup (U' y)]
    [∀ y, ContinuousSMul ℝ (U' y)] [TopologicalSpace (TotalSpace G' U')] [FiberBundle G' U']
    [VectorBundle ℝ G' U'] [ContMDiffVectorBundle ∞ G' U' J]
    (ϕ : ∀ y, ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) y →L[ℝ] U' y)
    (hϕ : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] G')) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G')
        (E := fun y ↦ ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) y →L[ℝ]
          U' y) y (ϕ y)))
    {T : BundleTest J G' U' →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) :
    mapPushforward ϕ hϕ T hT =
      idTestCLE.toContinuousLinearMap.precompCompactConvergenceCLM W
        ((mapCLM (fun y ↦ (ϕ y).toLinearMap)
          ((hϕ.comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id)).precompCompactConvergenceCLM
            W T) := by
  rw [mapPushforward_eq_pushforward, pushforward_id]

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [LocallyCompactSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' K]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]

/-- **Functoriality of the pushforward through bundle morphisms.** Let `f : X → Y` and `g : Y → Z`
be smooth maps and let `ϕ x : V (f x) → U x` and `ψ y : V' (g y) → V y` be smooth families of linear
maps. If `f` and `g ∘ f` are proper on the support of `T`, pushing `T` forward through `ϕ` along `f`
and then through `ψ` along `g` is pushing it forward along `g ∘ f` through the family
`θ x = ϕ x ∘ ψ (f x)`. -/
theorem mapPushforward_mapPushforward {g : C^∞⟮J, Y; K, Z⟯}
    {ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] U x}
    (hϕ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G)
        (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] U x) x (ϕ x)))
    {ψ : ∀ y, ((ContinuousMap.ofClass g) *ᵖ V') y →L[ℝ] V y}
    (hψ : ContMDiff J (J.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F)
        (E := fun y ↦ ((ContinuousMap.ofClass g) *ᵖ V') y →L[ℝ] V y) y (ψ y)))
    {θ : ∀ x, ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') x →L[ℝ] U x}
    (hθ : ∀ x (v : V' (g (f x))), θ x v = ϕ x (ψ (f x) v))
    {T : BundleTest I G U →L_c[ℝ] W} (hT : IsProperOnSupport ⇑T f)
    (hgfT : IsProperOnSupport ⇑T (g.comp f))
    (hgT : IsProperOnSupport ⇑(mapPushforward ϕ hϕ T hT) g :=
      isProperOnSupport_mapPushforward ϕ hϕ hT hgfT) :
    mapPushforward ψ hψ (mapPushforward ϕ hϕ T hT) hgT =
      mapPushforward θ (Bundle.Pullback.contMDiff_hom_comp_comp hψ hϕ hθ) T hgfT := by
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
  -- Pull `s` back to `Y` with the cutoff `χ'`, which is one near the image of `L`, and to `X` with
  -- the cutoff `χ`, which is one near `L`.
  rw [mapPushforward_apply_of_eventuallyEq ψ hψ hgT s fun _ hy ↦
      cutoffCompMapCLM_eventuallyEq ψ hψ hχc' s (by rwa [hfL])
        (dsupport_mapPushforward_subset ϕ hϕ hT hy),
    mapPushforward_apply_eq_cutoffCompMapCLM θ _ hgfT s hχc hχ]
  refine mapPushforward_apply_of_eventuallyEq ϕ hϕ hT _ fun x hx ↦ ?_
  filter_upwards [cutoffCompMapCLM_eventuallyEq θ
      (Bundle.Pullback.contMDiff_hom_comp_comp hψ hϕ hθ) hχc s hχ hx,
    (f.contMDiff.continuous.tendsto x).eventually (cutoffCompMapCLM_eventuallyEq ψ hψ hχc' s
      (S := f '' dsupport ⇑T) (by rwa [hfL]) ⟨x, hx, rfl⟩)] with z h h'
  -- Both sides are `ϕ z (ψ (f z) (s (g (f z))))`. The equations live in fibres over
  -- `(g.comp f) z` and `g (f z)`, equal only by definition, so they are composed as terms.
  exact h.trans ((hθ z (s (g (f z)))).trans (congrArg (ϕ z) h').symm)

end Functoriality

/-! ### Bundle morphisms into a pullback bundle -/

section Transpose

variable [T2Space X] {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] {B₁ : X → Type*} [∀ x, AddCommGroup (B₁ x)] [∀ x, Module ℝ (B₁ x)]
  [∀ x, TopologicalSpace (B₁ x)] [TopologicalSpace (TotalSpace F₁ B₁)]
  [FiberBundle F₁ B₁] [VectorBundle ℝ F₁ B₁] [ContMDiffVectorBundle ∞ F₁ B₁ I]
  [∀ x, ContinuousSMul ℝ (B₁ x)]
  [FiniteDimensional ℝ F] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]

/-- **Pushing a vector-valued point mass forward through a bundle morphism.** For a smooth bundle
morphism `A : B₁ → f*V` and a vector `e` of `B₁` at `x`, the point mass `δ_x e : τ ↦ τ x e` on the
tests of `B₁*`, a distribution density with values in `B₁`, is pushed forward to the point mass
`δ_(f x) (A x e)` on the tests of `V*`, a distribution density with values in `V`. Here `δ_x e` is
the point mass `TauCeti.BundleTest.delta` with the evaluation of covectors at `e`
(`ContinuousLinearMap.applyₗ`). -/
theorem mapPushforward_transpose_delta
    {A : ∀ x, B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ V) x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] F)
        (E := fun x ↦ B₁ x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ V) x) x (A x)))
    (x : X) (e : B₁ x)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := F₁ →L[ℝ] ℝ)
      (V := fun x ↦ B₁ x →L[ℝ] Trivial X ℝ x) x
        (ContinuousLinearMap.applyₗ (Trivial X ℝ x) (.id ℝ) e)) f) :
    mapPushforward (V := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) (Bundle.Pullback.transpose f A)
        (Bundle.Pullback.contMDiff_transpose f hA)
        (delta (I := I) (F := F₁ →L[ℝ] ℝ) (V := fun x ↦ B₁ x →L[ℝ] Trivial X ℝ x) x
          (ContinuousLinearMap.applyₗ (Trivial X ℝ x) (.id ℝ) e)) h =
      delta (I := J) (F := F →L[ℝ] ℝ) (V := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) (f x)
        (ContinuousLinearMap.applyₗ (Trivial Y ℝ (f x)) (.id ℝ) (A x e)) :=
  -- Both sides evaluate a covector `τ` of `V` at `f x` to `τ (A x e)`. The fibre at `x` of the
  -- pullback of `V*` is `(V (f x))*`, and those of the trivial bundles are `ℝ`, only by definition,
  -- so `rw` with `ContinuousLinearMap.comp_apply` does not apply.
  (mapPushforward_delta _ _ x _ h).trans (congrArg _ (ContinuousLinearMap.ext fun τ ↦
    Bundle.Pullback.transpose_apply f A x τ e))

end Transpose

end TauCeti.BundleTest.Pullback
