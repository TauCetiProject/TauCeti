/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Pullback.Hom
import TauCeti.Topology.VectorBundle.Pullback.InCoordinates

/-!
# Pulling back commutes with the Hom bundle

For a continuous map `f : B' → B` and vector bundles `E₁`, `E₂` over `B`, continuous linear maps
between the fibres of the pullbacks `f *ᵖ E₁` and `f *ᵖ E₂` are exactly the fibres of the pullback
of the Hom bundle `fun b ↦ E₁ b →L[𝕜] E₂ b` (`Bundle.Pullback.homEquiv`). When `f` is `C^n`, this
fibrewise identification is a `C^n` diffeomorphism of total spaces
(`Bundle.Pullback.homDiffeomorph`): in the preferred trivializations both sides have the same
coordinates, by `ContinuousLinearMap.inCoordinates_pullback`.

A smooth covector field `ε` of a real vector bundle `V` of finite rank pulls back along a smooth
map `f` to the smooth covector field `x ↦ ε (f x)` of `f*V` (`Bundle.Pullback.contMDiff_dual_comp`),
and a smooth bundle map `A : V → W` pulls back to the smooth bundle map `x ↦ A (f x)` from `f*V`
to `f*W` (`Bundle.Pullback.contMDiff_hom_comp`).

The fibres of the pullback `id*V` along the identity are those of `V`
(`Bundle.Pullback.idEquiv`), and for smooth maps `f : X → Y` and `g : Y → Z` the fibres of the
iterated pullback `f*(g*W)` are those of the pullback `(g ∘ f)*W` along the composite
(`Bundle.Pullback.compEquiv`). Both identifications are smooth sections of the corresponding Hom
bundles (`Bundle.Pullback.contMDiff_idEquiv`, `Bundle.Pullback.contMDiff_compEquiv`), so they act
on distributional sections: this is how the pullback of distributional sections is compared along
the identity and along composites. For `C^n` maps `f` and `g`, `C^n`
bundle maps `g*W → V` and `f*V → U` compose to a `C^n` bundle map `(g ∘ f)*W → U`
(`ContMDiff.clm_bundle_comp_pullback`).

A `C^n` bundle morphism `A : B₁ → f*V` from a bundle `B₁` over the source of `f` has a transpose,
the `C^n` bundle map `τ ↦ τ ∘ A x` from the pullback `f*(V*)` of the dual bundle to `B₁*`
(`ContMDiffMap.bundleTranspose`, `ContMDiffMap.contMDiff_bundleTranspose`).

Let `θ : N → N'` and `ψ : M → N` be `C^n` maps, and let `W` and `V` be vector bundles over `N` and
`N'`. A bundle map `Φ : W → θ*V` over `N` acts on sections over `M`: it carries a section `σ` of
`ψ*W` to the section `x ↦ Φ (ψ x) (σ x)` of the pullback `(θ ∘ ψ)*V` along the composite. If `Φ` is
`C^m` with `m ≤ n`, this preserves `C^m` sections
(`Bundle.Pullback.contMDiff_comp_clm_bundle_apply`). If `n ≠ 0` and `Φ` is differentiable at `ψ z`,
it preserves sections differentiable at `z`
(`Bundle.Pullback.mdifferentiableAt_comp_clm_bundle_apply`). For `n ≠ 0`, a bundle map `θ*V → W` in
the other direction, differentiable at `ψ z`, also preserves sections differentiable at `z`
(`Bundle.Pullback.mdifferentiableAt_clm_bundle_apply_of_comp`).
-/

public noncomputable section

open Bundle Filter Topology
open scoped Manifold

namespace Bundle.Pullback

variable {𝕜 B B' F₁ F₂ EB HB EB' HB' K : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [FunLike K B' B] [ContinuousMapClass K B' B]

/-- Continuous linear maps between fibres of pullbacks are fibres of the pulled-back Hom bundle. -/
def homEquiv (f : K) (x : B') :
    (((f : B' → B) *ᵖ E₁) x →L[𝕜] ((f : B' → B) *ᵖ E₂) x) ≃L[𝕜]
      ((f : B' → B) *ᵖ (fun b ↦ E₁ b →L[𝕜] E₂ b)) x :=
  ContinuousLinearEquiv.refl 𝕜 _

omit [TopologicalSpace B] [TopologicalSpace B'] [ContinuousMapClass K B' B] in
/-- The pullback Hom identification keeps the underlying continuous linear map. -/
@[simp]
theorem homEquiv_apply (f : K) (x : B')
    (ℓ : ((f : B' → B) *ᵖ E₁) x →L[𝕜] ((f : B' → B) *ᵖ E₂) x) :
    homEquiv f x ℓ = ℓ :=
  (rfl)

omit [TopologicalSpace B] [TopologicalSpace B'] [ContinuousMapClass K B' B] in
/-- The inverse pullback Hom identification keeps the underlying continuous linear map. -/
@[simp]
theorem homEquiv_symm_apply (f : K) (x : B')
    (ℓ : ((f : B' → B) *ᵖ (fun b ↦ E₁ b →L[𝕜] E₂ b)) x) :
    (homEquiv (E₁ := E₁) (E₂ := E₂) f x).symm ℓ = ℓ :=
  (rfl)

/-- The pullback Hom identification is `C^n` on total spaces when `f` is. -/
theorem contMDiff_homEquiv (f : K) (hf : ContMDiff IB' IB n f) :
    ContMDiff (IB'.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) (IB'.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun p : TotalSpace (F₁ →L[𝕜] F₂)
          (fun x ↦ ((f : B' → B) *ᵖ E₁) x →L[𝕜] ((f : B' → B) *ᵖ E₂) x) ↦
        TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := (f : B' → B) *ᵖ (fun b ↦ E₁ b →L[𝕜] E₂ b))
          p.proj (homEquiv f p.proj p.snd)) := by
  refine (contMDiff_iff f hf).2 ⟨contMDiff_proj _, ?_⟩
  refine Bundle.contMDiff_totalSpace_of_eventuallyEq (h := id)
    (hf.comp (contMDiff_proj _)) contMDiff_id fun p ↦ ?_
  refine Filter.Eventually.of_forall fun q ↦ ?_
  simp only [hom_trivializationAt_apply, homEquiv_apply, id]
  exact (ContinuousLinearMap.inCoordinates_pullback (F := F₁) (G := F₂) f f p.proj q.proj p.proj
    q.proj q.snd).symm

/-- The inverse pullback Hom identification is `C^n` on total spaces when `f` is. -/
theorem contMDiff_homEquiv_symm (f : K) (hf : ContMDiff IB' IB n f) :
    ContMDiff (IB'.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) (IB'.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun p : TotalSpace (F₁ →L[𝕜] F₂) ((f : B' → B) *ᵖ (fun b ↦ E₁ b →L[𝕜] E₂ b)) ↦
        TotalSpace.mk' (F₁ →L[𝕜] F₂)
          (E := fun x ↦ ((f : B' → B) *ᵖ E₁) x →L[𝕜] ((f : B' → B) *ᵖ E₂) x)
          p.proj ((homEquiv f p.proj).symm p.snd)) := by
  refine Bundle.contMDiff_totalSpace_of_eventuallyEq (h := Pullback.lift f)
    (contMDiff_proj _) (contMDiff_lift f hf) fun p ↦ ?_
  refine Filter.Eventually.of_forall fun q ↦ ?_
  simp only [hom_trivializationAt_apply, Pullback.lift_proj, Pullback.lift_snd, homEquiv_symm_apply]
  exact ContinuousLinearMap.inCoordinates_pullback (F := F₁) (G := F₂) f f p.proj q.proj p.proj
    q.proj q.snd

/-- For `C^n` `f`, the Hom bundle of two pullbacks and the pullback of the Hom bundle have
`C^n` diffeomorphic total spaces, by the identity on every fibre. -/
def homDiffeomorph (f : K) (hf : ContMDiff IB' IB n f) :
    TotalSpace (F₁ →L[𝕜] F₂)
        (fun x ↦ ((f : B' → B) *ᵖ E₁) x →L[𝕜] ((f : B' → B) *ᵖ E₂) x)
      ≃ₘ^n⟮IB'.prod 𝓘(𝕜, F₁ →L[𝕜] F₂), IB'.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)⟯
      TotalSpace (F₁ →L[𝕜] F₂) ((f : B' → B) *ᵖ (fun b ↦ E₁ b →L[𝕜] E₂ b)) where
  toFun p := ⟨p.proj, homEquiv f p.proj p.snd⟩
  invFun p := ⟨p.proj, (homEquiv f p.proj).symm p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_homEquiv f hf
  contMDiff_invFun := contMDiff_homEquiv_symm f hf

/-- The pullback Hom diffeomorphism acts by `homEquiv` over the same base point. -/
@[simp]
theorem homDiffeomorph_apply (f : K) (hf : ContMDiff IB' IB n f)
    (p : TotalSpace (F₁ →L[𝕜] F₂)
      (fun x ↦ ((f : B' → B) *ᵖ E₁) x →L[𝕜] ((f : B' → B) *ᵖ E₂) x)) :
    homDiffeomorph f hf p = ⟨p.proj, homEquiv f p.proj p.snd⟩ :=
  (rfl)

/-- The inverse pullback Hom diffeomorphism acts by the inverse of `homEquiv`. -/
@[simp]
theorem homDiffeomorph_symm_apply (f : K) (hf : ContMDiff IB' IB n f)
    (p : TotalSpace (F₁ →L[𝕜] F₂) ((f : B' → B) *ᵖ (fun b ↦ E₁ b →L[𝕜] E₂ b))) :
    (homDiffeomorph f hf).symm p = ⟨p.proj, (homEquiv f p.proj).symm p.snd⟩ :=
  (rfl)

section CompApply

variable {EM HM M EN HN N EN' HN' N' F G : Type*}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM] {I : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN] {I' : ModelWithCorners 𝕜 EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup EN'] [NormedSpace 𝕜 EN'] [TopologicalSpace HN']
  {I'' : ModelWithCorners 𝕜 EN' HN'} [TopologicalSpace N'] [ChartedSpace HN' N']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : N' → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module 𝕜 (V y)] [∀ y, TopologicalSpace (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, AddCommGroup (W y)]
  [∀ y, Module 𝕜 (W y)] [∀ y, TopologicalSpace (W y)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  {θ : C^n⟮I', N; I'', N'⟯} {ψ : C^n⟮I, M; I', N⟯}

section Forward

variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)]
  {Φ : ∀ y, W y →L[𝕜] ((θ : N → N') *ᵖ V) y}

/-- **A bundle map over a smooth map acts on `C^m` sections of pullbacks.** Let
`Φ y : W y → V (θ y)` be a `C^m` family of linear maps covering a `C^n` map `θ`, and let `ψ` be a
`C^n` map to the base of `W`, with `m ≤ n`. If `σ` is a `C^m` section of `ψ*W`, then
`x ↦ Φ (ψ x) (σ x)` is a `C^m` section of `(θ ∘ ψ)*V`. -/
theorem contMDiff_comp_clm_bundle_apply {m : WithTop ℕ∞} (hm : m ≤ n)
    (hΦ : ContMDiff I' (I'.prod 𝓘(𝕜, G →L[𝕜] F)) m fun y ↦
      TotalSpace.mk' (G →L[𝕜] F) (E := fun y ↦ W y →L[𝕜] ((θ : N → N') *ᵖ V) y) y (Φ y))
    {σ : Π x, ((ψ : M → N) *ᵖ W) x}
    (hσ : ContMDiff I (I.prod 𝓘(𝕜, G)) m
      fun x ↦ TotalSpace.mk' G (E := (ψ : M → N) *ᵖ W) x (σ x)) :
    ContMDiff I (I.prod 𝓘(𝕜, F)) m
      fun x ↦ TotalSpace.mk' F (E := (θ.comp ψ : M → N') *ᵖ V) x (Φ (ψ x) (σ x)) := by
  -- The image is a section of `ψ*(θ*V)`, which is compared with `(θ ∘ ψ)*V`.
  have h := (contMDiff_mk_iff (F := F) (E := (θ : N → N') *ᵖ V) ψ (ψ.contMDiff.of_le hm)).2 <|
    (hΦ.comp (ψ.contMDiff.of_le hm)).clm_bundle_apply <|
      (contMDiff_mk_iff ψ (ψ.contMDiff.of_le hm)).1 hσ
  simpa only [Function.comp_def, compDiffeomorph_symm_apply] using
    (compDiffeomorph (n := m) V θ ψ).symm.contMDiff.comp h

/-- **A bundle map over a smooth map acts on differentiable sections of pullbacks.** Let
`Φ y : W y → V (θ y)` be a family of linear maps covering a `C^n` map `θ`, and let `ψ` be a `C^n`
map to the base of `W`, with `n ≠ 0`. If `Φ` is differentiable at `ψ z` and a section `σ` of `ψ*W`
is differentiable at `z`, then so is the section `x ↦ Φ (ψ x) (σ x)` of `(θ ∘ ψ)*V`. -/
theorem mdifferentiableAt_comp_clm_bundle_apply (hn : n ≠ 0) {z : M}
    (hΦ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, G →L[𝕜] F)) (fun y ↦
      TotalSpace.mk' (G →L[𝕜] F) (E := fun y ↦ W y →L[𝕜] ((θ : N → N') *ᵖ V) y) y (Φ y)) (ψ z))
    {σ : Π x, ((ψ : M → N) *ᵖ W) x}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, G))
      (fun x ↦ TotalSpace.mk' G (E := (ψ : M → N) *ᵖ W) x (σ x)) z) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun x ↦ TotalSpace.mk' F (E := (θ.comp ψ : M → N') *ᵖ V) x (Φ (ψ x) (σ x))) z := by
  have h₁ := (mdifferentiableAt_lift ψ (ψ.contMDiff.mdifferentiableAt hn)).comp z hσ
  -- The image is a section of `ψ*(θ*V)`, which is compared with `(θ ∘ ψ)*V`.
  have h₂ := TauCeti.Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt (F₀ := F)
    (B := (θ : N → N') *ᵖ V) (I := I') ψ
    ((hΦ.comp z (ψ.contMDiff.mdifferentiableAt hn)).clm_bundle_apply h₁)
  simpa only [Function.comp_def, compDiffeomorph_symm_apply] using
    ((compDiffeomorph (n := 1) V θ ψ).symm.contMDiff.mdifferentiableAt one_ne_zero).comp z h₂

end Forward

/-- **A bundle map over a smooth map acts on differentiable sections of pullbacks**, in the other
direction. Let `Ψ y : V (θ y) → W y` be a family of linear maps, for a `C^n` map `θ`, and let `ψ` be
a `C^n` map to the base of `W`, with `n ≠ 0`. If `Ψ` is differentiable at `ψ z` and a section `τ` of
`(θ ∘ ψ)*V` is differentiable at `z`, then so is the section `x ↦ Ψ (ψ x) (τ x)` of `ψ*W`. -/
theorem mdifferentiableAt_clm_bundle_apply_of_comp
    [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul 𝕜 (W y)] (hn : n ≠ 0)
    {Ψ : ∀ y, ((θ : N → N') *ᵖ V) y →L[𝕜] W y} {z : M}
    (hΨ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, F →L[𝕜] G)) (fun y ↦
      TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ ((θ : N → N') *ᵖ V) y →L[𝕜] W y) y (Ψ y)) (ψ z))
    {τ : Π x, ((θ.comp ψ : M → N') *ᵖ V) x}
    (hτ : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun x ↦ TotalSpace.mk' F (E := (θ.comp ψ : M → N') *ᵖ V) x (τ x)) z) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, G))
      (fun x ↦ TotalSpace.mk' G (E := (ψ : M → N) *ᵖ W) x (Ψ (ψ x) (τ x))) z := by
  refine TauCeti.Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt (I := I') ψ ?_
  have h₁ : MDifferentiableAt I (I'.prod 𝓘(𝕜, F))
      (fun x ↦ TotalSpace.mk' F (E := (θ : N → N') *ᵖ V) (ψ x) (τ x)) z := by
    -- Compare `(θ ∘ ψ)*V` with `ψ*(θ*V)`, then lift along `ψ`.
    have h := ((compDiffeomorph (n := 1) V θ ψ).contMDiff.mdifferentiableAt one_ne_zero).comp z hτ
    -- `Pullback.lift_mk` is instantiated at `τ x`, whose type `V ((θ.comp ψ) x)` is the fibre
    -- `V (θ (ψ x))` of `θ*V` at `ψ x` only after unfolding `ContMDiffMap.comp`.
    simpa only [Function.comp_def, compDiffeomorph_apply,
      fun x ↦ Pullback.lift_mk (F := F) (E := (θ : N → N') *ᵖ V) ψ x (τ x)] using
      (mdifferentiableAt_lift ψ (ψ.contMDiff.mdifferentiableAt hn)).comp z h
  exact (hΨ.comp z (ψ.contMDiff.mdifferentiableAt hn)).clm_bundle_apply h₁

end CompApply

section Dual

open scoped ContDiff

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]

/-- **A covector field pulled back along a smooth map.** If `ε` is a smooth section of the dual
`V* = Hom(V, ℝ)` of a vector bundle `V` over `Y` and `f : X → Y` is smooth, then `x ↦ ε (f x)` is a
smooth section of the dual of the pullback bundle `f*V` over `X`. -/
theorem contMDiff_dual_comp [FiniteDimensional ℝ E] [T2Space X] (f : C^∞⟮I, X; J, Y⟯)
    {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] Trivial X ℝ x) x (ε (f x))) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := (ContinuousMap.ofClass f) *ᵖ V)
    (W := Trivial X ℝ) _).2
    fun σ hσ ↦ Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  -- Read in `V`, the section `σ` of `f*V` is a smooth map along `f`.
  have hσ' : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (E := V) (f x) (σ x)) :=
    ((contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).1 hσ).2
  exact (Bundle.Trivial.contMDiff_mk_iff.1
    ((hε.comp f.contMDiff).clm_bundle_apply hσ')).2

/-- **A bundle map pulled back along a smooth map.** If `A` is a smooth section of the Hom bundle
`Hom(V, W)` of two vector bundles over `Y` and `f : X → Y` is smooth, then `x ↦ A (f x)` is a
smooth section of the Hom bundle `Hom(f*V, f*W)` of their pullbacks. -/
theorem contMDiff_hom_comp [FiniteDimensional ℝ E] [T2Space X] (f : C^∞⟮I, X; J, Y⟯)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Y → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
    [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W J]
    {A : ∀ y, V y →L[ℝ] W y}
    (hA : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun y ↦ V y →L[ℝ] W y) y (A y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G)
        (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] ((ContinuousMap.ofClass f) *ᵖ W) x)
        x (A (f x))) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := (ContinuousMap.ofClass f) *ᵖ V)
    (W := (ContinuousMap.ofClass f) *ᵖ W) _).2 fun σ hσ ↦ ?_
  -- Read in `V` and `W`, the sections `σ` of `f*V` and `x ↦ A (f x) (σ x)` of `f*W` are smooth
  -- maps along `f`.
  have hσ' : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (E := V) (f x) (σ x)) :=
    ((contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).1 hσ).2
  exact (contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).2
    ⟨contMDiff_id, (hA.comp f.contMDiff).clm_bundle_apply hσ'⟩

variable (V) in
/-- The fibre `(id*V) y` of the pullback of `V` along the identity of `Y` is `V y`. -/
def idEquiv (y : Y) :
    V y ≃L[ℝ] ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) y :=
  ContinuousLinearEquiv.refl ℝ _

/-- The identification of the fibres of `V` and of `id*V` keeps every vector. -/
theorem idEquiv_apply (y : Y) (v : V y) : idEquiv (J := J) V y v = v :=
  (rfl)

/-- The inverse identification of the fibres of `id*V` and of `V` keeps every vector. -/
theorem idEquiv_symm_apply (y : Y)
    (v : ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) y) :
    (idEquiv V y).symm v = v :=
  (rfl)

/-- **Pulling back along the identity.** The identifications `V y ≃ (id*V) y` of the fibres
(`Bundle.Pullback.idEquiv`) form a smooth section of the Hom bundle from `V` to its pullback along
the identity of `Y`. -/
theorem contMDiff_idEquiv [FiniteDimensional ℝ E'] [IsManifold J ∞ Y] [T2Space Y]
    [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] :
    ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun y ↦ V y →L[ℝ]
          ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) y) y
        (idEquiv V y).toContinuousLinearMap) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := V)
    (W := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) _).2
    fun σ hσ ↦ ?_
  -- Read in `V`, the section `y ↦ σ y` of `id*V` is `σ` itself.
  exact (contMDiff_iff (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯))
    ContMDiffMap.id.contMDiff).2 ⟨contMDiff_id, hσ⟩

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  {W : Z → Type*} [TopologicalSpace (TotalSpace F W)]
  [∀ z, AddCommGroup (W z)] [∀ z, Module ℝ (W z)] [∀ z, TopologicalSpace (W z)]
  [FiberBundle F W] [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W K]

omit [IsManifold I ∞ X] in
variable (W) in
/-- For smooth maps `f : X → Y` and `g : Y → Z`, the fibres `(f*(g*W)) x` of the iterated pullback
and `((g ∘ f)*W) x` of the pullback along the composite are both `W (g (f x))`. -/
def compEquiv (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) (x : X) :
    ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ W)) x ≃L[ℝ]
      ((ContinuousMap.ofClass (g.comp f)) *ᵖ W) x :=
  ContinuousLinearEquiv.refl ℝ _

omit [IsManifold I ∞ X] in
/-- The identification of the fibres of `f*(g*W)` and of `(g ∘ f)*W` keeps every vector. -/
theorem compEquiv_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) (x : X)
    (v : ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ W)) x) :
    compEquiv W g f x v = v :=
  (rfl)

omit [IsManifold I ∞ X] in
/-- The inverse identification of the fibres of `(g ∘ f)*W` and of `f*(g*W)` keeps every
vector. -/
theorem compEquiv_symm_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) (x : X)
    (v : ((ContinuousMap.ofClass (g.comp f)) *ᵖ W) x) :
    (compEquiv W g f x).symm v = v :=
  (rfl)

/-- **Pulling back along a composite.** For smooth maps `f : X → Y` and `g : Y → Z`, the
identifications `(f*(g*W)) x ≃ ((g ∘ f)*W) x` of the fibres (`Bundle.Pullback.compEquiv`) form a
smooth section of the Hom bundle from the iterated pullback `f*(g*W)` to the pullback `(g ∘ f)*W`
along the composite. -/
theorem contMDiff_compEquiv [FiniteDimensional ℝ E] [T2Space X]
    [∀ z, IsTopologicalAddGroup (W z)] [∀ z, ContinuousSMul ℝ (W z)]
    (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ W)) x →L[ℝ]
          ((ContinuousMap.ofClass (g.comp f)) *ᵖ W) x) x
        (compEquiv W g f x).toContinuousLinearMap) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ W))
    (W := (ContinuousMap.ofClass (g.comp f)) *ᵖ W) _).2 fun σ hσ ↦ ?_
  -- Read in `g*W` along `f`, and then in `W` along `g`, the section `σ` is the smooth map
  -- `x ↦ (g (f x), σ x)`, which is also its reading in `W` along `g ∘ f`.
  have h₁ := ((contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).1 hσ).2
  have h₂ := ((contMDiff_iff (ContinuousMap.ofClass g) g.contMDiff).1 h₁).2
  exact (contMDiff_iff (ContinuousMap.ofClass (g.comp f)) (g.comp f).contMDiff).2
    ⟨contMDiff_id, h₂⟩

end Dual

end Bundle.Pullback

section AlongMap

variable {𝕜 EM HM M EN HN N F : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM] {I : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN}
  [TopologicalSpace N] [ChartedSpace HN N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)] [∀ y, TopologicalSpace (V y)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- **Composing bundle maps along two maps.** Let `ϕ x : V (f x) → U x` and `ψ y : W (g y) → V y` be
`C^n` families of linear maps, sections of the Hom bundles from `f*V` to `U` and from `g*W` to `V`.
Then the composites `θ x = ϕ x ∘ ψ (f x)` form a `C^n` section of the Hom bundle from the pullback
`(g ∘ f)*W` along the composite to `U`. The bundles need not have finite rank. -/
theorem ContMDiff.clm_bundle_comp_pullback
    [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)]
    {EN' HN' N' F' G : Type*} [NormedAddCommGroup EN'] [NormedSpace 𝕜 EN'] [TopologicalSpace HN']
    {K : ModelWithCorners 𝕜 EN' HN'} [TopologicalSpace N'] [ChartedSpace HN' N']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {W : N' → Type*} [TopologicalSpace (TotalSpace F' W)]
    [∀ z, AddCommGroup (W z)] [∀ z, Module 𝕜 (W z)] [∀ z, TopologicalSpace (W z)]
    [FiberBundle F' W] [VectorBundle 𝕜 F' W]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {U : M → Type*} [TopologicalSpace (TotalSpace G U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module 𝕜 (U x)] [∀ x, TopologicalSpace (U x)]
    [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul 𝕜 (U x)]
    [FiberBundle G U] [VectorBundle 𝕜 G U]
    {g : C^n⟮J, N; K, N'⟯} {f : C^n⟮I, M; J, N⟯}
    {ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →L[𝕜] U x}
    (hϕ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] G)
        (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[𝕜] U x) x (ϕ x)))
    {ψ : ∀ y, ((ContinuousMap.ofClass g) *ᵖ W) y →L[𝕜] V y}
    (hψ : ContMDiff J (J.prod 𝓘(𝕜, F' →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (F' →L[𝕜] F)
        (E := fun y ↦ ((ContinuousMap.ofClass g) *ᵖ W) y →L[𝕜] V y) y (ψ y)))
    {θ : ∀ x, ((ContinuousMap.ofClass (g.comp f)) *ᵖ W) x →L[𝕜] U x}
    (hθ : ∀ x (w : W (g (f x))), θ x w = ϕ x (ψ (f x) w)) :
    ContMDiff I (I.prod 𝓘(𝕜, F' →L[𝕜] G)) n
      (fun x ↦ TotalSpace.mk' (F' →L[𝕜] G)
        (E := fun x ↦ ((ContinuousMap.ofClass (g.comp f)) *ᵖ W) x →L[𝕜] U x) x (θ x)) := by
  intro x₀
  have hϕ' := ((contMDiffAt_hom_bundle _).1 (hϕ x₀)).2
  have hψ' := ((contMDiffAt_hom_bundle _).1 (hψ (f x₀))).2.comp x₀ (f.contMDiff x₀)
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, (hϕ'.clm_comp hψ').congr_of_eventuallyEq ?_⟩
  -- Near `x₀` the coordinates of `θ` are the composites of those of `ϕ` and of `ψ` along `f`.
  filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
    ((trivializationAt F V (f x₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (f x₀)))] with x hx
  have h : θ x = (ϕ x).comp (ψ (f x)) := ContinuousLinearMap.ext (hθ x)
  -- The coordinates of `ψ (f x)` as a map of fibres over `x` are those of `ψ` at `f x`.
  have h₁ : ContinuousLinearMap.inCoordinates F' ((ContinuousMap.ofClass (g.comp f)) *ᵖ W) F
      ((ContinuousMap.ofClass f) *ᵖ V) x₀ x x₀ x (ψ (f x)) =
        ContinuousLinearMap.inCoordinates F' ((ContinuousMap.ofClass g) *ᵖ W) F V
          (f x₀) (f x) (f x₀) (f x) (ψ (f x)) :=
    (ContinuousLinearMap.inCoordinates_pullback (ContinuousMap.ofClass (g.comp f))
      (ContinuousMap.ofClass f) x₀ x x₀ x (ψ (f x))).trans
      (ContinuousLinearMap.inCoordinates_pullback_left (ContinuousMap.ofClass g)
        (f x₀) (f x) (f x₀) (f x) (ψ (f x))).symm
  rw [h]
  exact (ContinuousLinearMap.inCoordinates_comp (W := (ContinuousMap.ofClass f) *ᵖ V)
    (ϕ x) (ψ (f x)) hx).trans (congrArg _ h₁)

namespace ContMDiffMap

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {B₁ : M → Type*} [∀ x, AddCommGroup (B₁ x)] [∀ x, Module 𝕜 (B₁ x)]
  [∀ x, TopologicalSpace (B₁ x)]

/-- The **transpose of a bundle morphism** `A : B₁ → f*V`, a family of continuous linear maps
`A x : B₁ x → V (f x)`: the maps `τ ↦ τ ∘ A x` from the fibres `(V (f x))*` of the pullback of the
dual bundle `V*` to the fibres `(B₁ x)*` of the dual bundle `B₁*`. -/
def bundleTranspose (f : C^n⟮I, M; J, N⟯)
    (A : ∀ x, B₁ x →L[𝕜] ((ContinuousMap.ofClass f) *ᵖ V) x) (x : M) :
    ((ContinuousMap.ofClass f) *ᵖ (fun y ↦ V y →L[𝕜] Trivial N 𝕜 y)) x →L[𝕜]
      (B₁ x →L[𝕜] Trivial M 𝕜 x) :=
  -- The fibre of the pullback of `V*` at `x` is `(V (f x))*`.
  ContinuousLinearMap.precomp 𝕜 (A x)

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle in the type of the
-- left-hand side, so tagging this theorem is a `simpNF` violation.
/-- The transpose of `A x` sends a covector `τ` of `V` at `f x` to `v ↦ τ (A x v)`. -/
theorem bundleTranspose_apply (f : C^n⟮I, M; J, N⟯)
    (A : ∀ x, B₁ x →L[𝕜] ((ContinuousMap.ofClass f) *ᵖ V) x) (x : M)
    (τ : V (f x) →L[𝕜] Trivial N 𝕜 (f x)) (v : B₁ x) : f.bundleTranspose A x τ v = τ (A x v) :=
  (rfl)

variable [TopologicalSpace (TotalSpace F₁ B₁)] [FiberBundle F₁ B₁] [VectorBundle 𝕜 F₁ B₁]

/-- **The transpose of a `C^n` bundle morphism is `C^n`**: if `A : B₁ → f*V` is a `C^n` section of
the Hom bundle, then so is its transpose, from the pullback of `V*` to `B₁*`. The bundles need not
have finite rank. -/
theorem contMDiff_bundleTranspose
    [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul 𝕜 (V y)]
    (f : C^n⟮I, M; J, N⟯) {A : ∀ x, B₁ x →L[𝕜] ((ContinuousMap.ofClass f) *ᵖ V) x}
    (hA : ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F)
        (E := fun x ↦ B₁ x →L[𝕜] ((ContinuousMap.ofClass f) *ᵖ V) x) x (A x))) :
    ContMDiff I (I.prod 𝓘(𝕜, (F →L[𝕜] 𝕜) →L[𝕜] (F₁ →L[𝕜] 𝕜))) n
      (fun x ↦ TotalSpace.mk' ((F →L[𝕜] 𝕜) →L[𝕜] (F₁ →L[𝕜] 𝕜))
        (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ (fun y ↦ V y →L[𝕜] Trivial N 𝕜 y)) x →L[𝕜]
          (B₁ x →L[𝕜] Trivial M 𝕜 x)) x (f.bundleTranspose A x)) := by
  intro x₀
  have hA' := ((contMDiffAt_hom_bundle _).1 (hA x₀)).2
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, hA'.clm_precomp.congr_of_eventuallyEq ?_⟩
  -- Near `x₀` the coordinates of the transpose are precomposition with the coordinates of `A`.
  filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((trivializationAt F V (f x₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f x₀))),
    (trivializationAt F₁ B₁ x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x₀)] with x hx hx₁
  ext ℓ v
  -- The chart of the pullback of `V*` at `x₀` is the pullback of the chart of `V*` at `f x₀`.
  have hx' : x ∈ (trivializationAt (F →L[𝕜] 𝕜) ((ContinuousMap.ofClass f) *ᵖ
      (fun y ↦ V y →L[𝕜] Trivial N 𝕜 y)) x₀).baseSet :=
    show f x ∈ (trivializationAt (F →L[𝕜] 𝕜) (fun y ↦ V y →L[𝕜] Trivial N 𝕜 y) (f x₀)).baseSet by
      simpa using hx
  have hs : (trivializationAt (F →L[𝕜] 𝕜) ((ContinuousMap.ofClass f) *ᵖ
      (fun y ↦ V y →L[𝕜] Trivial N 𝕜 y)) x₀).symm x ℓ =
        (trivializationAt (F →L[𝕜] 𝕜) (fun y ↦ V y →L[𝕜] Trivial N 𝕜 y) (f x₀)).symm (f x) ℓ :=
    Trivialization.symm_pullback _ (ContinuousMap.ofClass f) (by simpa using hx) ℓ
  -- The covector of `V` at `f x` with coordinates `ℓ` reads vectors in the chart of `V`.
  have hℓ (w : V (f x)) :
      (trivializationAt (F →L[𝕜] 𝕜) (fun y ↦ V y →L[𝕜] Trivial N 𝕜 y) (f x₀)).symm (f x) ℓ w =
        ℓ ((trivializationAt F V (f x₀)).continuousLinearMapAt 𝕜 (f x) w) := by
    simpa [Trivialization.coe_linearMapAt_of_mem _ hx] using
      TauCeti.hom_trivializationAt_symm_apply (L := Trivial N 𝕜) hx (by simp) ℓ w
  rw [inCoordinates_apply_eq₂ hx' hx₁ (by simp), hs]
  -- The coordinates of `A x v'` are read in the chart of `V` at `f x₀`.
  have hAv : ContinuousLinearMap.inCoordinates F₁ B₁ F ((ContinuousMap.ofClass f) *ᵖ V)
      x₀ x x₀ x (A x) v = (trivializationAt F V (f x₀)).continuousLinearMapAt 𝕜 (f x)
        (A x ((trivializationAt F₁ B₁ x₀).symm x v)) :=
    (DFunLike.congr_fun (ContinuousLinearMap.inCoordinates_pullback_right
      (ContinuousMap.ofClass f) x₀ x x₀ x (A x)) v).trans <|
        congrArg (fun w ↦ (trivializationAt F V (f x₀)).continuousLinearMapAt 𝕜 (f x) (A x w))
          (Trivialization.symmL_apply _ hx₁ v)
  refine Eq.trans ?_ (congrArg ℓ hAv).symm
  rw [f.bundleTranspose_apply]
  simpa using hℓ (A x ((trivializationAt F₁ B₁ x₀).symm x v))

end ContMDiffMap

end AlongMap
