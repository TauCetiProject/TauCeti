/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Pulling back commutes with the Hom bundle

For a continuous map `f : B' → B` and vector bundles `E₁`, `E₂` over `B`, continuous linear maps
between the fibres of the pullbacks `f *ᵖ E₁` and `f *ᵖ E₂` are exactly the fibres of the pullback
of the Hom bundle `fun b ↦ E₁ b →L[𝕜] E₂ b` (`Bundle.Pullback.homEquiv`). When `f` is `C^n`, this
fibrewise identification is a `C^n` diffeomorphism of total spaces
(`Bundle.Pullback.homDiffeomorph`): in the preferred trivializations both sides have the same
coordinates, by `ContinuousLinearMap.inCoordinates_pullback_of_mem`.

A smooth covector field `ε` of a real vector bundle `V` of finite rank pulls back along a smooth
map `f` to the smooth covector field `x ↦ ε (f x)` of `f*V` (`Bundle.Pullback.contMDiff_dual_comp`).

The fibres of the pullback `id*V` along the identity are those of `V`
(`Bundle.Pullback.idEquiv`), and for smooth maps `f : X → Y` and `g : Y → Z` the fibres of the
iterated pullback `f*(g*W)` are those of the pullback `(g ∘ f)*W` along the composite
(`Bundle.Pullback.compEquiv`). Both identifications are smooth sections of the corresponding Hom
bundles (`Bundle.Pullback.contMDiff_idEquiv`, `Bundle.Pullback.contMDiff_compEquiv`), so they act
on distributional sections: this is how the pullback of distributional sections is compared along
the identity and along composites. The same identifications of fibres are smooth maps of total
spaces, from `V` to `id*V` and from `(g ∘ f)*W` to `f*(g*W)`
(`Bundle.Pullback.contMDiff_totalSpaceMk_id`, `Bundle.Pullback.contMDiff_totalSpaceMk_comp`).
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

omit [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
/-- Near each point, Hom-bundle coordinates between pullbacks are the original Hom-bundle
coordinates at the image points. -/
private theorem eventually_inCoordinates_pullback_eq (f : K)
    (hf : Continuous f) (x₀ : B') :
    ∀ᶠ y in 𝓝 x₀, ∀ ℓ : E₁ (f y) →L[𝕜] E₂ (f y),
      ContinuousLinearMap.inCoordinates F₁ ((f : B' → B) *ᵖ E₁) F₂ ((f : B' → B) *ᵖ E₂)
          x₀ y x₀ y ℓ =
        ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ (f x₀) (f y) (f x₀) (f y) ℓ := by
  filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((trivializationAt F₁ E₁ (f x₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F₁ E₁ (f x₀))),
    hf.continuousAt.preimage_mem_nhds
      ((trivializationAt F₂ E₂ (f x₀)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F₂ E₂ (f x₀)))] with y h₁ h₂ ℓ
  exact ContinuousLinearMap.inCoordinates_pullback_of_mem f f x₀ y ℓ h₁ h₂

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
  filter_upwards [(FiberBundle.continuous_proj (F₁ →L[𝕜] F₂)
    (fun x ↦ ((f : B' → B) *ᵖ E₁) x →L[𝕜] ((f : B' → B) *ᵖ E₂) x)).continuousAt.eventually
    (eventually_inCoordinates_pullback_eq (𝕜 := 𝕜) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) f
      hf.continuous p.proj)] with q hq
  simp only [hom_trivializationAt_apply, homEquiv_apply, id]
  exact (hq q.snd).symm

/-- The inverse pullback Hom identification is `C^n` on total spaces when `f` is. -/
theorem contMDiff_homEquiv_symm (f : K) (hf : ContMDiff IB' IB n f) :
    ContMDiff (IB'.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) (IB'.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun p : TotalSpace (F₁ →L[𝕜] F₂) ((f : B' → B) *ᵖ (fun b ↦ E₁ b →L[𝕜] E₂ b)) ↦
        TotalSpace.mk' (F₁ →L[𝕜] F₂)
          (E := fun x ↦ ((f : B' → B) *ᵖ E₁) x →L[𝕜] ((f : B' → B) *ᵖ E₂) x)
          p.proj ((homEquiv f p.proj).symm p.snd)) := by
  refine Bundle.contMDiff_totalSpace_of_eventuallyEq (h := Pullback.lift f)
    (contMDiff_proj _) (contMDiff_lift f hf) fun p ↦ ?_
  filter_upwards [(FiberBundle.continuous_proj (F₁ →L[𝕜] F₂)
    ((f : B' → B) *ᵖ (fun b ↦ E₁ b →L[𝕜] E₂ b))).continuousAt.eventually
    (eventually_inCoordinates_pullback_eq (𝕜 := 𝕜) (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) f
      hf.continuous p.proj)] with q hq
  simp only [hom_trivializationAt_apply, Pullback.lift_proj, Pullback.lift_snd, homEquiv_symm_apply]
  exact hq q.snd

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

omit [FiniteDimensional ℝ F] [∀ y, Module ℝ (V y)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V J] in
/-- The map of total spaces from `V` to its pullback `id*V` along the identity of `Y`, the identity
on every fibre `V y = (id*V) y`, is smooth. -/
theorem contMDiff_totalSpaceMk_id :
    ContMDiff (J.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F)) ∞ fun p : TotalSpace F V ↦
      TotalSpace.mk' F (E := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
        p.proj p.snd :=
  (contMDiff_iff (E := V) (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯))
    contMDiff_id).2 ⟨contMDiff_proj V, contMDiff_id⟩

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

omit [IsManifold I ∞ X] [FiniteDimensional ℝ F] [∀ z, Module ℝ (W z)] [VectorBundle ℝ F W]
  [ContMDiffVectorBundle ∞ F W K] in
/-- The map of total spaces from the pullback `(g ∘ f)*W` along a composite to the iterated
pullback `f*(g*W)`, the identity on every fibre `W (g (f x))`, is smooth. -/
theorem contMDiff_totalSpaceMk_comp (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      fun p : TotalSpace F ((ContinuousMap.ofClass (g.comp f)) *ᵖ W) ↦
        TotalSpace.mk' F (E := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ W))
          p.proj p.snd := by
  refine (contMDiff_iff (E := (ContinuousMap.ofClass g) *ᵖ W)
    (ContinuousMap.ofClass f) f.contMDiff).2 ⟨contMDiff_proj _, ?_⟩
  -- Read in `g*W`, the map is `p ↦ (f p.proj, p.snd)`, and read in `W` it is the canonical map
  -- of `(g ∘ f)*W` to `W`.
  exact (contMDiff_iff (E := W) (ContinuousMap.ofClass g) g.contMDiff).2
    ⟨f.contMDiff.comp (contMDiff_proj _), contMDiff_lift (E := W)
      (ContinuousMap.ofClass (g.comp f)) (g.comp f).contMDiff⟩

end Dual

end Bundle.Pullback
