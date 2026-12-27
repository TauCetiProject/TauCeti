/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle.Tangent
public import TauCeti.Geometry.Manifold.Etale.Proper.Effective
public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Geometry.Manifold.VectorBundle.FrameBundle

/-!
# The action of an orbibundle on its frames

Let `ρ` be an orbibundle over a groupoid `C`, on a vector bundle `V` over the objects with model
fibre `F`. An arrow `a : x ⟶ y` acts by a continuous linear isomorphism `V x ≃ V y`, so it carries a
frame `f : 𝕜ᵐ ≃ V x` at its source to the frame `f` followed by the action of `a`, at its target.
This is a groupoid action of `C` on the projection of the frame bundle of `V`
(`TauCeti.Orbibundle.frameAction`), and it commutes with the right action of the general linear
group (`TauCeti.Orbibundle.frameAction_act_smul`). Every arrow is kept, so this action need not be
free: an arrow `x ⟶ x` fixes a frame at `x` exactly when it acts by the identity on `V x`
(`TauCeti.Orbibundle.fiberMap_frameAction_eq_self_iff`). Smooth families of arrows act smoothly on
smooth families of frames (`TauCeti.Orbibundle.contMDiffAt_frameAction_act`), so over a Lie
groupoid the frame action is a smooth groupoid action
(`TauCeti.Orbibundle.isLieGroupoidAction_frameAction`).

For the tangent orbibundle of a proper étale Lie groupoid, the isotropy representations detect
exactly the ineffective arrows, so an arrow `x ⟶ x` fixes a frame of `T_x C` exactly when it
induces the identity germ near `x`
(`TauCeti.IsProperEtaleGroupoid.fiberMap_frameAction_tangent_eq_self_iff`). Hence a proper étale Lie
groupoid acts freely on its tangent frames exactly when its only ineffective arrows are identities
(`TauCeti.IsProperEtaleGroupoid.forall_eq_id_of_fiberMap_frameAction_tangent_eq_self_iff`). The
effective reduction is such a groupoid, so it acts freely on its tangent frames
(`TauCeti.EffectiveQuotient.fiberMap_frameAction_tangent_eq_self_iff_eq_id`). An ineffective
presentation does not: its ineffective kernel fixes every frame, which is why the frame-bundle
description of an orbifold as the quotient of a manifold by a compact Lie group concerns its
effective reduction.

## Main definitions

* `TauCeti.Orbibundle.frameAction`: the action of the arrows on the frames of an orbibundle.

## Main results

* `TauCeti.Orbibundle.fiberMap_frameAction_eq_self_iff`: the stabilizer of a frame is the kernel of
  the isotropy representation.
* `TauCeti.Orbibundle.isLieGroupoidAction_frameAction`: over a Lie groupoid the frame action is
  smooth.
* `TauCeti.IsProperEtaleGroupoid.fiberMap_frameAction_tangent_eq_self_iff`: in a proper étale Lie
  groupoid, the arrows fixing a tangent frame are the ineffective ones.
* `TauCeti.EffectiveQuotient.fiberMap_frameAction_tangent_eq_self_iff_eq_id`: the effective
  reduction of a proper étale Lie groupoid acts freely on its tangent frames.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Chapter 5 (étale groupoids, their
  actions and the frame bundle of an effective orbifold groupoid).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 1 (the frame bundle of an effective
  orbifold and its presentation as a quotient by an orthogonal group action).
-/

public section

noncomputable section

open Bundle CategoryTheory TauCeti.GroupoidAction TauCeti.FrameBundle
open scoped Manifold ContDiff

namespace TauCeti

namespace Orbibundle

section Frames

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {A K : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A] [TopologicalSpace K]
  {J : ModelWithCorners 𝕜 A K} {n : ℕ∞ω}
  {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : C → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  (ρ : Orbibundle J n F V) (m : ℕ)

/-- The frames `𝕜ᵐ ≃ V x` at the points of `C`, with an arrow acting by postcomposition with its
action on fibres. -/
private def frames : C ⥤ Type _ where
  obj x := (Fin m → 𝕜) ≃L[𝕜] V x
  map a := TypeCat.ofHom fun f ↦ f.trans (ρ.actEquiv a)
  map_id x := by ext f w; simp
  map_comp a b := by ext f w; simp

/-- The frame bundle is the total space of the functor of frames. -/
private def framesEquiv : FrameBundle 𝕜 m F V ≃ Σ x, (frames ρ m).obj x where
  toFun v := ⟨v.proj, v.frameEquiv⟩
  invFun f := FrameBundle.mk f.1 f.2
  left_inv := mk_frameEquiv
  right_inv f := Sigma.ext rfl (heq_of_eq (frameEquiv_mk f.1 f.2))

/-- The **frame action** of an orbibundle over a groupoid: an arrow `a : x ⟶ y` sends a frame
`f : 𝕜ᵐ ≃ V x` at its source to the frame `a • f : 𝕜ᵐ ≃ V y` at its target, `f` followed by the
action of `a` on fibres. -/
@[instance_reducible]
def frameAction : GroupoidAction C (proj : FrameBundle 𝕜 m F V → C) :=
  -- The action of the functor of frames on its total space, transported to the frame bundle.
  ofEquiv (p := Sigma.fst) (framesEquiv ρ m) fun _ ↦ rfl

/-- **The frame action.** An arrow `a` sends a frame `v` at its source to the frame given by the
isomorphism underlying `v` followed by the action of `a`. -/
theorem frameAction_act (a : Quiver.Total C) (v : FrameBundle 𝕜 m F V) (h : a.left = v.proj) :
    (ρ.frameAction m).act a v h =
      FrameBundle.mk a.right (v.frameEquiv.trans (ρ.actEquiv (Quiver.homOfEq a.hom h rfl))) :=
  -- The inverse of `framesEquiv` is `FrameBundle.mk`, and `frames` sends an arrow to
  -- postcomposition with its action.
  (act_ofEquiv (framesEquiv ρ m) (fun _ ↦ rfl) a v h).trans
    (congrArg (framesEquiv ρ m).symm (act_sigma (frames ρ m) a _ _))

/-- An arrow `a : x ⟶ y` sends the frame given by `f : 𝕜ᵐ ≃ V x` to the frame given by `f`
followed by the action of `a`. -/
@[simp]
theorem frameAction_act_mk {x y : C} (a : x ⟶ y) (f : (Fin m → 𝕜) ≃L[𝕜] V x) :
    (ρ.frameAction m).act ⟨x, y, a⟩ (FrameBundle.mk x f) rfl =
      FrameBundle.mk y (f.trans (ρ.actEquiv a)) := by
  refine (frameAction_act ρ m _ _ _).trans ?_
  rw [frameEquiv_mk]
  -- The source of `a` is the base point `x` of `FrameBundle.mk x f` by `proj_mk`, so the cast of
  -- `a` is a cast along `rfl`, which `rw` cannot see through.
  exact congrArg (fun g : x ⟶ y ↦ FrameBundle.mk y (f.trans (ρ.actEquiv g))) (Quiver.homOfEq_rfl a)

/-- The frame vectors of `a • v` are the images under the action of `a` of the frame vectors of
`v`, as points of the total space of `V`. -/
theorem totalSpaceMk_frameEquiv_frameAction_act (a : Quiver.Total C) (v : FrameBundle 𝕜 m F V)
    (h : a.left = v.proj) (w : Fin m → 𝕜) :
    (TotalSpace.mk' F ((ρ.frameAction m).act a v h).proj
        (((ρ.frameAction m).act a v h).frameEquiv w) : TotalSpace F V) =
      TotalSpace.mk' F a.right (ρ.act (Quiver.homOfEq a.hom h rfl) (v.frameEquiv w)) := by
  rw [frameAction_act, frameEquiv_apply, FrameBundle.mk_apply, ContinuousLinearEquiv.trans_apply,
    actEquiv_apply]
  -- The base points agree by `proj_mk`, which `rw` cannot apply under the dependent fibre; it holds
  -- by `rfl`, which closes the goal.
  rfl

/-- **The frame action commutes with the general linear group**: acting by an arrow on a frame
and then by a matrix on the right is acting by the matrix and then by the arrow. -/
theorem frameAction_act_smul (a : Quiver.Total C) (g : (GL (Fin m) 𝕜)ᵐᵒᵖ)
    (v : FrameBundle 𝕜 m F V) (h : a.left = (g • v).proj) :
    (ρ.frameAction m).act a (g • v) h = g • (ρ.frameAction m).act a v h := by
  rw [frameAction_act, frameAction_act, smul_mk]
  congr 1
  ext w
  simp only [ContinuousLinearEquiv.trans_apply, actEquiv_apply, frameEquiv_apply,
    FrameBundle.smul_apply, Matrix.GeneralLinearGroup.toContinuousLinearEquiv_apply]

/-- **Stabilizers of frames.** An arrow `f : x ⟶ x` fixes a frame at `x` exactly when it acts by
the identity on the fibre `V x`. In particular the stabilizer of a frame does not depend on the
frame: it is the kernel of the isotropy representation at `x`. -/
theorem fiberMap_frameAction_eq_self_iff {x : C} (f : x ⟶ x)
    (v : {v : FrameBundle 𝕜 m F V // v.proj = x}) :
    letI := ρ.frameAction m
    fiberMap f v = v ↔ ρ.act f = .id 𝕜 (V x) := by
  let := ρ.frameAction m
  obtain ⟨v, rfl⟩ := v
  rw [Subtype.ext_iff, coe_fiberMap, frameAction_act]
  conv_lhs => rhs; rw [← mk_frameEquiv v]
  rw [mk_inj, Quiver.homOfEq_rfl]
  constructor
  · intro h
    ext w
    simpa using congr($h (v.frameEquiv.symm w))
  · intro h
    ext w
    simp [h]

/-! ### Smoothness of the frame action -/

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H C]

omit [CompleteSpace 𝕜] [IsGroupoid C] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Read in trivializations, the action of an arrow transported along an equality of its source
is the action of the arrow itself. -/
private theorem inCoordinates_act_homOfEq (T : Quiver.Total C) {z : C} (hz : T.left = z)
    (x₀ y₀ : C) :
    ContinuousLinearMap.inCoordinates F V F V x₀ z y₀ T.right
        (ρ.act (Quiver.homOfEq T.hom hz rfl)) =
      ContinuousLinearMap.inCoordinates F V F V x₀ T.left y₀ T.right (ρ.act T.hom) := by
  subst hz
  rw [Quiver.homOfEq_rfl]

/-- **Smooth families of arrows act smoothly on smooth families of frames.** If the arrows `a y`
and the frames `v y` at their sources are `C^n` functions of a parameter `y` at `y₀`, and the
target map is `C^n` at `a y₀`, then the frames `a y • v y` are `C^n` at `y₀`. -/
theorem contMDiffAt_frameAction_act {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    [TopologicalSpace HM] {L : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {a : M → Quiver.Total C} {v : M → FrameBundle 𝕜 m F V} (h : ∀ y, (a y).left = (v y).proj)
    {y₀ : M} (ha : ContMDiffAt L J n a y₀)
    (hv : ContMDiffAt L (I.prod 𝓘(𝕜, (Fin m → 𝕜) →L[𝕜] F)) n v y₀)
    (ht : ContMDiffAt J I n (Quiver.Total.right : Quiver.Total C → C) (a y₀)) :
    ContMDiffAt L (I.prod 𝓘(𝕜, (Fin m → 𝕜) →L[𝕜] F)) n
      (fun y ↦ (ρ.frameAction m).act (a y) (v y) (h y)) y₀ := by
  rw [FrameBundle.contMDiffAt_iff] at hv ⊢
  refine ⟨(ht.comp y₀ ha).congr_of_eventuallyEq
    (.of_forall fun y ↦ (ρ.frameAction m).p_act (a y) (v y) (h y)), fun w ↦ ?_⟩
  -- The action of `a y`, read in trivializations at `v y₀` and at the target of `a y₀`.
  have hψ : ContMDiffAt L 𝓘(𝕜, F →L[𝕜] F) n (fun y ↦ ContinuousLinearMap.inCoordinates F V F V
      (v y₀).proj (v y).proj (a y₀).right (a y).right
        (ρ.act (Quiver.homOfEq (a y).hom (h y) rfl))) y₀ := by
    simp only [inCoordinates_act_homOfEq, ← h y₀]
    exact (ρ.contMDiffAt_inCoordinates_act (a y₀)).comp y₀ ha
  simp only [totalSpaceMk_frameEquiv_frameAction_act]
  exact hψ.clm_apply_of_inCoordinates (hv.2 w) (ht.comp y₀ ha)

end Smooth

end Frames

/-! ### The frame action of an orbibundle over a Lie groupoid -/

section LieGroupoid

variable {E H E' H' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : C → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I] (ρ : Orbibundle J ∞ F V) (m : ℕ)

/-- **The frame action of an orbibundle over a Lie groupoid is smooth**: the action map
`(a, v) ↦ a • v` is smooth on the fibre product of the source map and the projection of the frame
bundle, with its manifold structure as an action domain. -/
theorem isLieGroupoidAction_frameAction :
    letI := ρ.frameAction m
    IsLieGroupoidAction I J (I.prod 𝓘(ℝ, (Fin m → ℝ) →L[ℝ] F))
      (proj : FrameBundle ℝ m F V → C) := by
  let := ρ.frameAction m
  have hp : ContMDiff (I.prod 𝓘(ℝ, (Fin m → ℝ) →L[ℝ] F)) I ∞ (proj : FrameBundle ℝ m F V → C) :=
    (Bundle.contMDiff_proj _).comp contMDiff_subtypeVal
  refine ⟨hp, ?_⟩
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have hι := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff
  intro q
  exact ρ.contMDiffAt_frameAction_act m (fun q ↦ q.property) (contMDiff_fst.comp hι q)
    (contMDiff_snd.comp hι q) (IsLieGroupoid.contMDiff_target I J C _)

end LieGroupoid

end Orbibundle

/-! ### Tangent frames of proper étale Lie groupoids -/

namespace IsProperEtaleGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsProperEtaleGroupoid I J C] (m : ℕ)

/-- **Stabilizers of tangent frames.** In a proper étale Lie groupoid, an arrow `g : x ⟶ x` fixes
a frame of the tangent space `T_x C`, for the frame action of the tangent orbibundle, exactly when
it is ineffective: it induces the identity germ of diffeomorphism near `x`. -/
theorem fiberMap_frameAction_tangent_eq_self_iff {x : C} (g : x ⟶ x)
    (v : {v : FrameBundle ℝ m E (TangentSpace I : C → Type _) // v.proj = x}) :
    letI := (Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))).frameAction m
    fiberMap g v = v ↔ (⟨x, x, g⟩ : Quiver.Total C) ∈ ineffectiveArrows C := by
  rw [Orbibundle.fiberMap_frameAction_eq_self_iff, tangent_act_eq_id_iff]

/-- **Effective presentations act freely on tangent frames.** If the only ineffective arrows of a
proper étale Lie groupoid are its identities, then the only arrows fixing a tangent frame are the
identities. -/
theorem fiberMap_frameAction_tangent_eq_self_iff_eq_id
    (hC : ineffectiveArrows C ⊆ Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C))
    {x : C} (g : x ⟶ x) (v : {v : FrameBundle ℝ m E (TangentSpace I : C → Type _) // v.proj = x}) :
    letI := (Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))).frameAction m
    fiberMap g v = v ↔ g = 𝟙 x := by
  let := (Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))).frameAction m
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fiberMap_id x v⟩
  obtain ⟨y, hy⟩ := hC ((fiberMap_frameAction_tangent_eq_self_iff m g v).1 h)
  obtain ⟨rfl, -, hg⟩ := Quiver.Total.mk.inj hy
  exact (eq_of_heq hg).symm

/-- **A proper étale Lie groupoid acts freely on its tangent frames exactly when it is
effective.** For frames modelled on `ℝᵐ` with `m` the dimension of the objects, every arrow fixing a
tangent frame is an identity exactly when every ineffective arrow is an identity. -/
theorem forall_eq_id_of_fiberMap_frameAction_tangent_eq_self_iff (hm : Module.finrank ℝ E = m) :
    letI := (Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))).frameAction m
    (∀ (x : C) (g : x ⟶ x) (v : {v : FrameBundle ℝ m E (TangentSpace I : C → Type _) //
        v.proj = x}), fiberMap g v = v → g = 𝟙 x) ↔
      ineffectiveArrows C ⊆ Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C) := by
  let := (Orbibundle.tangent I J C (isLocalDiffeomorph_source (I := I) (J := J))).frameAction m
  refine ⟨fun h a ha ↦ ?_, fun hC x g v ↦
    (fiberMap_frameAction_tangent_eq_self_iff_eq_id m hC g v).1⟩
  obtain ⟨x, y, g⟩ := a
  obtain rfl : x = y := left_eq_right_of_mem_ineffectiveArrows ha
  -- A frame of `T_x C ≃ E` exists since `E` has dimension `m`.
  let f : (Fin m → ℝ) ≃L[ℝ] TangentSpace I x :=
    .ofFinrankEq ((Module.finrank_fin_fun ℝ).trans hm.symm)
  obtain rfl := h x g ⟨FrameBundle.mk x f, rfl⟩
    ((fiberMap_frameAction_tangent_eq_self_iff m g _).2 ha)
  exact ⟨x, rfl⟩

end IsProperEtaleGroupoid

/-! ### The effective reduction acts freely on tangent frames -/

namespace EffectiveQuotient

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {C : Type*} [Groupoid C] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsProperEtaleGroupoid I J C] (m : ℕ)

/-- **The effective reduction acts freely on tangent frames.** The effective quotient of a proper
étale Lie groupoid, itself a proper étale Lie groupoid by
`TauCeti.IsProperEtaleGroupoid.effectiveQuotient`, acts on the frames of the tangent spaces of its
objects through its tangent orbibundle, and an arrow fixing a frame is an identity. -/
theorem fiberMap_frameAction_tangent_eq_self_iff_eq_id :
    haveI := IsLieGroupoid.isTopologicalGroupoid I J C
    letI := chartedSpaceArrows (H := H)
      (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := C)).isLocalHomeomorph
    haveI := isManifold_arrows (I := I) (n := ∞)
      (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := C)).isLocalHomeomorph
    haveI := IsProperEtaleGroupoid.effectiveQuotient (I := I) (J := J) (C := C)
    letI := (Orbibundle.tangent I I (EffectiveQuotient C)
      (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := I))).frameAction m
    ∀ {x : EffectiveQuotient C} (g : x ⟶ x)
      (v : {v : FrameBundle ℝ m E (TangentSpace I : EffectiveQuotient C → Type _) // v.proj = x}),
      fiberMap g v = v ↔ g = 𝟙 x := by
  have := IsLieGroupoid.isTopologicalGroupoid I J C
  have hs := IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := C)
  let := chartedSpaceArrows (H := H) hs.isLocalHomeomorph
  have := isManifold_arrows (I := I) (n := ∞) hs.isLocalHomeomorph
  have := IsProperEtaleGroupoid.effectiveQuotient (I := I) (J := J) (C := C)
  intro x g v
  exact IsProperEtaleGroupoid.fiberMap_frameAction_tangent_eq_self_iff_eq_id m
    (ineffectiveArrows_eq_range_unit hs.isLocalHomeomorph).le g v

end EffectiveQuotient

end TauCeti
