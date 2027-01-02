/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.Category.Orbibundle.Principal.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Submersion
public import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Invariant connections on principal orbibundles

Let `P` be a principal orbibundle with structure group `G` over a category `C` whose source and
target maps `s` and `t` are smooth on the manifold of total arrows. The pairs `(a, p)` of an arrow
and a point of `P` over its source form the total space of the pullback `s^* P`, a manifold with two
smooth maps to the total space of `P`: the map `(a, p) ↦ p`
(`TauCeti.PrincipalOrbibundle.sourceLift`) and the action `(a, p) ↦ a • p`
(`TauCeti.PrincipalOrbibundle.actLift`). A form on the total space of `P` is **invariant** when its
pullbacks along these maps agree (`TauCeti.PrincipalOrbibundle.invariantForms`). This is the
condition `s^* φ = t^* φ` for the action groupoid on the total space, and it needs no slices or
local sections of the arrows. Over a Lie groupoid these are the forms invariant under the smooth
action on the total space, `TauCeti.IsLieGroupoidAction.invariantForms`
(`TauCeti.PrincipalOrbibundle.mem_isLieGroupoidAction_invariantForms_iff`), so over a proper étale
Lie groupoid `TauCeti.IsPrincipalOrbibundle.exists_isConnectionForm_mem_invariantForms` provides
invariant connections.

**Descent.** A form on the objects is invariant, `s^* φ = t^* φ`, exactly when its pullback to the
total space of `P` is invariant
(`TauCeti.PrincipalOrbibundle.mpullback_proj_mem_invariantForms_iff`), because the projection of
`s^* P` onto the arrows is a surjective submersion. So the forms on the objects obtained by descent
from invariant forms on the total space are forms on the orbifold.

**Characteristic forms.** An **invariant connection** is a connection form on `P` which is an
invariant form. Its curvature is invariant, and by descent so are its Chern–Weil forms
(`TauCeti.PrincipalOrbibundle.chernWeilForm_mem_invariantForms`) and its central curvature forms
`⟨L, F_A⟩` for the `Ad`-invariant linear maps `L`
(`TauCeti.PrincipalOrbibundle.curvaturePairing_mem_invariantForms`). For two invariant connections
the forms `⟨L, F_A⟩` and `⟨L, F_A'⟩` differ by the exterior derivative of the invariant one-form
`⟨L, A - A'⟩`, so they have the same class in the cohomology of the complex of invariant forms
(`TauCeti.PrincipalOrbibundle.cohomology_mk_curvaturePairing_eq`). For a torus every `L` is
`Ad`-invariant, and these are the real characteristic classes of degree two of a principal torus
bundle over an orbifold.

## Main definitions

* `TauCeti.PrincipalOrbibundle.sourceLift`, `TauCeti.PrincipalOrbibundle.actLift`: the maps
  `(a, p) ↦ p` and `(a, p) ↦ a • p` from the total space of `s^* P`.
* `TauCeti.PrincipalOrbibundle.invariantForms`: the invariant forms on the total space.

## Main results

* `TauCeti.PrincipalOrbibundle.mpullback_proj_mem_invariantForms_iff`: invariance on the objects is
  invariance on the total space.
* `TauCeti.PrincipalOrbibundle.mpullback_mem_invariantForms`: pullbacks along invariant maps are
  invariant.
* `TauCeti.PrincipalOrbibundle.mem_isLieGroupoidAction_invariantForms_iff`: over a Lie groupoid,
  these are the invariant forms of the action on the total space.
* `TauCeti.PrincipalOrbibundle.chernWeilForm_mem_invariantForms`: the Chern–Weil forms of an
  invariant connection are invariant.
* `TauCeti.PrincipalOrbibundle.cohomology_mk_curvaturePairing_eq`: the central curvature class does
  not depend on the invariant connection.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (orbifold bundles, connections and
  Chern–Weil forms as invariant objects on a presenting groupoid).
* J. L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus University,
  2003, Chapter 9.
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite TauCeti.PrincipalBundle
open scoped Manifold ContDiff

namespace TauCeti

namespace Quiver

variable {E H A K C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace K]
  [_root_.Quiver C] [TopologicalSpace C] [TopologicalSpace (_root_.Quiver.Total C)]
  [ChartedSpace H C] [ChartedSpace K (_root_.Quiver.Total C)]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ A K}
  (hs : ContMDiff J I ∞ (_root_.Quiver.Total.left : _root_.Quiver.Total C → C))

/-- The source map of the total arrows, as a smooth map. -/
-- Exposed so that the fibre over an arrow `a` of a bundle pulled back along this map is the fibre
-- over `a.left`.
@[expose] def sourceMap : C^∞⟮J, _root_.Quiver.Total C; I, C⟯ :=
  ⟨_root_.Quiver.Total.left, hs⟩

/-- The smooth source map sends an arrow to its source. -/
@[simp]
theorem sourceMap_apply (a : _root_.Quiver.Total C) : sourceMap hs a = a.left :=
  (rfl)

end Quiver

open TauCeti.Quiver (sourceMap)

variable {E H A K EG HG : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace K] {J : ModelWithCorners ℝ A K}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {C : Type*} [Category C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : C → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)]

namespace PrincipalOrbibundle

/-! ### The source and action maps on the bundle over the arrows -/

section Lift

variable [∀ x, Nonempty (P x)] (ρ : PrincipalOrbibundle J IG ∞ G P)
  (hs : ContMDiff J I ∞ (Quiver.Total.left : Quiver.Total C → C))
  (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))

variable (G P) in
/-- The pairs `(a, p)` of an arrow and a point of `P` over its source form the total space of the
pullback `s^* P` along the source map. This is the map `(a, p) ↦ p` to the total space of `P`. -/
def sourceLift (z : ManifoldTotalSpace G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)) :
    ManifoldTotalSpace G P :=
  ManifoldTotalSpace.homeomorph G P (Pullback.lift (sourceMap hs)
    ((ManifoldTotalSpace.homeomorph G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)).symm z))

/-- The map `(a, p) ↦ a • p` from the total space of `s^* P`, the pairs of an arrow and a point of
`P` over its source, to the total space of `P`. -/
def actLift (z : ManifoldTotalSpace G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)) :
    ManifoldTotalSpace G P :=
  let q :=
    (ManifoldTotalSpace.homeomorph G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)).symm z
  ManifoldTotalSpace.homeomorph G P ⟨q.proj.right, ρ.act q.proj.hom q.snd⟩

omit [Group G] [TopologicalSpace G] [∀ x, TopologicalSpace (P x)] [FiberBundle G P]
  [∀ x, MulAction Gᵐᵒᵖ (P x)] [∀ x, Nonempty (P x)] in
/-- The point `p` of the fibre over the source of `a`, paired with `a`, is sent to `p`. -/
@[simp]
theorem sourceLift_homeomorph
    (q : TotalSpace G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)) :
    sourceLift G P hs (ManifoldTotalSpace.homeomorph G
      ((sourceMap hs : Quiver.Total C → C) *ᵖ P) q) =
        ManifoldTotalSpace.homeomorph G P ⟨q.proj.left, q.snd⟩ :=
  congrArg (fun q ↦ ManifoldTotalSpace.homeomorph G P (Pullback.lift (sourceMap hs) q))
    (Homeomorph.symm_apply_apply _ _)

omit [∀ x, Nonempty (P x)] in
/-- The point `p` of the fibre over the source of `a`, paired with `a`, is sent to `a • p`. -/
@[simp]
theorem actLift_homeomorph
    (q : TotalSpace G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)) :
    ρ.actLift hs (ManifoldTotalSpace.homeomorph G
      ((sourceMap hs : Quiver.Total C → C) *ᵖ P) q) =
        ManifoldTotalSpace.homeomorph G P ⟨q.proj.right, ρ.act q.proj.hom q.snd⟩ :=
  congrArg (fun q : TotalSpace G ((sourceMap hs : Quiver.Total C → C) *ᵖ P) ↦
    ManifoldTotalSpace.homeomorph G P ⟨q.proj.right, ρ.act q.proj.hom q.snd⟩)
      (Homeomorph.symm_apply_apply _ _)

omit [Group G] [TopologicalSpace G] [∀ x, TopologicalSpace (P x)] [FiberBundle G P]
  [∀ x, MulAction Gᵐᵒᵖ (P x)] [∀ x, Nonempty (P x)] in
/-- The map `(a, p) ↦ p` lies over the source map of the arrows. -/
@[simp]
theorem proj_sourceLift
    (z : ManifoldTotalSpace G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)) :
    ManifoldTotalSpace.proj G P (sourceLift G P hs z) = (ManifoldTotalSpace.proj G _ z).left :=
  ManifoldTotalSpace.proj_homeomorph G _ _

omit [∀ x, Nonempty (P x)] in
/-- The map `(a, p) ↦ a • p` lies over the target map of the arrows. -/
@[simp]
theorem proj_actLift
    (z : ManifoldTotalSpace G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)) :
    ManifoldTotalSpace.proj G P (ρ.actLift hs z) = (ManifoldTotalSpace.proj G _ z).right :=
  ManifoldTotalSpace.proj_homeomorph G _ _

omit [∀ x, Nonempty (P x)] in
/-- The map `(a, p) ↦ a • p` is the action of the arrows on the total space of `P`
(`TauCeti.PrincipalOrbibundle.toGroupoidAction`), applied to the arrow `a` and the point `p`. -/
theorem actLift_eq_act
    (z : ManifoldTotalSpace G ((sourceMap hs : Quiver.Total C → C) *ᵖ P)) :
    ρ.actLift hs z = ρ.toGroupoidAction.act (ManifoldTotalSpace.proj G _ z)
      (sourceLift G P hs z) (proj_sourceLift hs z).symm := by
  obtain ⟨⟨a, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G
    ((sourceMap hs : Quiver.Total C → C) *ᵖ P)).surjective z
  simp only [actLift_homeomorph, sourceLift_homeomorph, ManifoldTotalSpace.proj_homeomorph]
  exact (ρ.toGroupoidAction_act_homeomorph a p).symm

variable (G P) in
omit [Group G] [∀ x, MulAction Gᵐᵒᵖ (P x)] in
/-- The map `(a, p) ↦ p` is smooth. -/
theorem contMDiff_sourceLift : ContMDiff (J.prod IG) (I.prod IG) ∞ (sourceLift G P hs) :=
  ManifoldTotalSpace.contMDiff_pullbackLift ∞ IG (sourceMap hs) hs

include ht in
/-- The map `(a, p) ↦ a • p` is smooth. -/
theorem contMDiff_actLift [LieGroup IG ∞ G] :
    ContMDiff (J.prod IG) (I.prod IG) ∞ (ρ.actLift hs) :=
  ContMDiff.congr (fun z ↦ ρ.contMDiffAt_toGroupoidAction_act
    (fun z ↦ (proj_sourceLift hs z).symm) (ManifoldTotalSpace.contMDiff_proj ∞ G _ J IG z)
    (contMDiff_sourceLift G P hs z) (ht _)) (ρ.actLift_eq_act hs)

end Lift

/-! ### Invariant forms on the total space -/

section InvariantForms

variable [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P I IG] (ρ : PrincipalOrbibundle J IG ∞ G P)
  (hs : ContMDiff J I ∞ (Quiver.Total.left : Quiver.Total C → C))
  (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ)

/-- The **invariant forms** on the total space of `P` for the action `ρ` of the arrows: the forms
`φ` whose pullbacks along `(a, p) ↦ p` and `(a, p) ↦ a • p`, from the manifold of pairs of an arrow
and a point of `P` over its source, agree. They are defined whether or not `P` is a principal
bundle, that is without `TauCeti.PrincipalBundle G P`. -/
def invariantForms : Submodule ℝ (SmoothForm (I.prod IG) (ManifoldTotalSpace G P) V k) :=
  haveI (x : C) := nonempty_fiber_of_nonempty G P x
  SmoothForm.mpullbackEqLocus (contMDiff_sourceLift G P hs) (ρ.contMDiff_actLift hs ht) V k

variable {V k ρ hs ht}

/-- Invariance is equality of the pullbacks along the source map and the action map. -/
@[simp]
theorem mem_invariantForms_iff {φ : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) V k} :
    φ ∈ ρ.invariantForms hs ht V k ↔
      haveI (x : C) := nonempty_fiber_of_nonempty G P x
      SmoothForm.mpullback _ (contMDiff_sourceLift G P hs) φ =
        SmoothForm.mpullback _ (ρ.contMDiff_actLift hs ht) φ :=
  haveI (x : C) := nonempty_fiber_of_nonempty G P x
  SmoothForm.mem_mpullbackEqLocus_iff

/-- The exterior derivative of an invariant form is invariant. -/
theorem mextDerivₗ_mem_invariantForms
    {φ : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) V k}
    (hφ : φ ∈ ρ.invariantForms hs ht V k) :
    mextDerivₗ (I.prod IG) k φ ∈ ρ.invariantForms hs ht V (k + 1) :=
  haveI (x : C) := nonempty_fiber_of_nonempty G P x
  SmoothForm.mextDerivₗ_mem_mpullbackEqLocus hφ

/-- A continuous linear map of the coefficients preserves invariance. -/
theorem mapCoeff_mem_invariantForms {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {φ : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) V k}
    (hφ : φ ∈ ρ.invariantForms hs ht V k) :
    SmoothForm.mapCoeff L φ ∈ ρ.invariantForms hs ht W k :=
  haveI (x : C) := nonempty_fiber_of_nonempty G P x
  SmoothForm.mapCoeff_mem_mpullbackEqLocus L hφ

/-- Wedge products, with any continuous bilinear coefficient pairing, preserve invariance. -/
theorem wedgeWith_mem_invariantForms {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] (μ : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {l : ℕ}
    {φ : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) V₁ k}
    {η : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) V₂ l}
    (hφ : φ ∈ ρ.invariantForms hs ht V₁ k) (hη : η ∈ ρ.invariantForms hs ht V₂ l) :
    SmoothForm.wedgeWith μ φ η ∈ ρ.invariantForms hs ht V₃ (k + l) :=
  haveI (x : C) := nonempty_fiber_of_nonempty G P x
  SmoothForm.wedgeWith_mem_mpullbackEqLocus μ hφ hη

/-- **Invariance along smooth families.** If the arrows `a y` and the points `p y` of the fibres
over their sources depend smoothly on `y`, an invariant form has the same pullbacks along
`y ↦ p y` and `y ↦ a y • p y`. -/
theorem mpullback_eq_mpullback_act_of_mem_invariantForms {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {L : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold L ∞ M]
    {φ : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) V k}
    (hφ : φ ∈ ρ.invariantForms hs ht V k) {a : M → Quiver.Total C} {p : ∀ y, P (a y).left}
    (ha : ContMDiff L J ∞ a) (hp : ContMDiff L (I.prod IG) ∞
      fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨(a y).left, p y⟩) :
    SmoothForm.mpullback _ hp φ =
      SmoothForm.mpullback (fun y ↦ ManifoldTotalSpace.homeomorph G P
        ⟨(a y).right, ρ.act (a y).hom (p y)⟩)
        (fun y ↦ ρ.contMDiffAt_homeomorph_act (ha y) (hp y) (ht _)) φ := by
  have (x : C) := nonempty_fiber_of_nonempty G P x
  have hq : ContMDiff L (J.prod IG) ∞ fun y ↦ ManifoldTotalSpace.homeomorph G
      ((sourceMap hs : Quiver.Total C → C) *ᵖ P) ⟨a y, p y⟩ :=
    (ManifoldTotalSpace.contMDiff_pullback_iff (sourceMap hs) hs).2 ⟨ha, hp⟩
  have h := congrArg (SmoothForm.mpullback _ hq) (mem_invariantForms_iff.1 hφ)
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback] at h
  exact (SmoothForm.mpullback_congr _ _ (funext fun y ↦ (sourceLift_homeomorph hs _).symm) φ
    ).trans (h.trans (SmoothForm.mpullback_congr _ _
      (funext fun y ↦ ρ.actLift_homeomorph hs _) φ))

/-- **Forms pulled back along invariant maps are invariant.** If `f` is a smooth map on the total
space with `f (a • p) = f p` for every arrow `a` and every point `p` over its source, then `f^* α`
is invariant for every form `α`. -/
theorem mpullback_mem_invariantForms {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {L : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold L ∞ M] {f : ManifoldTotalSpace G P → M} (hf : ContMDiff (I.prod IG) L ∞ f)
    (hfa : ∀ {x y : C} (a : x ⟶ y) (p : P x), f (ManifoldTotalSpace.homeomorph G P ⟨y, ρ.act a p⟩) =
      f (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩)) (α : SmoothForm L M V k) :
    SmoothForm.mpullback f hf α ∈ ρ.invariantForms hs ht V k := by
  have (x : C) := nonempty_fiber_of_nonempty G P x
  rw [mem_invariantForms_iff, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  refine SmoothForm.mpullback_congr _ _ (funext fun z ↦ ?_) α
  obtain ⟨⟨a, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G
    ((sourceMap hs : Quiver.Total C → C) *ᵖ P)).surjective z
  rw [Function.comp_apply, Function.comp_apply, sourceLift_homeomorph, actLift_homeomorph]
  exact (hfa a.hom p).symm

/-- **Invariant forms on the base and on the total space.** A form on the objects is invariant
exactly when its pullback to the total space of a principal orbibundle is invariant. So a form on
the objects to which an invariant form descends is invariant. -/
-- Of higher priority than `mem_invariantForms_iff`, so that invariance of a pulled back form is
-- reduced to invariance on the objects rather than unfolded on the bundle over the arrows.
@[simp high]
theorem mpullback_proj_mem_invariantForms_iff {φ : SmoothForm I C V k} :
    SmoothForm.mpullback (ManifoldTotalSpace.proj G P)
        (ManifoldTotalSpace.contMDiff_proj ∞ G P I IG) φ ∈ ρ.invariantForms hs ht V k ↔
      φ ∈ Quiver.invariantForms I J hs ht V k := by
  have (x : C) := nonempty_fiber_of_nonempty G P x
  have hp := ManifoldTotalSpace.contMDiff_proj ∞ G
    ((sourceMap hs : Quiver.Total C → C) *ᵖ P) J IG
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ G
    ((sourceMap hs : Quiver.Total C → C) *ᵖ P) J IG
  -- Both maps to the total space of `P` lie over the source and target maps of the arrows.
  have hl : ManifoldTotalSpace.proj G P ∘ sourceLift G P hs = Quiver.Total.left ∘
      ManifoldTotalSpace.proj G ((sourceMap hs : Quiver.Total C → C) *ᵖ P) :=
    funext (proj_sourceLift hs)
  have hr : ManifoldTotalSpace.proj G P ∘ ρ.actLift hs = Quiver.Total.right ∘
      ManifoldTotalSpace.proj G ((sourceMap hs : Quiver.Total C → C) *ᵖ P) :=
    funext (ρ.proj_actLift hs)
  rw [mem_invariantForms_iff, Quiver.mem_invariantForms_iff,
    SmoothForm.mpullback_mpullback_of_comp_eq _ _ hp hs hl,
    SmoothForm.mpullback_mpullback_of_comp_eq _ _ hp ht hr]
  -- The projection of `s^* P` onto the arrows is a surjective submersion.
  exact (SmoothForm.mpullback_injective_of_surjective hp
    (ManifoldTotalSpace.proj_surjective G _) (hsub.surjective_mfderiv (by simp))).eq_iff

end InvariantForms

section LieGroupoid

variable [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ A] [J.Boundaryless]
  [FiniteDimensional ℝ EG] [IG.Boundaryless] [IsGroupoid C] [IsManifold I ∞ C]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P I IG] (ρ : PrincipalOrbibundle J IG ∞ G P)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **Invariant forms over a Lie groupoid.** Over a Lie groupoid, the invariant forms on the total
space of a principal orbibundle are the forms invariant under the smooth action of the arrows on the
total space. -/
theorem mem_isLieGroupoidAction_invariantForms_iff
    {φ : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) V k} :
    letI := ρ.toGroupoidAction
    haveI := ρ.isLieGroupoidAction_toGroupoidAction (I := I)
    φ ∈ IsLieGroupoidAction.invariantForms I J (I.prod IG) (ManifoldTotalSpace.proj G P) V k ↔
      φ ∈ ρ.invariantForms (IsLieGroupoid.contMDiff_source I J C)
        (IsLieGroupoid.contMDiff_target I J C) V k := by
  let := ρ.toGroupoidAction
  have := ρ.isLieGroupoidAction_toGroupoidAction (I := I)
  have (x : C) := nonempty_fiber_of_nonempty G P x
  have hs := IsLieGroupoid.contMDiff_source I J C
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- The pairs of an arrow and a point of `s^* P` are a smooth family of arrows and points.
    rw [mem_invariantForms_iff, Subtype.ext_iff, SmoothForm.coe_mpullback,
      SmoothForm.coe_mpullback, funext (ρ.actLift_eq_act hs)]
    exact (IsLieGroupoidAction.mpullback_act_eq_of_mem h
      (ManifoldTotalSpace.contMDiff_proj ∞ G _ J IG) (contMDiff_sourceLift G P hs)
      fun z ↦ (proj_sourceLift hs z).symm).symm
  · -- The action domain is a smooth family of arrows and points of the fibres over their sources.
    have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := I.prod IG)
      (p := ManifoldTotalSpace.proj G P)
    let := IsLieGroupoid.actionDomainChartedSpace I J hp
    have := IsLieGroupoid.isManifold_actionDomain I J hp
    have hι := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff
    choose p hpq using fun q : {q : Quiver.Total C × ManifoldTotalSpace G P //
      q.1.left = ManifoldTotalSpace.proj G P q.2} ↦
        ManifoldTotalSpace.exists_homeomorph_mk_eq q.property.symm
    have h' := congrArg Subtype.val (mpullback_eq_mpullback_act_of_mem_invariantForms h
      (a := fun q : {q : Quiver.Total C × ManifoldTotalSpace G P //
        q.1.left = ManifoldTotalSpace.proj G P q.2} ↦ q.val.1) (p := p) hι.fst
      (hι.snd.congr hpq))
    refine IsLieGroupoidAction.mem_invariantForms_iff.2 <|
      (congrArg (mpullback (F := V) _ _ · φ.val) (funext hpq)).symm.trans <|
        (SmoothForm.coe_mpullback _ _ _).symm.trans <| h'.trans <|
          (SmoothForm.coe_mpullback _ _ _).trans <|
            congrArg (mpullback (F := V) _ _ · φ.val) (funext fun q ↦ ?_)
    rw [← toGroupoidAction_act_homeomorph]
    exact GroupoidAction.act_congr rfl (hpq q) _ _

end LieGroupoid

/-! ### Invariant connections -/

section Connection

variable [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P I IG] {ρ : PrincipalOrbibundle J IG ∞ G P}
  {hs : ContMDiff J I ∞ (Quiver.Total.left : Quiver.Total C → C)}
  {ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  {A A' : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **The curvature of an invariant connection is invariant.** -/
theorem gaugeCurvature_mem_invariantForms (hinv : A ∈ ρ.invariantForms hs ht EG 1) :
    gaugeCurvature β A ∈ ρ.invariantForms hs ht EG 2 := by
  have (x : C) := nonempty_fiber_of_nonempty G P x
  rw [mem_invariantForms_iff] at hinv ⊢
  rw [mpullback_gaugeCurvature, mpullback_gaugeCurvature, hinv]

variable [PrincipalBundle G P] [I.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}

/-- **Chern–Weil forms of invariant connections are invariant.** For a connection form `A` on a
principal orbibundle which is invariant under the arrows, and an invariant polynomial `f` of degree
`k`, the Chern–Weil form `f(F_A ∧ ⋯ ∧ F_A)` on the objects satisfies `s^* φ = t^* φ`. It is closed
by `TauCeti.PrincipalBundle.IsConnectionForm.isClosed_chernWeilForm`. -/
theorem chernWeilForm_mem_invariantForms (hA : IsConnectionForm A)
    (hinv : A ∈ ρ.invariantForms hs ht EG 1) (f : Lie.invariantPolynomials IG G W k) :
    hA.chernWeilForm hβ f ∈ Quiver.invariantForms I J hs ht W (2 * k) := by
  have (x : C) := nonempty_fiber_of_nonempty G P x
  have hF := mem_invariantForms_iff.1 (gaugeCurvature_mem_invariantForms (β := β) hinv)
  rw [← mpullback_proj_mem_invariantForms_iff (ρ := ρ), hA.mpullback_proj_chernWeilForm,
    mem_invariantForms_iff, SmoothForm.mpullback_multilinearWedgePow,
    SmoothForm.mpullback_multilinearWedgePow, hF]

variable {L : EG →L[ℝ] W}
  {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}

/-- **Central curvature forms of invariant connections are invariant.** For an `Ad`-invariant linear
map `L` of the Lie algebra, such as any linear map when `G` is a torus, the two-form `⟨L, F_A⟩` on
the objects of an invariant connection form `A` satisfies `s^* φ = t^* φ`. -/
theorem curvaturePairing_mem_invariantForms (hA : IsConnectionForm A)
    (hinv : A ∈ ρ.invariantForms hs ht EG 1) :
    hA.curvaturePairing hβ hL ∈ Quiver.invariantForms I J hs ht W 2 := by
  rw [← mpullback_proj_mem_invariantForms_iff (ρ := ρ), hA.mpullback_proj_curvaturePairing]
  exact mapCoeff_mem_invariantForms L (gaugeCurvature_mem_invariantForms hinv)

omit [FiniteDimensional ℝ EG] in
/-- For two invariant connections `A`, `A'` and an `Ad`-invariant `L`, the descended pairing
`⟨L, A - A'⟩` is an invariant form on the objects. -/
theorem descendedPairing_sub_mem_invariantForms (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hinv : A ∈ ρ.invariantForms hs ht EG 1)
    (hinv' : A' ∈ ρ.invariantForms hs ht EG 1) :
    descendedPairing hL ⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩ ∈
      Quiver.invariantForms I J hs ht W 1 := by
  rw [← mpullback_proj_mem_invariantForms_iff (ρ := ρ), mpullback_proj_descendedPairing]
  exact mapCoeff_mem_invariantForms L (Submodule.sub_mem _ hinv hinv')

end Connection

/-! ### The central curvature class -/

section Class

variable [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P I IG] [PrincipalBundle G P] [I.Boundaryless] [IG.Boundaryless]
  [FiniteDimensional ℝ EG] {ρ : PrincipalOrbibundle J IG ∞ G P}
  {hs : ContMDiff J I ∞ (Quiver.Total.left : Quiver.Total C → C)}
  {ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C)}
  {A A' : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}
  {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆} {L : EG →L[ℝ] ℝ}
  {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}

/-- The real central curvature form of an invariant connection is a closed form of the subcomplex
of invariant forms, so it has a class in its cohomology. -/
theorem curvaturePairing_mem_closedForms (hA : IsConnectionForm A)
    (hinv : A ∈ ρ.invariantForms hs ht EG 1) :
    hA.curvaturePairing hβ hL ∈ (Quiver.invariantSubcomplex I J hs ht).closedForms 2 :=
  DeRhamSubcomplex.mem_closedForms.2 ⟨Quiver.invariantSubcomplex_forms.ge
    (curvaturePairing_mem_invariantForms hA hinv),
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hA.isClosed_curvaturePairing⟩

/-- **The central curvature class of a principal orbibundle does not depend on the invariant
connection.** The central curvature forms of two invariant connections differ by the exterior
derivative of an invariant form, so they have the same class in the cohomology of invariant forms,
which for a proper étale groupoid is the de Rham cohomology of the orbifold. -/
theorem cohomology_mk_curvaturePairing_eq (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hinv : A ∈ ρ.invariantForms hs ht EG 1) (hinv' : A' ∈ ρ.invariantForms hs ht EG 1) :
    DeRhamSubcomplex.cohomology.mk (Quiver.invariantSubcomplex I J hs ht) 2
        ⟨hA.curvaturePairing hβ hL, curvaturePairing_mem_closedForms hA hinv⟩ =
      DeRhamSubcomplex.cohomology.mk (Quiver.invariantSubcomplex I J hs ht) 2
        ⟨hA'.curvaturePairing hβ hL, curvaturePairing_mem_closedForms hA' hinv'⟩ :=
  DeRhamSubcomplex.cohomology.mk_eq_mk_of_eq_add_mextDerivₗ
    (Quiver.invariantSubcomplex_forms.ge
      (descendedPairing_sub_mem_invariantForms (hL := hL) hA hA' hinv hinv'))
    (hA.curvaturePairing_eq_add_mextDerivₗ hA')

end Class

end PrincipalOrbibundle

end TauCeti
