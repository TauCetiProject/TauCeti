/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.GroupAction.GermKernel

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# The tangent representation of an isotropy group

Let a group `G` act on a manifold `M`, and let `x : M`. If every element of the stabilizer of `x`
acts by a map differentiable at `x`, the chain rule makes `g ↦ mfderiv I I (g • ·) x` a continuous
representation `TauCeti.tangentRepresentation` of the stabilizer on the tangent space `T_x M`.
Moving `x` along its orbit by `h` conjugates this representation: the derivative of `h • ·` at `x`
intertwines it with the tangent representation at `h • x`, along Mathlib's conjugation isomorphism
`MulAction.stabilizerEquivStabilizer` of the two stabilizers. When `G` is a manifold acting by a
`C¹` map `G × M → M`, the tangent representation is continuous in the group element. When the
action is smooth, it is smooth for every smooth structure on the stabilizer whose inclusion into
`G` is smooth, such as the structure of an embedded Lie subgroup given by the closed-subgroup
theorem.

For a finite stabilizer acting by `C¹` maps on a manifold without boundary over `ℝ` or `ℂ`,
Bochner linearization identifies this representation with the linear action in an equivariant
chart. Hence an element of the stabilizer has derivative the identity at `x` exactly when it acts
as the identity near `x`: the kernel of the tangent representation is the germ kernel at `x`, the
ineffective part of the isotropy. No faithfulness is assumed, and elements acting trivially are
retained as elements of the stabilizer. On a connected Hausdorff manifold the identity principle
for finite-order actions upgrades this to the elements acting trivially on all of `M`. So for an
effective action the tangent representation is faithful: an element fixing a point and a frame
there is the identity. This is the freeness of the action on frames used to present an effective
orbifold as a quotient of its frame bundle by an orthogonal group.

## Main definitions

* `TauCeti.tangentRepresentation`: the representation of the stabilizer of `x` on `T_x M` by
  derivatives at `x`.
* `TauCeti.tangentAut`: the tangent representation as a homomorphism to the linear automorphisms
  of `T_x M`.
* `TauCeti.tangentRepresentationOfMemFixedPoints`: at a point fixed by the whole group, the
  representation of the whole group on `T_x M`.

## Main results

* `TauCeti.mem_invariants_tangentRepresentation_iff`: the invariant vectors are the tangent vectors
  fixed by the differential of every element of the stabilizer.
* `TauCeti.mem_invariants_tangentRepresentation_iff_of_mem_fixedPoints`: at a point fixed by the
  whole group, they are the tangent vectors fixed by the differential of every group element.
* `TauCeti.mfderiv_smul_comp_tangentRepresentation`: the tangent representations at `x` and
  `h • x` are intertwined by the derivative of `h • ·`.
* `TauCeti.continuous_tangentRepresentation`: for a jointly `C¹` action of a manifold group, the
  tangent representation is continuous.
* `TauCeti.contMDiff_tangentRepresentation`: for a smooth action of a Lie group, the tangent
  representation is smooth for every smooth structure on the stabilizer whose inclusion into the
  group is smooth.
* `TauCeti.tangentRepresentation_eq_one_iff`, `TauCeti.ker_tangentRepresentation`: the kernel of
  the tangent representation of a finite stabilizer acting by `C¹` maps is the germ kernel.
* `TauCeti.tangentRepresentation_eq_one_iff_forall_smul_eq`: on a connected Hausdorff manifold, an
  element of a finite stabilizer has derivative the identity at `x` exactly when it acts trivially.
* `TauCeti.injective_tangentRepresentation`: for a faithful action on a connected Hausdorff
  manifold, the tangent representation of a finite stabilizer is injective.

## References

* S. Bochner, *Compact groups of differentiable transformations*, Ann. of Math. (2) 46 (1945),
  372–381.
* I. Moerdijk and D. A. Pronk, *Orbifolds, sheaves and groupoids*, K-Theory 12 (1997), 3–21, for
  the frame bundle of an effective orbifold and the freeness of the action on frames.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Ch. 1, for the linear isotropy action and the
  ineffective kernel.
-/

public section

open MulAction TauCeti.MulAction Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

section Defs

variable {𝕜 E H M G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [Group G] [MulAction G M] {x : M}

/-- The tangent representation of the stabilizer of `x` on `T_x M`: an element `g` of the
stabilizer acts by the derivative of `g • ·` at `x`, which maps `T_x M` to `T_{g • x} M = T_x M`.
Multiplicativity is the chain rule at the fixed point `x`. -/
noncomputable def tangentRepresentation
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x) :
    ContRepresentation 𝕜 (stabilizer G x) (TangentSpace I x) :=
  .ofMonoidHom
    { toFun g := mfderiv I I (fun y : M ↦ (g : G) • y) x
      map_one' := by
        have h1 : (fun y : M ↦ ((1 : stabilizer G x) : G) • y) = id := funext fun y ↦ by simp
        rw [h1, mfderiv_id, ContinuousLinearMap.one_def]
      map_mul' g h := by
        have hgh : (fun y : M ↦ ((g * h : stabilizer G x) : G) • y) =
            (fun y : M ↦ (g : G) • y) ∘ fun y : M ↦ (h : G) • y := by
          ext y
          simp [mul_smul]
        rw [hgh]
        exact mfderiv_comp_of_apply_eq_self (hd g g.property) (hd h h.property) h.property }

@[simp]
theorem tangentRepresentation_apply
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    (g : stabilizer G x) :
    tangentRepresentation hd g = mfderiv I I (fun y : M ↦ (g : G) • y) x :=
  (rfl)

/-- The tangent representation of the stabilizer of `x`, as a homomorphism to the group of linear
automorphisms of `T_x M`. -/
noncomputable def tangentAut
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x) :
    stabilizer G x →* TangentSpace I x ≃ₗ[𝕜] TangentSpace I x :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv 𝕜 (TangentSpace I x)).toMonoidHom.comp
    (tangentRepresentation hd).toRepresentation.asGroupHom

@[simp]
theorem tangentAut_apply
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    (g : stabilizer G x) (v : TangentSpace I x) :
    tangentAut hd g v = tangentRepresentation hd g v :=
  (rfl)

@[simp]
theorem tangentAut_symm_apply
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    (g : stabilizer G x) (v : TangentSpace I x) :
    (tangentAut hd g).symm v = tangentRepresentation hd g⁻¹ v :=
  (rfl)

/-- The invariant vectors of the tangent representation at `x` are the tangent vectors fixed by
the differential at `x` of every element of the stabilizer of `x`. -/
theorem mem_invariants_tangentRepresentation_iff
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    {v : TangentSpace I x} :
    v ∈ (tangentRepresentation hd).toRepresentation.invariants ↔
      ∀ g ∈ stabilizer G x, mfderiv I I (fun y : M ↦ g • y) x v = v := by
  simp only [Representation.mem_invariants, ContRepresentation.toRepresentation_apply,
    tangentRepresentation_apply, Subtype.forall]
  -- The two sides compare `d(g • ·)_x v` with `v` in the tangent spaces at `x` and at `g • x`.
  rfl

/-- At a point fixed by the whole group, the invariant vectors of the tangent representation are
the tangent vectors fixed by the differential of every group element. -/
theorem mem_invariants_tangentRepresentation_iff_of_mem_fixedPoints
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    (hx : x ∈ fixedPoints G M) {v : TangentSpace I x} :
    v ∈ (tangentRepresentation hd).toRepresentation.invariants ↔
      ∀ g : G, mfderiv I I (fun y : M ↦ g • y) x v = v := by
  rw [mem_invariants_tangentRepresentation_iff]
  exact ⟨fun h g ↦ h g (hx g), fun h g _ ↦ h g⟩

/-- The tangent representation of the whole group `G` on `T_x M` at a point `x` fixed by `G`,
whose stabilizer is all of `G`: `g` acts by the derivative of `g • ·` at `x`. -/
noncomputable def tangentRepresentationOfMemFixedPoints (hx : x ∈ fixedPoints G M)
    (hd : ∀ g : G, MDifferentiableAt I I (fun y : M ↦ g • y) x) :
    Representation 𝕜 G (TangentSpace I x) :=
  (tangentRepresentation fun g _ ↦ hd g).toRepresentation.comp
    ((MonoidHom.id G).codRestrict (stabilizer G x) hx)

@[simp]
theorem tangentRepresentationOfMemFixedPoints_apply (hx : x ∈ fixedPoints G M)
    (hd : ∀ g : G, MDifferentiableAt I I (fun y : M ↦ g • y) x) (g : G) (v : TangentSpace I x) :
    tangentRepresentationOfMemFixedPoints hx hd g v = mfderiv I I (fun y : M ↦ g • y) x v :=
  (rfl)

/-- **Conjugation of tangent representations along an orbit.** The derivative at `x` of the action
of `h` intertwines the tangent representation at `x` with the tangent representation at `h • x`,
along the conjugation isomorphism `g ↦ h * g * h⁻¹` between the stabilizers. -/
theorem mfderiv_smul_comp_tangentRepresentation {h : G}
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    (hd' : ∀ g ∈ stabilizer G (h • x), MDifferentiableAt I I (fun y : M ↦ g • y) (h • x))
    (hh : MDifferentiableAt I I (fun y : M ↦ h • y) x) (g : stabilizer G x) :
    (mfderiv I I (fun y : M ↦ h • y) x).comp (tangentRepresentation hd g) =
      (tangentRepresentation hd' (stabilizerEquivStabilizer rfl g)).comp
        (mfderiv I I (fun y : M ↦ h • y) x) := by
  let g' := stabilizerEquivStabilizer (rfl : h • x = h • x) g
  have hcomm : (fun y : M ↦ h • y) ∘ (fun y : M ↦ (g : G) • y) =
      (fun y : M ↦ (g' : G) • y) ∘ fun y : M ↦ h • y := by
    ext y
    simp [g', stabilizerEquivStabilizer_apply, mul_smul]
  have hl := mfderiv_comp_of_apply_eq_self hh (hd g g.property) g.property
  rw [hcomm, mfderiv_comp x (hd' g' g'.property) hh] at hl
  rw [tangentRepresentation_apply, tangentRepresentation_apply]
  exact hl.symm

end Defs

section Continuity

variable {𝕜 E H M F HG G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace HG] [TopologicalSpace G] [ChartedSpace HG G] [Group G] [MulAction G M] {x : M}

omit [TopologicalSpace G] in
/-- On the stabilizer of `x`, the differential of `g • ·` at `x`, read in the tangent coordinates
around any `g₀` of the stabilizer of the base points `x` and `g • x`, is the tangent
representation: both base points are `x`, so the coordinate changes are the identity. -/
theorem inTangentCoordinates_comp_subtypeVal_eq_tangentRepresentation
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    (g₀ : stabilizer G x) :
    inTangentCoordinates I I (fun _ : G ↦ x) (fun g : G ↦ g • x)
      (fun g : G ↦ mfderiv I I (fun y : M ↦ g • y) x) (g₀ : G) ∘ Subtype.val =
        (tangentRepresentation hd : stabilizer G x → _) :=
  funext fun g ↦ (Manifold.inTangentCoordinates_eq_self_of_eq (x₀ := (g₀ : G)) (x := g) _ _ _
    rfl (g.property.trans g₀.property.symm)).trans (tangentRepresentation_apply hd g).symm

/-- **Continuity of the tangent representation.** If a group `G`, modelled on `IG`, acts on `M`
by a map `G × M → M` that is jointly `C¹`, then the tangent representation of the stabilizer of
`x` is continuous for the subspace topology of the stabilizer. -/
theorem continuous_tangentRepresentation (IG : ModelWithCorners 𝕜 F HG) [IsManifold IG 1 G]
    [ContMDiffSMul IG I 1 G M]
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x) :
    Continuous (tangentRepresentation hd) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  -- The derivative of `g • ·` at `x`, read in the tangent coordinates of the base points `x`
  -- and `g • x`, is continuous in `g` at `g₀`.
  have hf : ContMDiffAt (IG.prod I) I 1 (Function.uncurry fun (g : G) (y : M) ↦ g • y)
      ((g₀ : G), x) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := I) (n := 1) (G := G) (M := M)).contMDiffAt
  have h := (ContMDiffAt.mfderiv (fun (g : G) (y : M) ↦ g • y) (fun _ ↦ x) hf
    (contMDiffAt_const (n := 0)) (by simp)).continuousAt
  rw [← inTangentCoordinates_comp_subtypeVal_eq_tangentRepresentation hd g₀]
  exact h.comp continuous_subtypeVal.continuousAt

end Continuity

section Smoothness

variable {𝕜 E H M F HG G FK HK : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace HG] [TopologicalSpace G] [ChartedSpace HG G] [Group G] [MulAction G M]
  {IG : ModelWithCorners 𝕜 F HG} [IsManifold IG ∞ G] [ContMDiffSMul IG I ∞ G M]
  [NormedAddCommGroup FK] [NormedSpace 𝕜 FK] [TopologicalSpace HK]
  {J : ModelWithCorners 𝕜 FK HK} {x : M} [ChartedSpace HK (stabilizer G x)]

/-- **Smoothness of the tangent representation.** If a group `G` acts smoothly on `M`, then for
every smooth structure on the stabilizer `G_x` whose inclusion into `G` is smooth, the tangent
representation `g ↦ dg_x` of `G_x` is a smooth map into the continuous linear endomorphisms of the
model space `E = T_x M`. -/
theorem contMDiff_tangentRepresentation
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I I (fun y : M ↦ g • y) x)
    (hsub : ContMDiff J IG ∞ (Subtype.val : stabilizer G x → G)) :
    ContMDiff J 𝓘(𝕜, E →L[𝕜] E) ∞
      -- `show` reads the endomorphisms of the tangent space `T_x M` as those of its model `E`.
      (fun g : stabilizer G x ↦ show E →L[𝕜] E from tangentRepresentation hd g) := by
  intro g₀
  -- The derivative of `g • ·` at `x`, read in the tangent coordinates of the base points `x` and
  -- `g • x`, is smooth in `g` at `g₀`.
  have hf : ContMDiffAt (IG.prod I) I ∞ (Function.uncurry fun (g : G) (y : M) ↦ g • y)
      ((g₀ : G), x) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := I) (n := ∞) (G := G) (M := M)).contMDiffAt
  have h := ContMDiffAt.mfderiv (fun (g : G) (y : M) ↦ g • y) (fun _ ↦ x) hf
    (contMDiffAt_const (n := ∞)) (by simp)
  -- On the stabilizer both base points are `x`, so the coordinate changes are the identity.
  rw [← inTangentCoordinates_comp_subtypeVal_eq_tangentRepresentation hd g₀]
  exact h.comp g₀ (hsub g₀)

end Smoothness

section Detection

variable {𝕜 E H M G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [Group G] [MulAction G M] [ContinuousConstSMul G M]
  {x : M} [Finite (stabilizer G x)]

omit [CompleteSpace E] in
/-- **The tangent representation detects the ineffective kernel.** Let the finite stabilizer of
`x` act by maps that are `C¹` at `x` on a manifold without boundary. An element of the stabilizer
has derivative the identity at `x` exactly when it acts as the identity near `x`, that is, lies in
the germ kernel at `x`. -/
theorem tangentRepresentation_eq_one_iff
    (hs : ∀ g ∈ stabilizer G x, ContMDiffAt I I 1 (fun y : M ↦ g • y) x) (g : stabilizer G x) :
    tangentRepresentation (fun g hg ↦ (hs g hg).mdifferentiableAt one_ne_zero) g = 1 ↔
      (g : G) ∈ germKernel G x := by
  let : Fintype (stabilizer G x) := Fintype.ofFinite _
  have : ContinuousConstSMul (stabilizer G x) M := ⟨fun g ↦ continuous_const_smul (g : G)⟩
  let : Invertible (Fintype.card (stabilizer G x) : 𝕜) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  -- The chart of `M` at `x`, as an open partial homeomorphism to `E`.
  let χ := (chartAt H x).transHomeomorph I.toHomeomorph
  have hxχ : x ∈ χ.source := mem_chart_source H x
  have hχ : ⇑χ = extChartAt I x := by
    ext
    simp [χ]
  have hχs : ⇑χ.symm = (extChartAt I x).symm := by
    ext
    simp [χ]
  let σ := tangentRepresentation (fun g hg ↦ (hs g hg).mdifferentiableAt one_ne_zero)
  -- In the chart `χ`, each element of the stabilizer has strict derivative its image under `σ`.
  have hσ (k : stabilizer G x) :
      HasStrictFDerivAt (χ ∘ (k • ·) ∘ χ.symm) (σ k) (χ x) := by
    have h := (hs k k.property).hasStrictFDerivAt_extChartAt_conj
    rw [mem_stabilizer_iff.mp k.property] at h
    rw [tangentRepresentation_apply, ((hs k k.property).mdifferentiableAt one_ne_zero
      ).mfderiv_eq_fderiv_extChartAt_conj k.property, hχ, hχs]
    exact h
  -- `σ`, a representation on `T_x M`, is used as a representation on the model space `E`.
  refine (χ.map_eq_one_iff_mem_germKernel hxχ (fun k ↦ k.property) σ hσ g).trans ?_
  simp only [mem_germKernel, Subgroup.smul_def]

omit [CompleteSpace E] in
/-- The kernel of the tangent representation of a finite stabilizer acting by maps that are `C¹`
at `x` is the germ kernel at `x`, viewed as a subgroup of the stabilizer. -/
theorem ker_tangentRepresentation
    (hs : ∀ g ∈ stabilizer G x, ContMDiffAt I I 1 (fun y : M ↦ g • y) x) :
    (tangentRepresentation (fun g hg ↦ (hs g hg).mdifferentiableAt one_ne_zero)).toMonoidHom.ker =
      (germKernel G x).subgroupOf (stabilizer G x) := by
  ext g
  rw [MonoidHom.mem_ker, ContRepresentation.toMonoidHom_apply, Subgroup.mem_subgroupOf,
    tangentRepresentation_eq_one_iff hs]

/-- **The tangent representation detects trivially acting elements.** For a finite stabilizer
acting by `C¹` maps on a connected Hausdorff manifold without boundary, an element of the
stabilizer of `x` has derivative the identity at `x` exactly when it acts trivially on `M`. -/
theorem tangentRepresentation_eq_one_iff_forall_smul_eq [T2Space M] [PreconnectedSpace M]
    (hs : ∀ g ∈ stabilizer G x, ContMDiff I I 1 fun y : M ↦ g • y) (g : stabilizer G x) :
    tangentRepresentation (fun g hg ↦ (hs g hg).mdifferentiableAt one_ne_zero) g = 1 ↔
      ∀ y : M, (g : G) • y = y := by
  rw [tangentRepresentation_eq_one_iff fun g hg ↦ (hs g hg).contMDiffAt,
    mem_germKernel_iff_mem_interior_fixedBy]
  refine ⟨fun h y ↦ ?_, fun h ↦ ?_⟩
  · have hg : IsOfFinOrder (g : G) :=
      (stabilizer G x).subtype.isOfFinOrder (isOfFinOrder_of_finite g)
    exact interior_subset (subset_interior_fixedBy_of_isPreconnected (g : G) hg (hs g g.property)
      isPreconnected_univ ⟨x, mem_univ x, h⟩ (mem_univ y))
  · rw [(Set.eq_univ_iff_forall (s := fixedBy M (g : G))).mpr h, interior_univ]
    exact mem_univ x

/-- **Effective actions act freely on frames.** For a faithful action by `C¹` maps on a connected
Hausdorff manifold without boundary, the tangent representation of a finite stabilizer is
injective: the only element fixing `x` with derivative the identity at `x` is `1`. -/
theorem injective_tangentRepresentation [T2Space M] [PreconnectedSpace M] [FaithfulSMul G M]
    (hs : ∀ g ∈ stabilizer G x, ContMDiff I I 1 fun y : M ↦ g • y) :
    Function.Injective
      (tangentRepresentation fun g hg ↦ (hs g hg).mdifferentiableAt one_ne_zero) := by
  refine (injective_iff_map_eq_one _).mpr fun g hg ↦ Subtype.ext ?_
  refine eq_of_smul_eq_smul (α := M) fun y ↦ ?_
  rw [(tangentRepresentation_eq_one_iff_forall_smul_eq hs g).mp hg y, OneMemClass.coe_one,
    one_smul]

end Detection

end TauCeti
