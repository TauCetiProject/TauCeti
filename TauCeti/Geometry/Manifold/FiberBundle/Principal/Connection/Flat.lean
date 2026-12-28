/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Distribution.Annihilator
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Flat connections and local parallel trivializations

Let `A` be a connection form on a smooth principal `G`-bundle `π : P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`), with horizontal distribution `ker A`
(`TauCeti.PrincipalBundle.horizontalDistribution`) and curvature `F_A = dA + ½ [A ∧ A]`
(`TauCeti.gaugeCurvature`). The connection is **flat** when `F_A = 0`. For finite-dimensional
boundaryless base and group models, this file characterizes flat connections by local
parallel trivializations. A connection is flat
exactly when through every point of the total space passes a horizontal local section `s`, and
exactly when every point lies over the base set `U` of a local trivialization of `P` whose inverse
maps every slice `U × {g}` to a horizontal local section.

A **horizontal local section** over a set `U` of the base
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn`) is a map `s : B → P`, smooth on `U`, with
`π (s b) = b` and with differential taking values in `ker A` at every point of `U`. The
trivialization `TauCeti.PrincipalBundle.trivializationOfSection` determined by a horizontal local
section is parallel: its inverse maps every slice `U × {g}` to a horizontal local section
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.trivializationOfSection_symm`).

**Flatness and involutivity.** For vector fields `V` and `W` which are horizontal near a point, the
invariant formula for the exterior derivative gives `A ([V, W]) = -dA (V, W)`
(`TauCeti.RoughForm.apply_mlieBracket_eq_neg_mextDeriv_of_eventually_eq_zero`), and on horizontal
vectors the curvature is `dA` (`TauCeti.gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero`). So
brackets of horizontal vector fields are horizontal exactly when `F_A` vanishes on horizontal
vectors, and by the structure equation `F_A (v, w) = dA (v - (A v)♯, w - (A w)♯)` this is `F_A = 0`:
the horizontal distribution is involutive exactly when the connection is flat
(`TauCeti.PrincipalBundle.IsConnectionForm.isInvolutiveDistribution_horizontalDistribution_iff`).
The argument is pointwise, so the horizontal distribution is involutive on every set on which the
curvature vanishes
(`TauCeti.PrincipalBundle.isInvolutiveDistributionOn_horizontalDistribution`).

**Flat connections have horizontal local sections.** If `F_A = 0`, the Frobenius theorem gives an
integral manifold `f : V → P` of `ker A` through any point `p`
(`TauCeti.IsInvolutiveDistribution.exists_isIntegralManifold`). Its tangent spaces are horizontal,
so they meet the vertical spaces `ker dπ` only in `0`, and they have the dimension of the base; so
the differential of `π ∘ f` is bijective (`TauCeti.IsEhresmannConnection.bijective_mfderiv_comp`),
and by the inverse function theorem
(`TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq`) `π ∘ f` has a smooth local inverse `ψ` near `π p`.
Then `s = f ∘ ψ` is a horizontal local section with `s (π p) = p`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero`).
Since the Frobenius theorem is local, this only needs `F_A` to vanish near `p`
(`IsConnectionForm.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero`, in the
namespace `TauCeti.PrincipalBundle`).

**Horizontal local sections force flatness.** Conversely, if `s` is a horizontal local section over
an open set `U`, then `s^* A = 0` on `U`, so `dA` vanishes on the image of `ds` by naturality of the
exterior derivative. Every tangent vector at `s b` is `ds (dπ w)` plus a vertical vector, on which
the curvature vanishes, so `F_A = 0` at `s b`
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.gaugeCurvature_val_eq_zero`). Together:

`F_A = 0` ↔ through every point of `P` passes a horizontal local section

(`gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`). Reading a horizontal local section as a section of
`P` and taking its trivialization, and conversely taking the slice of a parallel trivialization
through a point, gives the same statement for local parallel trivializations
(`gaugeCurvature_eq_zero_iff_forall_exists_trivialization`, in the same namespace).

**Parallel transport.** Let `s` be a horizontal section over an open set `U`. If the chosen
horizontal lift of a loop in `U` projects to the loop, the loop is differentiable and the lift
follows the right translate of `s` through its starting point. Otherwise the lift defaults to the
constant curve, as it does for a nondifferentiable loop. In both cases the lift returns to its
starting point, so every loop in `U` has trivial holonomy
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`). Hence the
holonomy is locally trivial near `π p` as soon as the curvature vanishes near `p`
(`exists_isOpen_forall_holonomy_eq_one_of_eventually_gaugeCurvature_eq_zero`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`).
For a flat principal connection with finite-dimensional boundaryless base and group models,
transport along differentiable paths is invariant under homotopies relative to the endpoints,
as is holonomy along based loops. See `TauCeti.PrincipalBundle.IsConnectionForm` in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover`
(`horizontalLift_eq_of_homotopic` and `holonomy_eq_holonomy_of_homotopic`).

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.isInvolutiveDistribution_horizontalDistribution_iff`:
  a connection is flat exactly when its horizontal distribution is involutive.
* `exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: a connection flat near a point has a horizontal local
  section through it.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero`:
  a flat connection has a horizontal local section through every point.
* `gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: a connection is flat exactly when it has horizontal
  local sections through every point.
* `gaugeCurvature_eq_zero_iff_forall_exists_trivialization`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: a connection is flat exactly when it has local
  parallel trivializations around every point.
* `exists_isOpen_forall_holonomy_eq_one_of_eventually_gaugeCurvature_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: the holonomy of a flat connection is locally trivial.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9, Theorem 9.1 (a connection is flat, that is locally isomorphic to the canonical
  flat connection of a product bundle, exactly when its curvature vanishes).
-/

public section

noncomputable section

open Bundle Function Manifold Module MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

namespace IsHorizontalSectionOn

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [FiniteDimensional ℝ EG]
  [IB.Boundaryless] [IG.Boundaryless] {s : B → ManifoldTotalSpace G P} {U : Set B}

/-- **A connection with horizontal local sections is flat along them.** If `s` is a horizontal
local section over an open set `U`, the curvature of `A` vanishes at every point `s b`, `b ∈ U`. -/
theorem gaugeCurvature_val_eq_zero (hs : IsHorizontalSectionOn A s U)
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) (hU : IsOpen U)
    {b : B} (hb : b ∈ U) : (gaugeCurvature β A).val (s b) = 0 := by
  let U' : TopologicalSpace.Opens B := ⟨U, hU⟩
  have hsc : ContMDiff IB (IB.prod IG) ∞ (s ∘ (Subtype.val : U' → B)) :=
    hs.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun y ↦ y.property
  have hsd : MDifferentiableAt IB (IB.prod IG) s b := hs.mdifferentiableAt hU hb
  -- The exterior derivative of `A` vanishes on the image of `ds`, since `s^* A = 0`.
  have hpull : (SmoothForm.mpullback _ hsc A).val = 0 := by
    funext y
    ext v
    have hv : v = ![v 0] := by
      ext i
      fin_cases i
      simp
    rw [hv, SmoothForm.mpullback_apply_one, Manifold.mfderiv_comp_subtype_val_apply]
    exact mem_horizontalDistribution.1 (hs.mfderiv_mem y y.property (v 0))
  have hd (a c : TangentSpace IB b) :
      mextDeriv A.val (s b)
        ![mfderiv IB (IB.prod IG) s b a, mfderiv IB (IB.prod IG) s b c] = 0 := by
    have h := SmoothForm.mextDeriv_mpullback_comp_subtypeVal_apply_two hsc A (⟨b, hb⟩ : U') a c
    rw [hpull, mextDeriv_zero] at h
    exact h.symm
  -- Every tangent vector at `s b` is `ds (dπ w)` plus a vertical vector.
  have hsec : (fun y ↦ ((ManifoldTotalSpace.homeomorph G P).symm (s y)).proj) =ᶠ[𝓝 b] id :=
    Filter.eventually_of_mem (hU.mem_nhds hb) hs.proj_apply
  ext w
  obtain ⟨ξ₀, hξ₀⟩ := exists_eq_mfderiv_add_rightFundamentalVectorField hsd hsec (w 0)
  obtain ⟨ξ₁, hξ₁⟩ := exists_eq_mfderiv_add_rightFundamentalVectorField hsd hsec (w 1)
  let a₀ : TangentSpace IB b := mfderiv (IB.prod IG) IB (proj G P) (s b) (w 0)
  let a₁ : TangentSpace IB b := mfderiv (IB.prod IG) IB (proj G P) (s b) (w 1)
  have h₀ : w 0 - rightFundamentalVectorField (IB.prod IG) ξ₀ (s b) =
      mfderiv IB (IB.prod IG) s b a₀ :=
    sub_eq_iff_eq_add.2 hξ₀
  have h₁ : w 1 - rightFundamentalVectorField (IB.prod IG) ξ₁ (s b) =
      mfderiv IB (IB.prod IG) s b a₁ :=
    sub_eq_iff_eq_add.2 hξ₁
  have hw : w = ![w 0, w 1] := by
    ext i
    fin_cases i <;> simp
  rw [hw, ← IsConnectionForm.gaugeCurvature_apply_sub_rightFundamentalVectorField hβ hA _ ξ₀,
    ← IsConnectionForm.gaugeCurvature_apply_sub_rightFundamentalVectorField_right hβ hA _ ξ₁,
    h₀, h₁, gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero β A
      (mem_horizontalDistribution.1 (hs.mfderiv_mem b hb a₀)), hd]
  simp

end IsHorizontalSectionOn

/-- **The horizontal distribution is involutive where the curvature vanishes.** If the curvature of
a `𝔤`-valued one-form `A` on the total space vanishes at every point of a set `s`, then whenever two
vector fields are differentiable and take values in `ker A` on an open subset of `s`, so does
their Lie bracket. -/
theorem isInvolutiveDistributionOn_horizontalDistribution
    {s : Set (ManifoldTotalSpace G P)} (hF : ∀ x ∈ s, (gaugeCurvature β A).val x = 0) :
    IsInvolutiveDistributionOn (IB.prod IG) (horizontalDistribution A) s := by
  refine isInvolutiveDistributionOn_iff.2 fun U hU hUs V W hV hW hVD hWD x hx ↦ ?_
  have hUx := hU.mem_nhds hx
  have h := RoughForm.apply_mlieBracket_eq_neg_mextDeriv_of_eventually_eq_zero
    (A.mdifferentiableAt x) (hV.mdifferentiableAt hUx) (hW.mdifferentiableAt hUx)
    (Filter.eventually_of_mem hUx fun y hy ↦ mem_horizontalDistribution.1 (hVD y hy))
    (Filter.eventually_of_mem hUx fun y hy ↦ mem_horizontalDistribution.1 (hWD y hy))
  rw [← gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero β A
    (mem_horizontalDistribution.1 (hVD x hx)), hF x (hUs hx)] at h
  exact mem_horizontalDistribution.2 (by simpa using h)

namespace IsConnectionForm

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]

/-- **A connection is flat exactly when its horizontal distribution is involutive.** The curvature
of a connection form `A` vanishes exactly when, whenever two vector fields are differentiable and
take values in `ker A` on an open set, so does their Lie bracket. -/
theorem isInvolutiveDistribution_horizontalDistribution_iff
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    IsInvolutiveDistribution (IB.prod IG) (horizontalDistribution A) ↔ gaugeCurvature β A = 0 := by
  constructor
  · intro hinv
    -- The curvature vanishes on horizontal vectors, which are annihilated by `A`.
    have hhor (x : ManifoldTotalSpace G P) {u v : TangentSpace (IB.prod IG) x}
        (hu : u ∈ horizontalDistribution A x) (hv : v ∈ horizontalDistribution A x) :
        mextDeriv A.val x ![u, v] = 0 :=
      hinv.mextDeriv_apply_eq_zero hA.isContMDiffDistribution_horizontalDistribution (by simp)
        (A.mdifferentiableAt x)
        (Filter.Eventually.of_forall fun _ _ hw ↦ mem_horizontalDistribution.1 hw) hu hv
    ext x w
    have hw : w = ![w 0, w 1] := by
      ext i
      fin_cases i <;> simp
    rw [hw, gaugeCurvature_apply_eq_mextDeriv_sub hβ hA]
    exact hhor x
      (mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x (w 0)))
      (mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x (w 1)))
  · intro hF
    rw [← isInvolutiveDistributionOn_univ]
    exact isInvolutiveDistributionOn_horizontalDistribution fun x _ ↦ by
      rw [hF, Submodule.coe_zero, Pi.zero_apply]

/-- **A horizontal distribution involutive near a point has a horizontal local section through
it.** If the horizontal distribution `ker A` of a connection form `A` is involutive on a
neighbourhood of a point `p` of the total space, then through `p` passes a horizontal local section
over an open neighbourhood of `π p`. -/
theorem exists_isHorizontalSectionOn_of_isInvolutiveDistributionOn (hA : IsConnectionForm A)
    {p : ManifoldTotalSpace G P} {s : Set (ManifoldTotalSpace G P)}
    (hinv : IsInvolutiveDistributionOn (IB.prod IG) (horizontalDistribution A) s) (hs : s ∈ 𝓝 p) :
    ∃ U : Set B, IsOpen U ∧ proj G P p ∈ U ∧
      ∃ σ : B → ManifoldTotalSpace G P, IsHorizontalSectionOn A σ U ∧ σ (proj G P p) = p := by
  have hD := hA.isContMDiffDistribution_horizontalDistribution
  obtain ⟨W, -, V, u, f, hW, -, -, -, hfu, -, -, -, hf⟩ :=
    hinv.exists_isIntegralManifold (m := ⊤) (r := ∞) le_top (by simp) hD hs
  obtain ⟨-, hfi, hfr⟩ := isIntegralManifold_iff.1 hf
  have hfc : ContMDiff 𝓘(ℝ, W) (IB.prod IG) ∞ f := hfi.contMDiff
  have hbij := hA.isEhresmannConnection.bijective_mfderiv_comp (hfc.mdifferentiableAt (by simp))
    (hfr u) hW
  -- By the inverse function theorem, `π ∘ f` is a local diffeomorphism at `u`.
  have hloc := isLocalDiffeomorphAt_of_mfderiv_eq (n := ∞)
    (((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).comp hfc).contMDiffOn (s := univ))
    isOpen_univ (mem_univ u) BoundarylessManifold.isInteriorPoint (by simp)
    (e := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv) (by ext; simp)
  have hu : (proj G P ∘ f) u = proj G P p := by rw [comp_apply, hfu]
  refine ⟨hloc.localInverse.source, hloc.localInverse_open_source,
    hu ▸ hloc.localInverse_mem_source, f ∘ hloc.localInverse, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hfc.comp_contMDiffOn hloc.contMDiffOn_localInverse
  · exact fun b hb ↦ hloc.localInverse_right_inv hb
  · intro b hb v
    rw [mfderiv_comp_apply b (hfc.mdifferentiableAt (by simp))
      (hloc.localInverse.mdifferentiableAt (by simp) hb), comp_apply, ← hfr]
    exact LinearMap.mem_range_self _ _
  · rw [comp_apply, ← hu, hloc.localInverse_left_inv hloc.localInverse_mem_target, hfu]

/-- **A connection flat near a point has a horizontal local section through it.** If the curvature
of a connection form `A` vanishes at every point near a point `p` of the total space, then through
`p` passes a horizontal local section over an open neighbourhood of `π p`. -/
theorem exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    {p : ManifoldTotalSpace G P} (hF : ∀ᶠ x in 𝓝 p, (gaugeCurvature β A).val x = 0) :
    ∃ U : Set B, IsOpen U ∧ proj G P p ∈ U ∧
      ∃ s : B → ManifoldTotalSpace G P, IsHorizontalSectionOn A s U ∧ s (proj G P p) = p :=
  hA.exists_isHorizontalSectionOn_of_isInvolutiveDistributionOn
    (isInvolutiveDistributionOn_horizontalDistribution (s := {x | (gaugeCurvature β A).val x = 0})
      fun _ hx ↦ hx) hF

/-- **A flat connection has horizontal local sections.** If the curvature of a connection form `A`
vanishes, then through every point `p` of the total space passes a horizontal local section over an
open neighbourhood of `π p`. -/
theorem exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) (p : ManifoldTotalSpace G P) :
    ∃ U : Set B, IsOpen U ∧ proj G P p ∈ U ∧
      ∃ s : B → ManifoldTotalSpace G P, IsHorizontalSectionOn A s U ∧ s (proj G P p) = p :=
  hA.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero
    (.of_forall fun _ ↦ by rw [hF, Submodule.coe_zero, Pi.zero_apply])

/-- **Flat connections are those with horizontal local sections through every point.** The
curvature of a
connection form vanishes exactly when through every point `p` of the total space passes a horizontal
local section over an open neighbourhood of `π p`. -/
theorem gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    gaugeCurvature β A = 0 ↔ ∀ p : ManifoldTotalSpace G P, ∃ U : Set B, IsOpen U ∧
      proj G P p ∈ U ∧ ∃ s : B → ManifoldTotalSpace G P, IsHorizontalSectionOn A s U ∧
        s (proj G P p) = p := by
  refine ⟨fun hF ↦ hA.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero hF, fun h ↦ ?_⟩
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨U, hU, hpU, s, hs, hsp⟩ := h p
  rw [← hsp]
  exact hs.gaugeCurvature_val_eq_zero hβ hA hU hpU

/-- **Flat connections are those with local parallel trivializations.** The curvature of a
connection form `A` vanishes exactly when every point `p` of the total space lies over the base set
of a trivialization `e` of `P` whose inverse maps every slice `e.baseSet × {g}` to a horizontal
local section. -/
theorem gaugeCurvature_eq_zero_iff_forall_exists_trivialization
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    gaugeCurvature β A = 0 ↔ ∀ p : ManifoldTotalSpace G P, ∃ e : Trivialization G (π G P),
      proj G P p ∈ e.baseSet ∧ ∀ g : G, IsHorizontalSectionOn A
        (fun b ↦ ManifoldTotalSpace.homeomorph G P (e.toOpenPartialHomeomorph.symm (b, g)))
        e.baseSet := by
  rw [hA.gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn hβ]
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have := topologicalGroup_of_lieGroup IG ∞ (G := G)
    have := fun b ↦ nonempty_fiber_of_nonempty G P b
    obtain ⟨U, hU, hpU, s, hs, -⟩ := h p
    -- Read `s` as a section `σ` of `P`, which agrees with `s` on `U`.
    obtain ⟨σ, hσs⟩ := ManifoldTotalSpace.exists_eqOn_homeomorph_mk hs.proj_apply
    have hσ : IsHorizontalSectionOn A (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U := by
      refine ⟨hs.contMDiffOn.congr hσs,
        fun b _ ↦ ManifoldTotalSpace.proj_homeomorph (F := G) b (σ b), fun b hb v ↦ ?_⟩
      have hev : (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) =ᶠ[𝓝 b] s :=
        Filter.eventually_of_mem (hU.mem_nhds hb) hσs
      rw [hev.mfderiv_eq, hev.eq_of_nhds]
      exact hs.mfderiv_mem b hb v
    have hσc : ContinuousOn (fun b ↦ TotalSpace.mk' G b (σ b)) U := by
      simpa only [comp_def, Homeomorph.symm_apply_apply] using
        (ManifoldTotalSpace.homeomorph G P).symm.continuous.comp_continuousOn
          hσ.contMDiffOn.continuousOn
    refine ⟨trivializationOfSection σ hU hσc, ?_⟩
    rw [baseSet_trivializationOfSection]
    exact ⟨hpU, hσ.trivializationOfSection_symm hA hU hσc⟩
  · obtain ⟨e, hpe, he⟩ := h p
    refine ⟨e.baseSet, e.open_baseSet, hpe, _,
      he (e ((ManifoldTotalSpace.homeomorph G P).symm p)).2, ?_⟩
    rw [e.symm_apply_mk_proj (e.mem_source.2 hpe), Homeomorph.apply_symm_apply]

/-- **The holonomy of a flat connection is locally trivial.** If the curvature of a connection form
vanishes near `p`, then `π p` has an open neighbourhood `U` such that every path segment in `U` has
trivial holonomy at every point of the total space. -/
theorem exists_isOpen_forall_holonomy_eq_one_of_eventually_gaugeCurvature_eq_zero
    (hA : IsConnectionForm A) {p : ManifoldTotalSpace G P}
    (hF : ∀ᶠ x in 𝓝 p, (gaugeCurvature β A).val x = 0) :
    ∃ U : Set B, IsOpen U ∧ proj G P p ∈ U ∧ ∀ (γ : ℝ → B) (t₀ t : ℝ),
      Set.MapsTo γ (Set.uIcc t₀ t) U → ∀ q : ManifoldTotalSpace G P, holonomy A γ t₀ t q = 1 := by
  obtain ⟨U, hU, hpU, s, hs, -⟩ :=
    hA.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero hF
  exact ⟨U, hU, hpU, fun _ _ _ hγU _ ↦ hs.holonomy_eq_one hA hU hγU⟩

end IsConnectionForm

end TauCeti.PrincipalBundle
