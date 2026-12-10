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
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Flat connections and local parallel trivializations

Let `A` be a connection form on a smooth principal `G`-bundle `π : P → B`
(`TauCeti.PrincipalBundle.IsConnectionForm`), with horizontal distribution `ker A`
(`TauCeti.PrincipalBundle.horizontalDistribution`) and curvature `F_A = dA + ½ [A ∧ A]`
(`TauCeti.gaugeCurvature`). The connection is **flat** when `F_A = 0`. This file proves that flat
connections are exactly those with local parallel trivializations: a connection is flat exactly
when through every point of the total space passes a horizontal local section `s`, whose right
translates `b ↦ s b · g` are then horizontal local sections as well.

A **horizontal local section** over a set `U` of the base
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn`) is a map `s : B → P`, smooth on `U`, with
`π (s b) = b` and with differential taking values in `ker A` at every point of `U`. Its right
translates `b ↦ s b · g` are again horizontal local sections
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.op_smul`).

**Flatness and involutivity.** For vector fields `V` and `W` which are horizontal near a point, the
invariant formula for the exterior derivative gives `dA (V, W) = -A ([V, W])`
(`TauCeti.PrincipalBundle.mextDeriv_apply_eq_neg_apply_mlieBracket`), and on horizontal vectors
the curvature is `dA`
(`TauCeti.PrincipalBundle.gaugeCurvature_apply_eq_mextDeriv_of_mem_horizontalDistribution`). So
brackets of horizontal vector fields are horizontal exactly when `F_A` vanishes on horizontal
vectors, and by the structure equation `F_A (v, w) = dA (v - (A v)♯, w - (A w)♯)` this is `F_A = 0`:
the horizontal distribution is involutive exactly when the connection is flat
(`TauCeti.PrincipalBundle.IsConnectionForm.isInvolutiveDistribution_horizontalDistribution_iff`).

**Flat connections have horizontal local sections.** If `F_A = 0`, the Frobenius theorem gives an
integral manifold `f : V → P` of `ker A` through any point `p`
(`TauCeti.IsInvolutiveDistribution.exists_isIntegralManifold`). Its tangent spaces are horizontal,
so they meet the vertical spaces `ker dπ` only in `0`, and they have the dimension of the base; so
the differential of `π ∘ f` is bijective (`TauCeti.IsEhresmannConnection.bijective_mfderiv_comp`),
and by the inverse function theorem
(`TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq`) `π ∘ f` has a smooth local inverse `ψ` near `π p`.
Then `s = f ∘ ψ` is a horizontal local section with `s (π p) = p`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero`).

**Horizontal local sections force flatness.** Conversely, if `s` is a horizontal local section over
an open set `U`, then `s^* A = 0` on `U`, so `dA` vanishes on the image of `ds` by naturality of the
exterior derivative. Every tangent vector at `s b` is `ds (dπ w)` plus a vertical vector, on which
the curvature vanishes, so `F_A = 0` at `s b`
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.gaugeCurvature_val_eq_zero`). Together:

`F_A = 0` ↔ through every point of `P` passes a horizontal local section

(`gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`).

**Parallel transport.** Over a horizontal local section, parallel transport is read off from the
section: the horizontal lift of a `C²` path `γ` staying in `U` through `s (γ t₀)` is `s ∘ γ`
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.horizontalLift_eq_comp`), so every loop in `U` has
trivial holonomy (`TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`). Hence the
holonomy of a flat connection is locally trivial: every point of the base has a neighbourhood in
which all `C²` loops have trivial holonomy
(`exists_isOpen_forall_holonomy_eq_one_of_gaugeCurvature_eq_zero`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`).
Invariance of holonomy under homotopies of loops is not proved here.

## Main definitions

* `TauCeti.PrincipalBundle.IsHorizontalSectionOn A s U`: `s` is a horizontal local section of `P`
  over `U`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.isInvolutiveDistribution_horizontalDistribution_iff`:
  a connection is flat exactly when its horizontal distribution is involutive.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero`:
  a flat connection has a horizontal local section through every point.
* `gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: a connection is flat exactly when it has horizontal
  local sections through every point.
* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.horizontalLift_eq_comp`,
  `TauCeti.PrincipalBundle.IsHorizontalSectionOn.holonomy_eq_one`: parallel transport over a
  horizontal local section follows the section, and loops over it have trivial holonomy.
* `exists_isOpen_forall_holonomy_eq_one_of_gaugeCurvature_eq_zero`, in the namespace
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

/-- **Cartan's formula for horizontal vector fields.** For vector fields `V` and `W` which are
horizontal for a one-form `A` near `x`, `dA (V x, W x) = -A ([V, W] x)`. -/
theorem mextDeriv_apply_eq_neg_apply_mlieBracket {x : ManifoldTotalSpace G P}
    {V W : Π y : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) y}
    (hV : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun y ↦ (V y : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x)
    (hW : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent
      (fun y ↦ (W y : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x)
    (hVA : ∀ᶠ y in 𝓝 x, V y ∈ horizontalDistribution A y)
    (hWA : ∀ᶠ y in 𝓝 x, W y ∈ horizontalDistribution A y) :
    mextDeriv A.val x ![V x, W x] = -A.val x ![VectorField.mlieBracket (IB.prod IG) V W x] := by
  have hzero {U : Π y : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) y}
      (hU : ∀ᶠ y in 𝓝 x, U y ∈ horizontalDistribution A y) :
      mvfderiv (IB.prod IG) (fun y ↦ A.val y ![U y]) x = 0 := by
    have hU' : (fun y ↦ A.val y ![U y]) =ᶠ[𝓝 x] fun _ ↦ (0 : EG) :=
      hU.mono fun y hy ↦ mem_horizontalDistribution.1 hy
    ext v
    simp [mvfderiv, hU'.mfderiv_eq]
  rw [SmoothForm.mextDeriv_apply_one hV hW, hzero hVA, hzero hWA]
  simp

/-- On vectors on which a one-form `A` vanishes, its curvature is its exterior derivative:
`F_A (u, v) = dA (u, v)` when `A u = A v = 0`. -/
theorem gaugeCurvature_apply_eq_mextDeriv_of_mem_horizontalDistribution [CompleteSpace EG]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {x : ManifoldTotalSpace G P} {u v : TangentSpace (IB.prod IG) x}
    (hu : u ∈ horizontalDistribution A x) (hv : v ∈ horizontalDistribution A x) :
    (gaugeCurvature β A).val x ![u, v] = mextDeriv A.val x ![u, v] := by
  rw [gaugeCurvature_val β (Lie.skew_of_eq_lie hβ) A x, mem_horizontalDistribution.1 hu,
    mem_horizontalDistribution.1 hv, map_zero, add_zero]

/-- A **horizontal local section** of `P` over a set `U` of the base, for a one-form `A`: a map
`s : B → P`, smooth on `U`, with `π (s b) = b` for `b ∈ U`, whose differential at every point of `U`
takes values in the horizontal distribution `ker A`. Over an open set it gives the local
parallel trivialization `(b, g) ↦ s b · g` of `P`, whose right translates `b ↦ s b · g` are
horizontal local sections as well (`TauCeti.PrincipalBundle.IsHorizontalSectionOn.op_smul`). -/
structure IsHorizontalSectionOn (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (s : B → ManifoldTotalSpace G P) (U : Set B) : Prop where
  contMDiffOn : ContMDiffOn IB (IB.prod IG) ∞ s U
  proj_apply : ∀ b ∈ U, proj G P (s b) = b
  mfderiv_mem : ∀ b ∈ U, ∀ v : TangentSpace IB b,
    mfderiv IB (IB.prod IG) s b v ∈ horizontalDistribution A (s b)

namespace IsHorizontalSectionOn

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] [T2Space G]
  {s : B → ManifoldTotalSpace G P} {U : Set B} {γ : ℝ → B}

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  [T2Space G] in
/-- **The right translates of a horizontal local section are horizontal.** If `s` is a horizontal
local section over an open set `U`, so is `b ↦ s b · g` for every `g`: the map `(b, g) ↦ s b · g` is
a local parallel trivialization of `P` over `U`. -/
theorem op_smul (hs : IsHorizontalSectionOn A s U) (hA : IsConnectionForm A) (hU : IsOpen U)
    (g : G) : IsHorizontalSectionOn A (fun b ↦ op g • s b) U := by
  have hg : ContMDiff (IB.prod IG) (IB.prod IG) ∞ fun y : ManifoldTotalSpace G P ↦ op g • y :=
    contMDiff_const_smul (op g)
  refine ⟨hg.comp_contMDiffOn hs.contMDiffOn, fun b hb ↦ ?_, fun b hb v ↦ ?_⟩
  · rw [ManifoldTotalSpace.proj_smul, hs.proj_apply b hb]
  · rw [← comp_def (fun y : ManifoldTotalSpace G P ↦ op g • y) s, mfderiv_comp_apply b
      (hg.mdifferentiableAt (by simp))
      ((hs.contMDiffOn.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp))]
    exact hA.mfderiv_op_smul_mem_horizontalDistribution g (hs.mfderiv_mem b hb v)

omit [FiniteDimensional ℝ EB] [T2Space G] in
/-- **A connection with horizontal local sections is flat along them.** If `s` is a horizontal
local section over an open set `U`, the curvature of `A` vanishes at every point `s b`, `b ∈ U`.
Indeed `s^* A = 0` on `U`, so `dA` vanishes on the image of `ds`, and every tangent vector at `s b`
is the image under `ds` of its projection plus a vertical vector, on which the curvature
vanishes. -/
theorem gaugeCurvature_val_eq_zero (hs : IsHorizontalSectionOn A s U)
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) (hU : IsOpen U)
    {b : B} (hb : b ∈ U) : (gaugeCurvature β A).val (s b) = 0 := by
  let U' : TopologicalSpace.Opens B := ⟨U, hU⟩
  have hsc : ContMDiff IB (IB.prod IG) ∞ (s ∘ (Subtype.val : U' → B)) :=
    hs.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun y ↦ y.property
  have hsd : MDifferentiableAt IB (IB.prod IG) s b :=
    (hs.contMDiffOn.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp)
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
    h₀, h₁,
    gaugeCurvature_apply_eq_mextDeriv_of_mem_horizontalDistribution hβ (hs.mfderiv_mem b hb a₀)
      (hs.mfderiv_mem b hb a₁),
    hd]
  simp

/-! ### Parallel transport over a horizontal local section -/

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **Parallel transport follows a horizontal local section.** If a `C²` path `γ` stays in an open
set `U` over which `s` is a horizontal local section, the horizontal lift of `γ` through `s (γ t₀)`
is `s ∘ γ`. -/
theorem horizontalLift_eq_comp (hs : IsHorizontalSectionOn A s U) (hA : IsConnectionForm A)
    (hU : IsOpen U) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγU : ∀ t, γ t ∈ U) (t₀ : ℝ) :
    horizontalLift A γ t₀ (s (γ t₀)) = s ∘ γ := by
  have hsd (t : ℝ) : MDifferentiableAt IB (IB.prod IG) s (γ t) :=
    (hs.contMDiffOn.contMDiffAt (hU.mem_nhds (hγU t))).mdifferentiableAt (by simp)
  have hγd (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) IB γ t := hγ.mdifferentiableAt (by simp)
  refine (hA.eq_horizontalLift hγ (fun t ↦ (hsd t).comp t (hγd t))
    (isHorizontalMap_iff_range_mfderiv_le.2 fun t ↦ ?_) (fun t ↦ hs.proj_apply _ (hγU t)) t₀).symm
  rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.coe_coe, mfderiv_comp_apply t (hsd t) (hγd t)]
  exact hs.mfderiv_mem _ (hγU t) _

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **Loops over a horizontal local section have trivial holonomy.** If a `C²` path `γ` stays in an
open set `U` over which there is a horizontal local section and returns at time `t` to its point at
time `t₀`, its holonomy based at every point over `γ t₀` is trivial. -/
theorem holonomy_eq_one (hs : IsHorizontalSectionOn A s U) (hA : IsConnectionForm A)
    (hU : IsOpen U) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγU : ∀ t, γ t ∈ U) {t₀ t : ℝ}
    (hts : γ t = γ t₀) {p : ManifoldTotalSpace G P} (hp : proj G P p = γ t₀) :
    holonomy A γ t₀ t p = 1 := by
  have hs₀ : proj G P (s (γ t₀)) = γ t₀ := hs.proj_apply _ (hγU t₀)
  obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq (hs₀.trans hp.symm)
  have h₁ : holonomy A γ t₀ t (s (γ t₀)) = 1 := by
    rw [hA.holonomy_eq_iff hγ hs₀ hts, hs.horizontalLift_eq_comp hA hU hγ hγU, comp_apply, hts,
      op_one, one_smul]
  rw [hA.holonomy_op_smul hγ hs₀ hts, h₁, mul_one, inv_mul_cancel]

end IsHorizontalSectionOn

namespace IsConnectionForm

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]

/-- **A connection is flat exactly when its horizontal distribution is involutive.** For horizontal
vector fields `V` and `W`, `A ([V, W]) = -dA (V, W) = -F_A (V, W)`, so the brackets of horizontal
vector fields are horizontal exactly when the curvature vanishes on horizontal vectors, and the
curvature is determined by its values on horizontal vectors. -/
theorem isInvolutiveDistribution_horizontalDistribution_iff
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    IsInvolutiveDistribution (IB.prod IG) (horizontalDistribution A) ↔ gaugeCurvature β A = 0 := by
  constructor
  · intro hinv
    -- The curvature vanishes on horizontal vectors: extend them to horizontal vector fields.
    have hhor (x : ManifoldTotalSpace G P) (u v : horizontalDistribution A x) :
        mextDeriv A.val x ![(u : TangentSpace (IB.prod IG) x), v] = 0 := by
      obtain ⟨U, hU, hxU, X, hX⟩ :=
        isContMDiffDistribution_iff.1 hA.isContMDiffDistribution_horizontalDistribution x
      have hd (w : horizontalDistribution A x) := ((hX.contMDiffOn_extend hxU w).contMDiffAt
        (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
      have hD (w : horizontalDistribution A x) :
          ∀ᶠ y in 𝓝 x, hX.extend hxU w y ∈ horizontalDistribution A y :=
        Filter.eventually_of_mem (hU.mem_nhds hxU) fun _ hy ↦ hX.extend_mem hxU w hy
      have hbr := isInvolutiveDistribution_iff.1 hinv hU
        ((hX.contMDiffOn_extend hxU u).mdifferentiableOn (by simp))
        ((hX.contMDiffOn_extend hxU v).mdifferentiableOn (by simp))
        (fun _ hy ↦ hX.extend_mem hxU u hy) (fun _ hy ↦ hX.extend_mem hxU v hy) x hxU
      have h := mextDeriv_apply_eq_neg_apply_mlieBracket (hd u) (hd v) (hD u) (hD v)
      rwa [hX.extend_apply_self, hX.extend_apply_self, mem_horizontalDistribution.1 hbr,
        neg_zero] at h
    ext x w
    have hw : w = ![w 0, w 1] := by
      ext i
      fin_cases i <;> simp
    rw [hw, gaugeCurvature_apply_eq_mextDeriv_sub hβ hA]
    exact hhor x
      ⟨_, mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x (w 0))⟩
      ⟨_, mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x (w 1))⟩
  · refine fun hF ↦ isInvolutiveDistribution_iff.2 fun U hU V W hV hW hVD hWD x hx ↦ ?_
    have hUx := hU.mem_nhds hx
    have h := mextDeriv_apply_eq_neg_apply_mlieBracket (hV.mdifferentiableAt hUx)
      (hW.mdifferentiableAt hUx) (Filter.eventually_of_mem hUx hVD)
      (Filter.eventually_of_mem hUx hWD)
    rw [← gaugeCurvature_apply_eq_mextDeriv_of_mem_horizontalDistribution hβ (hVD x hx)
      (hWD x hx), hF] at h
    exact mem_horizontalDistribution.2 (neg_eq_zero.1 (by simpa using h.symm))

/-- **A flat connection has horizontal local sections.** If the curvature of a connection form `A`
vanishes, then through every point `p` of the total space passes a horizontal local section over an
open neighbourhood of `π p`. By the Frobenius theorem, the involutive horizontal distribution has an
integral manifold through `p`; it is transverse to the fibres and has the dimension of the base, so
the projection restricts to a local diffeomorphism on it, whose inverse is the section. -/
theorem exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) (p : ManifoldTotalSpace G P) :
    ∃ U : Set B, IsOpen U ∧ proj G P p ∈ U ∧
      ∃ s : B → ManifoldTotalSpace G P, IsHorizontalSectionOn A s U ∧ s (proj G P p) = p := by
  have hD := hA.isContMDiffDistribution_horizontalDistribution
  obtain ⟨W, -, V, u, f, hW, -, -, hfu, -, -, -, hf⟩ :=
    ((hA.isInvolutiveDistribution_horizontalDistribution_iff hβ).2 hF).exists_isIntegralManifold
      (m := ⊤) (r := ∞) le_top (by simp) hD p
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

/-- **Flat connections are those with local parallel trivializations.** The curvature of a
connection form vanishes exactly when through every point `p` of the total space passes a horizontal
local section over an open neighbourhood of `π p`. -/
theorem gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    gaugeCurvature β A = 0 ↔ ∀ p : ManifoldTotalSpace G P, ∃ U : Set B, IsOpen U ∧
      proj G P p ∈ U ∧ ∃ s : B → ManifoldTotalSpace G P, IsHorizontalSectionOn A s U ∧
        s (proj G P p) = p := by
  refine ⟨fun hF ↦ hA.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero hβ hF, fun h ↦ ?_⟩
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨U, hU, hpU, s, hs, hsp⟩ := h p
  rw [← hsp]
  exact hs.gaugeCurvature_val_eq_zero hβ hA hU hpU

/-- **The holonomy of a flat connection is locally trivial.** If the curvature of a connection form
vanishes, every point of the base has an open neighbourhood `U` such that every `C²` loop staying in
`U` has trivial holonomy, based at any point over its base point. -/
theorem exists_isOpen_forall_holonomy_eq_one_of_gaugeCurvature_eq_zero [T2Space G]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) (p : ManifoldTotalSpace G P) :
    ∃ U : Set B, IsOpen U ∧ proj G P p ∈ U ∧ ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 γ →
      (∀ t, γ t ∈ U) → ∀ t₀ t : ℝ, γ t = γ t₀ → ∀ q : ManifoldTotalSpace G P,
        proj G P q = γ t₀ → holonomy A γ t₀ t q = 1 := by
  obtain ⟨U, hU, hpU, s, hs, -⟩ := hA.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero hβ hF p
  exact ⟨U, hU, hpU, fun γ hγ hγU t₀ t hts q hq ↦ hs.holonomy_eq_one hA hU hγ hγU hts hq⟩

end IsConnectionForm

end TauCeti.PrincipalBundle
