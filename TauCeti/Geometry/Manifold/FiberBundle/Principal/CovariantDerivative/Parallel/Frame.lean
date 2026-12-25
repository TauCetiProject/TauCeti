/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Local parallel frames of the adjoint bundle

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`.
A section of the adjoint bundle `ad P` is a tensorial zero-form, an equivariant map
`ξ : P → 𝔤`, `ξ(x · g) = Ad(g⁻¹) ξ(x)`, and it is parallel over an open set `U` of the base when
`d_A ξ = dξ + [A, ξ]` vanishes at every point over `U`. This file constructs local parallel frames
of `ad P` where `A` is flat, proves that local parallel sections are there determined by one value,
and computes `d_A` of the product of a parallel section with a form on the base. Flatness is only
used over a neighbourhood of the point considered, so these results also apply to a connection
which is flat near that point and not everywhere. The parallel frames and the local uniqueness
also hold, near every point, for a connection whose curvature takes values fixed by the adjoint
action, even where it is nowhere flat.

* **Horizontally constant functions.** A function on the total space that is constant along a
  horizontal local section `s` near `b` has zero derivative on the horizontal vectors at `s b`,
  since such a vector is the image under `ds` of its projection
  (`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_apply_eq_zero_of_isHorizontalSectionOn`, in
  `TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Section`). A
  section `ξ` of `ad P` whose derivative vanishes on the horizontal vectors at a point is parallel
  there
  (`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero`).
* **Parallel frames.** If `A` is flat over a neighbourhood of a point `b₀` of the base, then `b₀`
  has arbitrarily small open neighbourhoods `U` carrying a linear map `v ↦ ζ_v` from `𝔤` to the
  sections of `ad P` whose values are parallel over `U` and form a frame there: over every point
  `x` with base point in `U` there is `g ∈ G` with `ζ_v(x) = Ad(g) v` for every `v`
  (`TauCeti.PrincipalBundle.IsConnectionForm.exists_parallelFrame`). The frame is read off a
  horizontal local section `s` through a point over `b₀`, which exists since `A` is flat there
  (`IsConnectionForm.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle`): the sections `ζ_v` with `ζ_v(s b · g) = Ad(g⁻¹) v` near `b₀`
  (`TauCeti.PrincipalBundle.exists_linearMap_adTensorialForms_zero_apply_op_smul_eq`) are constant
  along each horizontal section `s · g`.
* **Uniqueness.** If `A` is flat near a point `x₀` over an open set `W`, a section of `ad P`
  parallel over `W` and vanishing at `x₀` vanishes over a neighbourhood of the base point of `x₀`
  (`IsConnectionForm.eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle`):
  it is constant along a horizontal local section through that point, over a connected
  neighbourhood, and equivariant.
* **Curvature with values fixed by the adjoint action.** If the curvature of `A` takes values
  fixed by the adjoint action, then near every point `A + a` is flat for a tensorial one-form `a`
  all of whose brackets `[a(v), z]` vanish
  (`IsConnectionForm.exists_eventually_gaugeCurvature_add_eq_zero_of_forall_adjoint`, in the
  namespace `TauCeti.PrincipalBundle`). Such an `a` does not change the covariant derivative of
  sections of `ad P` (`TauCeti.gaugeCovariantDeriv_add_of_apply_eq_zero`), so the parallel frames
  and the local uniqueness of parallel sections hold for `A` as well
  (`IsConnectionForm.exists_parallelFrame_of_forall_adjoint` and
  `IsConnectionForm.eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero_of_forall_adjoint`,
  in the namespace `TauCeti.PrincipalBundle`).
* **Products with forms on the base.** If `ζ` is parallel over the support of a real one-form `b`
  on the base, then `d_A ((π^* b) ζ) = (π^* db) ζ`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adCovariantExtDeriv_baseFormSMul`). For a function
  `h` on the base, `d_A ((π^* h) ζ) = (π^* dh) ζ` holds at every point where `ζ` is parallel
  (`TauCeti.PrincipalBundle.gaugeCovariantDeriv_baseFormSMul_apply`).

These frames and products give the local exactness of `d_A` on one-forms, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Exact`. Over a
surface they reduce Poincaré duality for the deformation complex of a connection whose curvature
takes values fixed by the adjoint action to that of real forms, in
`TauCeti.Geometry.Symplectic.AtiyahBott.TwoFormFunctional`.

## Main results

* `TauCeti.PrincipalBundle.gaugeCovariantDeriv_baseFormSMul_apply`:
  `d_A ((π^* h) ζ) = (π^* dh) ζ` at the points where `ζ` is parallel, for a function `h` on the
  base.

The others are in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`.

* `eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero`: a locally parallel section vanishing
  at one point vanishes near it.
* `adCovariantExtDeriv_baseFormSMul`: `d_A ((π^* b) ζ) = (π^* db) ζ` when `ζ` is parallel over the
  support of `b`.
* `exists_parallelFrame`: local parallel frames of the adjoint bundle of a connection flat near a
  point.
* `exists_eventually_gaugeCurvature_add_eq_zero_of_forall_adjoint`: a connection whose curvature
  takes values fixed by the adjoint action is flat near every point after adding a one-form with
  central values.
* `exists_parallelFrame_of_forall_adjoint`,
  `eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero_of_forall_adjoint`: local parallel
  frames and local uniqueness of parallel sections for such a connection.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9 (flat connections and their local parallel trivializations).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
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
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The covariant derivative of a product with a function on the base.** At a point `x` where a
section `ζ` of `ad P` is parallel, `d_A ((π^* h) ζ) = (π^* dh) ζ` for a function `h` on the base:
the Leibniz rule `d_A ((π^* h) ζ) = (π^* dh) ζ + (π^* h) d_A ζ` loses its second term. -/
theorem gaugeCovariantDeriv_baseFormSMul_apply (h : SmoothForm IB B ℝ 0)
    (ζ : adTensorialForms G P IB IG 0) {x : ManifoldTotalSpace G P}
    (hζ : (gaugeCovariantDeriv β A
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x = 0)
    (v : Fin 1 → TangentSpace (IB.prod IG) x) :
    (gaugeCovariantDeriv β A
        (baseFormSMul h ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x v =
      (baseFormSMul (mextDerivₗ IB 0 h) ζ :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x v := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  -- `d_A ζ = 0` at `x`, times the value of `h`.
  have hz := gaugeCovariantDeriv_val β A
    (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) x v
  rw [hζ] at hz
  have hd : mextDeriv (baseFormSMul h ζ :
      SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x v =
      mextDeriv (SmoothForm.mpullback (proj G P) hπ h).val x v •
          (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 +
        (SmoothForm.mpullback (proj G P) hπ h).val x 0 •
          mextDeriv (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x v := by
    rw [coe_baseFormSMul, SmoothForm.coe_wedgeWith]
    refine (SmoothForm.mextDeriv_wedgeWith_apply (k := 0) (l := 0) _ _ _ x v).trans ?_
    rw [pow_zero, one_smul]
    exact congrArg₂ (· + ·) (RoughForm.wedgeWith_apply_zero_right (k := 1) _ _ _ x _)
      (RoughForm.wedgeWith_apply_zero_left (l := 1) _ _ _ x _)
  -- The Leibniz rule: `d_A ((π^* h) ζ) = d(π^* h) ζ + (π^* h) (dζ + [A, ζ])` at `x`.
  rw [gaugeCovariantDeriv_val, hd, coe_baseFormSMul h ζ, SmoothForm.wedgeWith_apply_zero_right,
    ContinuousLinearMap.lsmul_apply, map_smul, add_assoc, ← smul_add]
  -- The term `(π^* h) d_A ζ` vanishes, as `ζ` is parallel at `x`.
  rw [← hz, zero_apply, smul_zero, add_zero]
  -- The remaining term is `(π^* dh) ζ`, as `d` commutes with the pullback by `π`.
  rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback, coe_baseFormSMul,
    SmoothForm.wedgeWith_apply_zero_right, ContinuousLinearMap.lsmul_apply]

namespace IsConnectionForm

variable [FiniteDimensional ℝ EG] [IG.Boundaryless]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
include hβ hA

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]

omit hβ in
/-- **Local uniqueness of parallel sections.** For a connection form `A` which is flat near a
point `x₀` of the total space, a section `ξ` of `ad P` that is parallel at every point
over an open set `W` of the base and vanishes at the point `x₀` over `W` vanishes at every point
over a neighbourhood of the base point of `x₀`. -/
theorem eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hξ : IsAdTensorialForm ξ) {W : Set B} (hW : IsOpen W)
    (hd : ∀ x, proj G P x ∈ W → (gaugeCovariantDeriv β A ξ).val x = 0)
    {x₀ : ManifoldTotalSpace G P}
    (hF : ∀ᶠ x in 𝓝 x₀, (gaugeCurvature β A).val x = 0)
    (hx₀ : proj G P x₀ ∈ W) (h0 : ξ.val x₀ 0 = 0) :
    ∀ᶠ b in 𝓝 (proj G P x₀), ∀ x, proj G P x = b → ξ.val x 0 = 0 := by
  have : LocallyConnectedSpace HB := IB.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace HB B
  -- A horizontal local section `s` through `x₀`, over an open set `V`.
  obtain ⟨V, hV, hx₀V, s, hs, hsx₀⟩ :=
    hA.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero hF
  set O := connectedComponentIn (V ∩ W) (proj G P x₀)
  have hO : IsOpen O := (hV.inter hW).connectedComponentIn
  have hOVW : O ⊆ V ∩ W := connectedComponentIn_subset _ _
  have hxO : proj G P x₀ ∈ O := mem_connectedComponentIn ⟨hx₀V, hx₀⟩
  have hξd : MDifferentiable (IB.prod IG) 𝓘(ℝ, EG) (fun y ↦ ξ.val y 0) :=
    ξ.contMDiff_apply_zero.mdifferentiable (by simp)
  -- Along `s`, the section `ξ` has zero derivative over `O`, so it is constant there.
  have hzero (b : B) (hb : b ∈ O) :
      mfderiv IB 𝓘(ℝ, EG) (fun b ↦ ξ.val (s b) 0) b = 0 := by
    have hsb := hs.mdifferentiableAt hV (hOVW hb).1
    ext u
    rw [show (fun b ↦ ξ.val (s b) 0) = (fun y ↦ ξ.val y 0) ∘ s from rfl,
      mfderiv_comp_apply b (hξd _) hsb,
      ← gaugeCovariantDeriv_val_eq_mfderiv_of_mem_horizontalDistribution (β := β)
        (hs.mfderiv_mem b (hOVW hb).1 u),
      hd _ (by rw [hs.proj_apply b (hOVW hb).1]; exact (hOVW hb).2)]
    -- Both sides are zero: the zero alternating map applied to `![u]`, and the zero linear map
    -- applied to `u`, with values in the tangent space of `𝔤`, which is `𝔤` itself.
    rfl
  have hconst (b : B) (hb : b ∈ O) : ξ.val (s b) 0 = ξ.val (s (proj G P x₀)) 0 :=
    MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
      (fun b hb ↦ (hξd _).comp_mdifferentiableWithinAt b
        (hs.mdifferentiableAt hV (hOVW hb).1).mdifferentiableWithinAt)
      hO isPreconnected_connectedComponentIn hzero hb hxO
  filter_upwards [hO.mem_nhds hxO] with b hb x hxb
  -- The point `x` is a right translate of `s b`, and `ξ` is equivariant.
  obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq
    ((hs.proj_apply b (hOVW hb).1).trans hxb.symm)
  rw [hξ.apply_op_smul_zero, hconst b hb, hsx₀, h0]
  exact (Lie.adjointContinuousLinearMap (I := IG) g⁻¹).map_zero

omit [FiniteDimensional ℝ EB] in
/-- **The covariant derivative of a product with a form on the base.** If a section `ζ` of `ad P`
is parallel at every point over the support of a real one-form `b` on the base, then
`d_A ((π^* b) ζ) = (π^* db) ζ`: the Leibniz rule
`d_A ((π^* b) ζ) = (π^* db) ζ - π^* b ∧ d_A ζ` loses its second term. -/
theorem adCovariantExtDeriv_baseFormSMul (b : SmoothForm IB B ℝ 1)
    (ζ : adTensorialForms G P IB IG 0)
    (hζ : ∀ x, proj G P x ∈ tsupport (α := EB [⋀^Fin 1]→L[ℝ] ℝ) b.val →
      (gaugeCovariantDeriv β A (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val
        x = 0) :
    adCovariantExtDeriv hβ hA (baseFormSMul b ζ) = baseFormSMul (mextDerivₗ IB 1 b) ζ := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  have hdb' : mextDeriv (SmoothForm.mpullback (proj G P) hπ b).val =
      (SmoothForm.mpullback (proj G P) hπ (mextDerivₗ IB 1 b)).val := by
    rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback]
  refine adTensorialForms_ext fun x v ↦ ?_
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, coe_adCovariantExtDeriv, gaugeCovariantExtDeriv_val, coe_baseFormSMul, coe_baseFormSMul,
    SmoothForm.coe_wedgeWith, SmoothForm.mextDeriv_wedgeWith_apply_one_zero,
    SmoothForm.coe_wedgeWith, hdb']
  simp only [RoughForm.wedgeWith_apply_zero_right, ContinuousLinearMap.lsmul_apply]
  -- The remaining terms are `-(π^* b)(v) d_A ζ (w) + (π^* b)(w) d_A ζ (v)`, which vanish: either
  -- `ζ` is parallel at `x`, or `π^* b` vanishes at `x`.
  by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin 1]→L[ℝ] ℝ) b.val
  · have h0 (u : TangentSpace (IB.prod IG) x) :
        mextDeriv (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x ![u] =
          -β (A.val x ![u])
            ((ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
      have h := gaugeCovariantDeriv_val β A ζ x ![u]
      rw [hζ x hx] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    rw [h0, h0]
    simp only [map_smul, smul_neg]
    abel
  · have h0 (u : TangentSpace (IB.prod IG) x) :
        (SmoothForm.mpullback (proj G P) hπ b).val x ![u] = 0 := by
      rw [SmoothForm.mpullback_apply, image_eq_zero_of_notMem_tsupport hx]
      -- The zero map at `π x` is applied to images of tangent vectors at `x`, through the
      -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
      rfl
    rw [h0, h0]
    simp

/-- **Local parallel frames of the adjoint bundle of a locally flat connection.** If `A` is flat
over a neighbourhood of a point `b₀` of the base, then `b₀` has arbitrarily small open
neighbourhoods `U` with a linear map `v ↦ ζ_v` from the Lie algebra to the sections of `ad P` such
that every `ζ_v` is parallel at every point over `U`, and over every point `x` with base point in
`U` there is `g ∈ G` with `ζ_v(x) = Ad(g) v` for every `v`. -/
theorem exists_parallelFrame [T2Space B] {b₀ : B}
    (hF : ∀ᶠ b in 𝓝 b₀, ∀ x, proj G P x = b → (gaugeCurvature β A).val x = 0) {N : Set B}
    (hN : N ∈ 𝓝 b₀) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ N ∧
      ∃ Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0,
        (∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
          (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
            Lie.adjointContinuousLinearMap (I := IG) g v) ∧
        ∀ v x, proj G P x ∈ U →
          (gaugeCovariantDeriv β A
            (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x = 0 := by
  -- A horizontal local section `s` over an open set `V` through a point over `b₀`.
  obtain ⟨x₀, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b₀
  obtain ⟨V, hV, hx₀V, s, hs, -⟩ :=
    hA.exists_isHorizontalSectionOn_of_eventually_gaugeCurvature_eq_zero
      ((((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous.tendsto x₀).eventually hF).mono
        fun _ hx ↦ hx _ rfl)
  -- Sections `ζ_v` of `ad P` with `ζ_v(s b · g) = Ad(g⁻¹) v` for `b` in an open set `U₀`.
  obtain ⟨U₀, hU₀, hx₀U₀, hU₀V, Z, hZ⟩ :=
    exists_linearMap_adTensorialForms_zero_apply_op_smul_eq hV hs.contMDiffOn hs.proj_apply hx₀V
  refine ⟨U₀ ∩ interior N, hU₀.inter isOpen_interior, ⟨hx₀U₀, mem_interior_iff_mem_nhds.2 hN⟩,
    fun b hb ↦ interior_subset hb.2, Z, fun x hx ↦ ?_, fun v x hx ↦ ?_⟩ <;>
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (hs.proj_apply _ (hU₀V hx.1))
  · exact ⟨g⁻¹, fun v ↦ hg ▸ hZ v _ hx.1 g⟩
  · -- Along the horizontal section `s · g` through `x`, `ζ_v` is the constant `Ad(g⁻¹) v`.
    refine gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero hβ hA
      (mem_adTensorialForms.1 (Z v).property) ?_
    rw [← hg]
    exact fun w hw ↦ mfderiv_apply_eq_zero_of_isHorizontalSectionOn hA (hs.op_smul hA hV g) hV
      (hU₀V hx.1)
      ((SmoothForm.contMDiff_apply_zero
        (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).mdifferentiable (by simp) _)
      (Filter.eventually_of_mem (hU₀.mem_nhds hx.1) fun b' hb' ↦ hZ v b' hb' g) hw

/-! ### Curvature with values fixed by the adjoint action -/

/-- **Local flattening by a central one-form.** Let the curvature of `A` take values fixed by the
adjoint action. Then every point `b₀` of the base has a neighbourhood over which `A + a` is flat,
for a tensorial one-form `a` all of whose brackets `[a(v), z]` vanish. The curvature is the
pullback `π^* c` of a two-form `c` on the base with fixed values
(`TauCeti.PrincipalBundle.IsAdTensorialForm.exists_mpullback_proj_eq_of_forall_adjoint`). It is
closed, as the bracket term of the Bianchi identity `dF_A + [A ∧ F_A] = 0` vanishes for central
values. A primitive of `c` near `b₀`, projected onto the fixed vectors, is a one-form `α` with
fixed values and `dα = c` there. Fixed vectors are central, so `a = -π^* α` is
tensorial with central values, and `F_(A + a) = F_A + da = π^* (c - dα)` vanishes there. -/
theorem exists_eventually_gaugeCurvature_add_eq_zero_of_forall_adjoint [T2Space B]
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) (b₀ : B) :
    ∃ a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsAdTensorialForm a ∧
      (∀ x v z, β (a.val x v) z = 0) ∧
      ∀ᶠ b in 𝓝 b₀, ∀ x, proj G P x = b → (gaugeCurvature β (A + a)).val x = 0 := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  obtain ⟨c, hcF, hc⟩ :=
    (hA.isAdTensorialForm_gaugeCurvature hβ).exists_mpullback_proj_eq_of_forall_adjoint hF
  -- Fixed vectors are central, so `c` is closed: `π^* c = F_A` is, by the Bianchi identity.
  have hfix {y : EG} (hy : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g y = y) (z : EG) :
      β y z = 0 :=
    (Lie.skew_of_eq_lie hβ y z).trans (neg_eq_zero.2 ((hβ z y).trans
      ((LieModule.mem_maxTrivSubmodule ℝ (GroupLieAlgebra IG G) (GroupLieAlgebra IG G) y).1
        (Lie.invariants_adjointRepresentation_le_center
          (Lie.mem_invariants_adjointRepresentation_iff.2 hy)) z)))
  have hdc : c.IsClosed := by
    rw [← (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).isClosed_mpullback_iff
      (ManifoldTotalSpace.proj_surjective G P), hcF, SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
    exact mextDerivₗ_gaugeCurvature_eq_zero_of_apply_eq_zero β (Lie.skew_of_eq_lie hβ)
      (Lie.leibniz_of_eq_lie hβ)
      fun x v ↦ hfix (hF · x v)
  -- A continuous linear projection `p` onto the vectors fixed by the adjoint action.
  let W : Submodule ℝ EG := (Lie.adjointRepresentation ℝ IG G).invariants
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional W
  -- A primitive `ψ` of `c` near `b₀`, projected onto the fixed vectors.
  obtain ⟨U, hU, ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_nhds (I := IB) (r := ⊤) le_top
    c.isSmoothForm (x := b₀) (.of_forall (congrFun ((SmoothForm.isClosed_def c).1 hdc)))
  set α : SmoothForm IB B EG 1 :=
    SmoothForm.mapCoeff (W.subtypeL.comp p) ⟨ψ, hψ.mem_smoothBundleForms⟩
  have hαc : ∀ b ∈ U, (mextDerivₗ IB 1 α).val b = c.val b := fun b hb ↦
    ContinuousAlternatingMap.ext fun u ↦ by
      rw [SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        mextDerivₗ_apply, hdψ b hb, ContinuousLinearMap.comp_apply,
        hp ⟨_, Lie.mem_invariants_adjointRepresentation_iff.2 fun g ↦ hc g b u⟩,
        Submodule.subtypeL_apply]
  have hα (g : G) (b : B) (u : Fin 1 → TangentSpace IB b) :
      Lie.adjointContinuousLinearMap (I := IG) g ((-α).val b u) = (-α).val b u := by
    simp only [α, Submodule.coe_neg, Pi.neg_apply, neg_apply, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact (map_neg (Lie.adjointContinuousLinearMap (I := IG) g : EG →L[ℝ] EG) _).trans
      (congrArg Neg.neg (Lie.mem_invariants_adjointRepresentation_iff.1 (p _).property g))
  -- The one-form `a = -π^* α` is tensorial with central values, since fixed vectors are central.
  set a := SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) (-α)
  have hcent (x : ManifoldTotalSpace G P) (v : Fin 1 → TangentSpace (IB.prod IG) x) (z : EG) :
      β (a.val x v) z = 0 := by
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    exact hfix (fun g ↦ hα g _ _) z
  refine ⟨a, isAdTensorialForm_mpullback_proj_of_forall_adjoint (-α) hα, hcent,
    Filter.mem_of_superset hU fun b hb x hx ↦ ?_⟩
  -- `F_(A + a) = F_A + da = π^* (c - dα)`, and `dα = c` over `U`.
  rw [gaugeCurvature_add_of_apply_eq_zero β (Lie.skew_of_eq_lie hβ) hcent, ← hcF,
    SmoothForm.mextDerivₗ_mpullback, ← map_add, SmoothForm.coe_mpullback]
  refine mpullback_apply_eq_zero ?_
  rw [hx, map_neg, Submodule.coe_add, Pi.add_apply, Submodule.coe_neg, Pi.neg_apply, hαc b hb,
    add_neg_cancel]

/-- **Local parallel frames for a curvature with values fixed by the adjoint action.** If the
curvature of `A` takes values fixed by the adjoint action, then every point `b₀` of the base has
arbitrarily small open neighbourhoods `U` with a linear map `v ↦ ζ_v` from the Lie algebra to the
sections of `ad P` such that every `ζ_v` is parallel at every point over `U`, and over every point
`x` with base point in `U` there is `g ∈ G` with `ζ_v(x) = Ad(g) v` for every `v`. Near `b₀` the
connection `A + a` is flat for a one-form `a` with central values, and its parallel frames are
parallel for `A`. -/
theorem exists_parallelFrame_of_forall_adjoint [T2Space B]
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) {b₀ : B} {N : Set B}
    (hN : N ∈ 𝓝 b₀) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ N ∧
      ∃ Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0,
        (∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
          (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
            Lie.adjointContinuousLinearMap (I := IG) g v) ∧
        ∀ v x, proj G P x ∈ U →
          (gaugeCovariantDeriv β A
            (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x = 0 := by
  obtain ⟨a, ha, hcent, hflat⟩ :=
    exists_eventually_gaugeCurvature_add_eq_zero_of_forall_adjoint hβ hA hF b₀
  rw [← gaugeCovariantDeriv_add_of_apply_eq_zero β hcent]
  exact (hA.add_isAdTensorialForm ha).exists_parallelFrame hβ hflat hN

/-- **Local uniqueness of parallel sections for a curvature with values fixed by the adjoint
action.** If the curvature of `A` takes values fixed by the adjoint action, a section `ξ` of
`ad P` that is parallel at every point over an open set `W` of the base and vanishes at a point
`x₀` over `W` vanishes at every point over a neighbourhood of the base point of `x₀`. -/
theorem eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero_of_forall_adjoint [T2Space B]
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hξ : IsAdTensorialForm ξ) {W : Set B} (hW : IsOpen W)
    (hd : ∀ x, proj G P x ∈ W → (gaugeCovariantDeriv β A ξ).val x = 0)
    {x₀ : ManifoldTotalSpace G P} (hx₀ : proj G P x₀ ∈ W) (h0 : ξ.val x₀ 0 = 0) :
    ∀ᶠ b in 𝓝 (proj G P x₀), ∀ x, proj G P x = b → ξ.val x 0 = 0 := by
  -- Near `π x₀`, `A + a` is flat for a central `a`, which does not change `d_A ξ`.
  obtain ⟨a, ha, hcent, hflat⟩ :=
    exists_eventually_gaugeCurvature_add_eq_zero_of_forall_adjoint hβ hA hF (proj G P x₀)
  exact (hA.add_isAdTensorialForm ha).eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hξ
    hW (fun x hx ↦ by rw [gaugeCovariantDeriv_add_of_apply_eq_zero β hcent, hd x hx])
    ((((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous.tendsto x₀).eventually
      hflat).mono fun _ h ↦ h _ rfl) hx₀ h0

end IsConnectionForm

end TauCeti.PrincipalBundle
