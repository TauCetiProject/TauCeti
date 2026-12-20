/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Local parallel frames of the adjoint bundle of a flat connection

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`.
A section of the adjoint bundle `ad P` is a tensorial zero-form, an equivariant map
`ξ : P → 𝔤`, `ξ(x · g) = Ad(g⁻¹) ξ(x)`, and it is parallel over an open set `U` of the base when
`d_A ξ = dξ + [A, ξ]` vanishes at every point over `U`. This file constructs local parallel frames
of `ad P` when `A` is flat, proves that local parallel sections are then determined by one value,
and computes `d_A` of the product of a parallel section with a form on the base.

* **Horizontally constant functions.** A function on the total space that is constant along a
  horizontal local section `s` near `b` has zero derivative on the horizontal vectors at `s b`,
  since such a vector is the image under `ds` of its projection
  (`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_apply_eq_zero_of_isHorizontalSectionOn`). A
  section `ξ` of `ad P` whose derivative vanishes on the horizontal vectors at a point is parallel
  there
  (`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCovariantDeriv_val_eq_zero_of_mfderiv_eq_zero`).
* **Parallel frames.** For a flat `A`, every point `b₀` of the base has arbitrarily small open
  neighbourhoods `U` carrying a linear map `v ↦ ζ_v` from `𝔤` to the sections of `ad P` whose
  values are parallel over `U` and form a frame there: over every point `x` with base point in `U`
  there is `g ∈ G` with `ζ_v(x) = Ad(g) v` for every `v`
  (`TauCeti.PrincipalBundle.IsConnectionForm.exists_parallelFrame`). The frame is read off a
  horizontal local section `s` through a point over `b₀`, which exists since `A` is flat
  (`IsConnectionForm.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle`): the sections `ζ_v` with `ζ_v(s b · g) = Ad(g⁻¹) v` near `b₀`
  (`TauCeti.PrincipalBundle.exists_linearMap_adTensorialForms_zero_apply_op_smul_eq`) are constant
  along each horizontal section `s · g`.
* **Uniqueness.** For a flat `A`, a section of `ad P` parallel over an open set `W`, vanishing at
  one point over `W`, vanishes over a neighbourhood of the base point of that point
  (`IsConnectionForm.eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle`):
  it is constant along a horizontal local section through that point, over a connected
  neighbourhood, and equivariant.
* **Products with forms on the base.** If `ζ` is parallel over the support of a real one-form `b`
  on the base, then `d_A ((π^* b) ζ) = (π^* db) ζ`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adCovariantExtDeriv_baseFormSMul`).

Over a surface these frames and products reduce the duality between the second cohomology of the
deformation complex of a flat connection and its parallel sections to the top-degree duality of
real forms, in `TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology.Flat`.

## Main results

All in the namespace `TauCeti.PrincipalBundle.IsConnectionForm`.

* `mfderiv_apply_eq_zero_of_isHorizontalSectionOn`: a function constant along a horizontal local
  section has zero derivative on horizontal vectors.
* `eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero`: a locally parallel section vanishing
  at one point vanishes near it.
* `adCovariantExtDeriv_baseFormSMul`: `d_A ((π^* b) ζ) = (π^* db) ζ` when `ζ` is parallel over the
  support of `b`.
* `exists_parallelFrame`: local parallel frames of the adjoint bundle of a flat connection.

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


namespace IsConnectionForm

variable [FiniteDimensional ℝ EG] [IG.Boundaryless]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
include hβ hA

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- **Local uniqueness of parallel sections.** For a flat connection form `A`, a section `ξ` of
`ad P` that is parallel at every point over an open set `W` of the base and vanishes at a point
`x₀` over `W` vanishes at every point over a neighbourhood of the base point of `x₀`. -/
theorem eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero
    (hF : gaugeCurvature β A = 0) {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hξ : IsAdTensorialForm ξ) {W : Set B} (hW : IsOpen W)
    (hd : ∀ x, proj G P x ∈ W → (gaugeCovariantDeriv β A ξ).val x = 0)
    {x₀ : ManifoldTotalSpace G P} (hx₀ : proj G P x₀ ∈ W) (h0 : ξ.val x₀ 0 = 0) :
    ∀ᶠ b in 𝓝 (proj G P x₀), ∀ x, proj G P x = b → ξ.val x 0 = 0 := by
  have : LocallyConnectedSpace HB := IB.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace HB B
  -- A horizontal local section `s` through `x₀`, over an open set `V`.
  obtain ⟨V, hV, hx₀V, s, hs, hsx₀⟩ :=
    hA.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero hβ hF x₀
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
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_))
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
      rfl
    rw [h0, h0]
    simp

omit hβ [FiniteDimensional ℝ EG] [IG.Boundaryless] [IB.Boundaryless] [FiniteDimensional ℝ EB] in
/-- **Functions constant along a horizontal section are horizontally constant.** If a
differentiable function `F` on the total space is constant along a horizontal local section `s`
near `b`, then its derivative at `s b` vanishes on every horizontal vector: such a vector is the
image under `ds` of its projection to the base. -/
theorem mfderiv_apply_eq_zero_of_isHorizontalSectionOn {s : B → ManifoldTotalSpace G P}
    {V : Set B} (hs : IsHorizontalSectionOn A s V) (hV : IsOpen V) {b : B} (hb : b ∈ V)
    {F : ManifoldTotalSpace G P → EG} (hF : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, EG) F (s b))
    {c : EG} (hc : (fun b' ↦ F (s b')) =ᶠ[𝓝 b] fun _ ↦ c) {w : TangentSpace (IB.prod IG) (s b)}
    (hw : w ∈ horizontalDistribution A (s b)) :
    mfderiv (IB.prod IG) 𝓘(ℝ, EG) F (s b) w = 0 := by
  have hsd := hs.mdifferentiableAt hV hb
  -- The horizontal vector `w` is tangent to `s`.
  have hprojs : mfderiv (IB.prod IG) IB (proj G P) (s b)
      (mfderiv IB (IB.prod IG) s b (mfderiv (IB.prod IG) IB (proj G P) (s b) w)) =
      mfderiv (IB.prod IG) IB (proj G P) (s b) w := by
    have hid : (proj G P ∘ s) =ᶠ[𝓝 b] id := by
      filter_upwards [hV.mem_nhds hb] with b' hb'
      exact hs.proj_apply b' hb'
    have hcomp := mfderiv_comp_apply b (ManifoldTotalSpace.mdifferentiableAt_proj _) hsd
      (mfderiv (IB.prod IG) IB (proj G P) (s b) w)
    rw [← hcomp, hid.mfderiv_eq, mfderiv_id]
    rfl
  have hcomp := mfderiv_comp_apply b hF hsd (mfderiv (IB.prod IG) IB (proj G P) (s b) w)
  rw [hA.eq_of_mem_horizontalDistribution_of_mfderiv_proj_eq hw (hs.mfderiv_mem b hb _)
    hprojs.symm, ← hcomp]
  change mfderiv IB 𝓘(ℝ, EG) (fun b' ↦ F (s b')) b _ = 0
  rw [((hasMFDerivAt_const (I := IB) (I' := 𝓘(ℝ, EG)) c b).congr_of_eventuallyEq hc).mfderiv]
  rfl

/-- **Local parallel frames of the adjoint bundle of a flat connection.** Every point `b₀` of the
base has arbitrarily small open neighbourhoods `U` with a linear map `v ↦ ζ_v` from the Lie algebra
to the sections of `ad P` such that every `ζ_v` is parallel at every point over `U`, and over every
point `x` with base point in `U` there is `g ∈ G` with `ζ_v(x) = Ad(g) v` for every `v`. -/
theorem exists_parallelFrame [T2Space B] (hF : gaugeCurvature β A = 0) (b₀ : B) {N : Set B}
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
    hA.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero hβ hF x₀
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

end IsConnectionForm

end TauCeti.PrincipalBundle
