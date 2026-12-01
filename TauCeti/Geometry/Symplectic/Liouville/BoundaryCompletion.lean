/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BoundaryFlow.Collar
public import TauCeti.Geometry.Symplectic.Liouville.GluedCompletion
import TauCeti.Geometry.Manifold.Boundary.BoundaryFlow.Continuous
import TauCeti.Geometry.Manifold.Boundary.Collar.Local
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.EuclideanSpace
import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic
import TauCeti.Geometry.Symplectic.Liouville.VectorField.Interior

/-!
# The completion of a Liouville domain with boundary

Let `W` be a compact Hausdorff manifold with boundary, modelled on the half-space `𝓡∂ (n + 1)`,
with a one-form `α` whose exterior derivative is nondegenerate, and let `Z` be its Liouville field,
`ι_Z dα = α`, pointing outward along `∂W`. This is an abstract Liouville domain, not a subset of
a given ambient manifold. Its **completion** `W ∪ ([0, ∞) × ∂W)` attaches the cylindrical end
along the boundary, with the form `eᵗ β` on `ℝ × ∂W` for the restriction `β = α|_{∂W}` of `α` to
the boundary. This file constructs it: a smooth manifold
`M = TauCeti.IsOutwardPointingField.liouvilleCompletion`, a one-form
`θ = TauCeti.IsOutwardPointingField.liouvilleCompletionForm` on `M` and a smooth map
`j = TauCeti.IsOutwardPointingField.liouvilleCompletionMap : W → M`, a closed embedding, that is a
local diffeomorphism on the interior of `W` and pulls `θ` back to `α`, such that the image of `W`
is a Liouville domain in `M` with completion `M` in the sense of `TauCeti.IsLiouvilleCompletion`.

The construction glues the interior of `W` and the cylinder `ℝ × ∂W` along the backward flow
collar `Φ (t, s) = φ_t (s)`, `t < 0`, of `Z`
(`TauCeti.IsOutwardPointingField.exists_partialDiffeomorph_backwardFlow`), and applies
`PartialDiffeomorph.isLiouvilleCompletion_glueForm`. Two steps feed it.

* **The collar is a Liouville collar.** The restriction of `Z` to the interior is the Liouville
  field of the restriction of `α` (`TauCeti.interior_restrictInterior_mextDeriv_mpullback`). Flowing
  for time `t + 1` from the slice `Φ (-1, ·)` gives the collar at time `t`
  (`TauCeti.IsOutwardPointingField.flowOf_restrictInterior`), and the local Liouville flow out of a
  hypersurface pulls `α` back to a symplectization form
  (`TauCeti.mpullback_flowOf_comp_apply_eq_symplectization`). So `Φ` pulls `α` back to `eᵗ β`
  with `β = e · Φ (-1, ·)^* α`, the time shift by `1` being the lift
  `TauCeti.symplectizationLift` of the identity.
* **A change of model.** The gluing needs both pieces modelled on `ℝ × ℝⁿ`, while the interior of
  `W` has its charts in `ℝⁿ⁺¹`. Following every chart with the linear isomorphism `ℝⁿ⁺¹ ≃ ℝ × ℝⁿ`
  (`EuclideanSpace.consDiffeomorph`, `Homeomorph.chartedSpaceComp`) gives the required charts,
  for which the identity of the interior is a diffeomorphism
  (`Diffeomorph.chartedSpaceCompDiffeomorph`).

The form `β` the gluing produces is `e · Φ (-1, ·)^* α`, read off the collar. It is the restriction
of `α` to the boundary
(`TauCeti.IsOutwardPointingField.liouvilleCompletionBoundaryForm_eq_mpullback`). Indeed `j` pulls
`θ` back to `α` on all of `W`, because both are smooth and agree on the dense interior
(`TauCeti.IsOutwardPointingField.mpullback_liouvilleCompletionMap`), and on the boundary `j` is the
slice `s ↦ (0, s)` of the end, which pulls `eᵗ β` back to `β`.

The map `j` sends an interior point to itself and a boundary point `s` to the point `(0, s)` of the
cylinder. Its image is the complement of the open end `(0, ∞) × ∂W`. It is continuous, and smooth,
at a boundary point because, read through the forward flow-out `(s, u) ↦ φ_{-u} (s)` of the
boundary (`TauCeti.IsOutwardPointingField.isLocalDiffeomorphAt_flowOut_zero`), it is the map
`(s, u) ↦ (-u, s)` into the cylinder. Being injective on the compact `W`, it is a closed
embedding into the Hausdorff gluing (`TauCeti.IsOutwardPointingField.t2Space_glueData`).

## Main definitions

* `TauCeti.IsOutwardPointingField.liouvilleCompletion`: the completion `W ∪ ([0, ∞) × ∂W)`, a
  Hausdorff smooth manifold modelled on `ℝ × ℝⁿ`.
* `TauCeti.IsOutwardPointingField.liouvilleCompletionForm`: its Liouville form, `α` on `W` and
  `eᵗ β` on the cylindrical end.
* `TauCeti.IsOutwardPointingField.liouvilleCompletionMap`: the inclusion of `W`.
* `TauCeti.IsOutwardPointingField.liouvilleCompletionEnd`: the inclusion of the cylindrical end
  `ℝ × ∂W`.
* `TauCeti.IsOutwardPointingField.liouvilleCompletionBoundaryForm`: the one-form `β = α|_{∂W}` on
  `∂W`.

## Main results

* `TauCeti.IsOutwardPointingField.isLiouvilleCompletion_liouvilleCompletionForm`: the image of
  `W` is a Liouville domain in the completion, with completion the whole space.
* `TauCeti.IsOutwardPointingField.isClosedEmbedding_liouvilleCompletionMap`,
  `TauCeti.IsOutwardPointingField.contMDiff_liouvilleCompletionMap`: the inclusion of `W` is a
  smooth closed embedding.
* `TauCeti.IsOutwardPointingField.isLocalDiffeomorph_liouvilleCompletionMap_comp_subtypeVal`,
  `TauCeti.IsOutwardPointingField.mpullback_liouvilleCompletionMap_comp_subtypeVal`: on the
  interior of `W`, it is a local diffeomorphism pulling the Liouville form back to `α`.
* `TauCeti.IsOutwardPointingField.mpullback_liouvilleCompletionMap`: it pulls the Liouville form
  back to `α` on all of `W`.
* `TauCeti.IsOutwardPointingField.isOpenEmbedding_liouvilleCompletionEnd`,
  `TauCeti.IsOutwardPointingField.isLocalDiffeomorph_liouvilleCompletionEnd`,
  `TauCeti.IsOutwardPointingField.mpullback_liouvilleCompletionEnd`: the cylindrical end is an open
  embedded local diffeomorphism, on which the Liouville form is `eᵗ β`.
* `TauCeti.IsOutwardPointingField.liouvilleCompletionBoundaryForm_eq_mpullback`: `β` is the
  restriction `α|_{∂W}`, so the Liouville form on the end is `eᵗ α|_{∂W}`.
* `TauCeti.IsOutwardPointingField.liouvilleCompletionMap_boundary`,
  `TauCeti.IsOutwardPointingField.liouvilleCompletionMap_forwardIntegralCurve`,
  `TauCeti.IsOutwardPointingField.range_liouvilleCompletionMap`: the inclusion of `W` sends a
  boundary point `s` to `(0, s)` on the end and its backward Liouville flow `φ₋ᵤ(s)`, `u ≥ 0`, to
  `(-u, s)`, and its image is the complement of `(0, ∞) × ∂W`.
* `TauCeti.IsOutwardPointingField.exists_isLiouvilleCompletion`: a compact manifold with boundary
  carrying a one-form with nondegenerate differential, whose Liouville field points outward along
  the boundary, embeds as a Liouville domain into a completion.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §2(a) (the completion of a Liouville domain).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains and their completions).
-/

public section

open Function Set Filter Manifold OpenPartialHomeomorph Topology
open scoped Manifold ContDiff

namespace TauCeti

universe u

/-! ### Changing the model of the interior -/

variable {n : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- The charts of the interior of `W` modelled on `ℝ × ℝⁿ`: the charts in `ℝⁿ⁺¹` followed by
the inverse of `EuclideanSpace.consDiffeomorph n ∞`. -/
@[instance_reducible]
private noncomputable def interiorCylinderChartedSpace :
    ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin n))) ((𝓡∂ (n + 1)).interior W) :=
  (EuclideanSpace.consDiffeomorph n ∞).symm.toHomeomorph.chartedSpaceComp _

attribute [local instance] interiorCylinderChartedSpace

variable [IsManifold (𝓡∂ (n + 1)) ∞ W]

private theorem isManifold_interiorCylinder :
    IsManifold (𝓘(ℝ).prod (𝓡 n)) ∞ ((𝓡∂ (n + 1)).interior W) :=
  (EuclideanSpace.consDiffeomorph n ∞).symm.isManifold_chartedSpaceComp _

attribute [local instance] isManifold_interiorCylinder

/-- The identity of the interior, from its charts in `ℝⁿ⁺¹` to its charts in `ℝ × ℝⁿ`. -/
private noncomputable def interiorCylinderDiffeomorph :
    (𝓡∂ (n + 1)).interior W ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), 𝓘(ℝ).prod (𝓡 n)⟯
      (𝓡∂ (n + 1)).interior W :=
  ((EuclideanSpace.consDiffeomorph n ∞).symm.chartedSpaceCompDiffeomorph _).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem coe_interiorCylinderDiffeomorph :
    ⇑(interiorCylinderDiffeomorph (n := n) (W := W)) = id :=
  Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem coe_interiorCylinderDiffeomorph_symm :
    ⇑(interiorCylinderDiffeomorph (n := n) (W := W)).symm = id := by
  rw [interiorCylinderDiffeomorph, Diffeomorph.symm_symm]
  exact Diffeomorph.coe_chartedSpaceCompDiffeomorph _ _

/-- In the charts on `ℝ × ℝⁿ`, the inclusion of the interior is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_subtypeVal_cylinder :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞
      (Subtype.val : (𝓡∂ (n + 1)).interior W → W) := by
  have h : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞
      (Subtype.val ∘ (interiorCylinderDiffeomorph (n := n) (W := W)).symm) := fun x ↦
    ((interiorCylinderDiffeomorph.symm.isLocalDiffeomorph x).comp
      (hg := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞) _))
  rwa [coe_interiorCylinderDiffeomorph_symm, comp_id] at h

/-! ### The backward flow collar is a Liouville collar -/

variable {Z : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {α : SmoothForm (𝓡∂ (n + 1)) W ℝ 1}

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The slice `s ↦ Φ (-1, s)` of a partial diffeomorphism with source `(-∞, 0) × ∂W` is smooth. -/
private theorem contMDiff_apply_neg_one
    {Φ : PartialDiffeomorph (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W) ∞}
    (hsource : Φ.source = Prod.fst ⁻¹' Iio 0) :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ fun s ↦ Φ (-1, s) := fun s ↦ by
  have hs : ((-1 : ℝ), s) ∈ Φ.source := by
    rw [hsource, mem_preimage, mem_Iio]; exact neg_one_lt_zero
  exact ((Φ.contMDiffOn _ hs).contMDiffAt (Φ.open_source.mem_nhds hs)).comp s
    ((contMDiffAt_const (I' := 𝓘(ℝ)) (c := (-1 : ℝ))).prodMk contMDiffAt_id)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The lift of the identity along the constant `e⁻¹` is the time shift by `1`. -/
private theorem symplectizationLift_id_exp_neg_one {S : Type*} (p : ℝ × S) :
    symplectizationLift id (fun _ : S ↦ Real.exp (-1)) p = (p.1 + 1, p.2) := by
  simp [sub_eq_add_neg]

attribute [local instance] isManifold_boundary

variable [T2Space W] [CompactSpace W]

/-- Flowing the restriction of `Z` to the interior for time `t + 1` from the slice `Φ (-1, ·)` of
the backward flow collar gives the collar at time `t < 0`. -/
private theorem flowOf_restrictInterior_backwardFlow_slice (hZ : IsOutwardPointingField Z)
    {Φ : PartialDiffeomorph (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W) ∞}
    (hsource : Φ.source = Prod.fst ⁻¹' Iio 0)
    (hΦ : ∀ p ∈ Φ.source, (Φ p : W) = forwardIntegralCurve (-Z) p.2 (-p.1))
    (q : ℝ × (𝓡∂ (n + 1)).boundary W) (hq : q.1 < 0) :
    (q.1 + 1, Φ (-1, q.2)) ∈ flowDomain ((𝓡∂ (n + 1)).restrictInterior Z) ∧
      flowOf ((𝓡∂ (n + 1)).restrictInterior Z) (q.1 + 1) (Φ (-1, q.2)) = Φ q := by
  have hs : ((-1 : ℝ), q.2) ∈ Φ.source := by
    rw [hsource, mem_preimage, mem_Iio]; exact neg_one_lt_zero
  have hqs : q ∈ Φ.source := by rw [hsource]; exact hq
  have e₁ : Φ (-1, q.2) = ⟨forwardIntegralCurve (-Z) q.2 (-(-1)),
      hZ.forwardIntegralCurve_neg_mem_interior _ neg_one_lt_zero⟩ :=
    Subtype.ext (hΦ _ hs)
  have e₂ : Φ q = ⟨forwardIntegralCurve (-Z) q.2 (-(-1 + (q.1 + 1))),
      hZ.forwardIntegralCurve_neg_mem_interior _ (by linarith)⟩ :=
    Subtype.ext ((hΦ q hqs).trans (congrArg _ (by ring)))
  rw [e₁, e₂]
  exact hZ.flowOf_restrictInterior (q.2 : W) neg_one_lt_zero (by linarith)

/-- **The backward flow collar pulls the primitive back to a symplectization form**: on
`(-∞, 0) × ∂W` it pulls `α` back to `eᵗ β` with `β = e · Φ (-1, ·)^* α`. -/
private theorem mpullback_subtypeVal_comp_backwardFlow (hZ : IsOutwardPointingField Z)
    (hZα : RoughForm.interior Z (mextDeriv α.val) = α.val)
    {Φ : PartialDiffeomorph (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W) ∞}
    (hsource : Φ.source = Prod.fst ⁻¹' Iio 0)
    (hΦ : ∀ p ∈ Φ.source, (Φ p : W) = forwardIntegralCurve (-Z) p.2 (-p.1))
    {p : ℝ × (𝓡∂ (n + 1)).boundary W} (hp : p.1 < 0) :
    mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡∂ (n + 1)) (Subtype.val ∘ Φ) α.val p =
      (Real.exp 1 • SmoothForm.mpullback (fun s ↦ Φ (-1, s)) (contMDiff_apply_neg_one hsource)
        (SmoothForm.mpullback Subtype.val ((𝓡∂ (n + 1)).contMDiff_subtypeVal_interior)
          α)).symplectization.val p := by
  set ι : (𝓡∂ (n + 1)).boundary W → (𝓡∂ (n + 1)).interior W := fun s ↦ Φ (-1, s)
  have hι := contMDiff_apply_neg_one hsource
  set Z₀ := (𝓡∂ (n + 1)).restrictInterior Z
  have hZ₀ := (𝓡∂ (n + 1)).contMDiff_restrictInterior hZ.contMDiff
  set α₀ := SmoothForm.mpullback Subtype.val ((𝓡∂ (n + 1)).contMDiff_subtypeVal_interior) α
  have hflow := flowOf_restrictInterior_backwardFlow_slice hZ hsource hΦ
  set shift := symplectizationLift id (fun _ : (𝓡∂ (n + 1)).boundary W ↦ Real.exp (-1))
  have hshift : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞ shift :=
    contMDiff_symplectizationLift contMDiff_id contMDiff_const fun _ ↦ (Real.exp_pos _).ne'
  have hdom : ((shift p).1, ι (shift p).2) ∈ flowDomain Z₀ := by
    simpa only [shift, symplectizationLift_id_exp_neg_one] using (hflow p hp).1
  -- Near `p`, the collar is the flow from the slice, precomposed with the time shift.
  have hev : (Subtype.val ∘ Φ) =ᶠ[𝓝 p]
      (Subtype.val ∘ fun q ↦ flowOf Z₀ q.1 (ι q.2)) ∘ shift := by
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (mem_preimage.2 hp)] with q hq
    simp only [comp_apply, shift, symplectizationLift_id_exp_neg_one]
    rw [(hflow q hq).2]
  have hF : MDifferentiableAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (fun q ↦ flowOf Z₀ q.1 (ι q.2)) (shift p) :=
    (contMDiffAt_flowOf_comp le_top hZ₀ contMDiffAt_fst (hι.contMDiffAt.comp _ contMDiffAt_snd)
      hdom).mdifferentiableAt (by simp)
  have hval : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).interior W → W) :=
    ((𝓡∂ (n + 1)).contMDiff_subtypeVal_interior (n := 1)).mdifferentiable one_ne_zero
  have hcollar := mpullback_flowOf_comp_apply_eq_symplectization hZ₀ hι
    (interior_restrictInterior_mextDeriv_mpullback hZα) hdom
  rw [hev.mpullback_eq, mpullback_comp_at ((hshift p).mdifferentiableAt (by simp))
      ((hval _).comp _ hF),
    mpullback_apply_congr (η := (SmoothForm.mpullback ι hι α₀).symplectization.val)
      ((mpullback_comp_at hF (hval _) α.val).trans (by
        rw [← SmoothForm.coe_mpullback _ ((𝓡∂ (n + 1)).contMDiff_subtypeVal_interior)]
        exact hcollar))]
  -- The time shift pulls `eᵗ β₀` back to `eᵗ (e · β₀)`.
  have hlift := SmoothForm.mpullback_symplectizationLift_symplectization contMDiff_id
    contMDiff_const (fun _ ↦ Real.exp_pos (-1)) (α := Real.exp 1 • SmoothForm.mpullback ι hι α₀)
    (α' := SmoothForm.mpullback ι hι α₀) fun x ↦ by
      rw [SmoothForm.mpullback_id, LinearMap.id_apply]
      simp [smul_smul, ← Real.exp_add]
  rw [← SmoothForm.coe_mpullback _ hshift]
  exact congrArg (fun φ ↦ φ.val p) hlift

/-- **The Liouville collar in the charts of the cylinder.** The backward flow collar of `Z`, read
in the charts of the interior on `ℝ × ℝⁿ`, has source `(-∞, 0) × ∂W` and pulls the restriction of
`α` back to a symplectization form `eᵗ β`, and the interior outside the collar `(-1, 0) × ∂W` is
compact. -/
private theorem exists_liouvilleCollar [Nonempty ((𝓡∂ (n + 1)).boundary W)]
    (hZ : IsOutwardPointingField Z) (hZα : RoughForm.interior Z (mextDeriv α.val) = α.val) :
    ∃ (Φ : PartialDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n))
        (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W) ∞)
      (β : SmoothForm (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ℝ 1),
      Φ.source = Prod.fst ⁻¹' Iio 0 ∧
        (∀ p ∈ Φ.toOpenPartialHomeomorph.source,
          (Φ.toOpenPartialHomeomorph p : W) = forwardIntegralCurve (-Z) p.2 (-p.1)) ∧
        IsCompact (Φ '' (Prod.fst ⁻¹' Ioo (-1) 0))ᶜ ∧
        ∀ y ∈ Φ.source, mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) Φ
          (SmoothForm.mpullback Subtype.val isLocalDiffeomorph_subtypeVal_cylinder.contMDiff
            α).val y = β.symplectization.val y := by
  obtain ⟨Φ₀, hsource₀, hΦ₀, hK₀⟩ := hZ.exists_partialDiffeomorph_backwardFlow
  set Φ := Φ₀.trans interiorCylinderDiffeomorph.toPartialDiffeomorph
  -- The change of charts is the identity on points, so it does not change the collar map.
  have hΦ : ⇑Φ = ⇑Φ₀ := by
    rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph,
      coe_interiorCylinderDiffeomorph, id_comp]
  have hsource : Φ.source = Φ₀.source := by
    simp [Φ]
  refine ⟨Φ, Real.exp 1 • SmoothForm.mpullback (fun s ↦ Φ₀ (-1, s))
      (contMDiff_apply_neg_one hsource₀)
      (SmoothForm.mpullback Subtype.val ((𝓡∂ (n + 1)).contMDiff_subtypeVal_interior) α),
    hsource.trans hsource₀, fun p hp ↦ ?_, by rw [hΦ]; exact hK₀ _ neg_one_lt_zero,
    fun y hy ↦ ?_⟩
  · rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, hΦ]
    exact hΦ₀ p (hsource ▸ hp)
  · have hΦy : MDifferentiableAt (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) Φ y :=
      ((Φ.contMDiffOn y hy).contMDiffAt (Φ.open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
    rw [SmoothForm.coe_mpullback, ← mpullback_comp_at hΦy
      ((isLocalDiffeomorph_subtypeVal_cylinder.contMDiff.mdifferentiable (by simp)) _), hΦ]
    rw [hsource, hsource₀] at hy
    exact mpullback_subtypeVal_comp_backwardFlow hZ hZα hsource₀ hΦ₀ hy

/-! ### The domain inside the glued manifold -/

section Glue

variable {e : OpenPartialHomeomorph (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W)}

variable (e) in
open scoped Classical in
/-- The map from `W` into its gluing with the cylinder `ℝ × ∂W` along `e`: an interior point goes to
itself, and a boundary point `s` to the point `(0, s)` of the cylinder. -/
private noncomputable def collarGlueMap (x : W) : e.glueData.toGlueData.glued :=
  if hx : x ∈ (𝓡∂ (n + 1)).interior W then e.glueInl ⟨x, hx⟩
  else e.glueInr (0, ⟨x, by rw [← (𝓡∂ (n + 1)).compl_interior]; exact hx⟩)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
private theorem collarGlueMap_comp_subtypeVal :
    collarGlueMap e ∘ Subtype.val = e.glueInl :=
  funext fun x ↦ by simp only [comp_apply, collarGlueMap, x.property, ↓reduceDIte]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
private theorem collarGlueMap_subtypeVal_interior (x : (𝓡∂ (n + 1)).interior W) :
    collarGlueMap e x = e.glueInl x :=
  congrFun collarGlueMap_comp_subtypeVal x

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
private theorem collarGlueMap_subtypeVal_boundary (s : (𝓡∂ (n + 1)).boundary W) :
    collarGlueMap e s = e.glueInr (0, s) := by
  have hs : (s : W) ∉ (𝓡∂ (n + 1)).interior W := fun h ↦
    (𝓡∂ (n + 1)).disjoint_interior_boundary.ne_of_mem h s.property rfl
  simp only [collarGlueMap, hs, ↓reduceDIte]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
/-- An interior point of `W` does not go to a point `(t, s)` of the cylinder with `0 ≤ t`, since
the collar `e` is only defined on `t < 0`. -/
private theorem collarGlueMap_subtypeVal_interior_ne_glueInr
    (hsource : e.source = Prod.fst ⁻¹' Iio 0) (x : (𝓡∂ (n + 1)).interior W)
    {y : ℝ × (𝓡∂ (n + 1)).boundary W} (hy : 0 ≤ y.1) :
    collarGlueMap e x ≠ e.glueInr y := by
  rw [collarGlueMap_subtypeVal_interior, Ne, glueInl_eq_glueInr_iff, hsource]
  exact fun h ↦ not_lt.2 hy h.1

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
/-- Every point of `W` lies in its interior or on its boundary. -/
private theorem exists_subtypeVal_interior_or_boundary (x : W) :
    (∃ y : (𝓡∂ (n + 1)).interior W, (y : W) = x) ∨
      ∃ s : (𝓡∂ (n + 1)).boundary W, (s : W) = x := by
  by_cases hx : x ∈ (𝓡∂ (n + 1)).interior W
  · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  · exact Or.inr ⟨⟨x, by rw [← (𝓡∂ (n + 1)).compl_interior]; exact hx⟩, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
/-- The image of `W` in the gluing is the complement of the open end `(0, ∞) × ∂W`. -/
private theorem range_collarGlueMap (hsource : e.source = Prod.fst ⁻¹' Iio 0) :
    range (collarGlueMap e) = (e.glueInr '' (Prod.fst ⁻¹' Ioi 0))ᶜ := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩ ⟨y, hy, hyx⟩
    obtain ⟨x, rfl⟩ | ⟨s, rfl⟩ := exists_subtypeVal_interior_or_boundary (n := n) x
    · exact collarGlueMap_subtypeVal_interior_ne_glueInr hsource x (le_of_lt hy) hyx.symm
    · rw [collarGlueMap_subtypeVal_boundary, glueInr_inj] at hyx
      rw [hyx, mem_preimage, mem_Ioi] at hy
      exact lt_irrefl _ hy
  · intro hp
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := exists_glueInl_eq_or_exists_glueInr_eq e p
    · exact ⟨x, collarGlueMap_subtypeVal_interior x⟩
    · rcases lt_trichotomy y.1 0 with hy | hy | hy
      · refine ⟨e y, ?_⟩
        rw [collarGlueMap_subtypeVal_interior, glueInl_apply_eq_glueInr (by rw [hsource]; exact hy)]
      · refine ⟨y.2, ?_⟩
        rw [collarGlueMap_subtypeVal_boundary, ← hy]
      · exact absurd ⟨y, hy, rfl⟩ hp

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
private theorem injective_collarGlueMap (hsource : e.source = Prod.fst ⁻¹' Iio 0) :
    Injective (collarGlueMap e) := by
  intro x x' h
  obtain ⟨x, rfl⟩ | ⟨s, rfl⟩ := exists_subtypeVal_interior_or_boundary (n := n) x <;>
    obtain ⟨x', rfl⟩ | ⟨s', rfl⟩ := exists_subtypeVal_interior_or_boundary (n := n) x'
  · rw [collarGlueMap_subtypeVal_interior, collarGlueMap_subtypeVal_interior, glueInl_inj] at h
    rw [h]
  · rw [collarGlueMap_subtypeVal_boundary] at h
    exact (collarGlueMap_subtypeVal_interior_ne_glueInr hsource x le_rfl h).elim
  · rw [collarGlueMap_subtypeVal_boundary] at h
    exact (collarGlueMap_subtypeVal_interior_ne_glueInr hsource x' le_rfl h.symm).elim
  · rw [collarGlueMap_subtypeVal_boundary, collarGlueMap_subtypeVal_boundary, glueInr_inj,
      Prod.mk.injEq] at h
    rw [h.2]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
/-- Through the forward flow-out `(s, u) ↦ φ_{-u} (s)` of the boundary, the map from `W` into
the gluing along the backward flow collar is `(s, u) ↦ (-u, s)` into the cylinder. -/
private theorem collarGlueMap_forwardIntegralCurve (hsource : e.source = Prod.fst ⁻¹' Iio 0)
    (he : ∀ p ∈ e.source, (e p : W) = forwardIntegralCurve (-Z) p.2 (-p.1))
    (s : (𝓡∂ (n + 1)).boundary W) {u : ℝ} (hu : 0 ≤ u) :
    collarGlueMap e (forwardIntegralCurve (-Z) s u) = e.glueInr (-u, s) := by
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0, forwardIntegralCurve_zero, collarGlueMap_subtypeVal_boundary, neg_zero]
  · have hmem : (-u, s) ∈ e.source := by
      rw [hsource]; exact neg_neg_of_pos hpos
    have hq := he _ hmem
    rw [neg_neg] at hq
    rw [← hq, collarGlueMap_subtypeVal_interior, glueInl_apply_eq_glueInr hmem]

/-- The map from `W` into the gluing along the backward flow collar is continuous. -/
private theorem continuous_collarGlueMap (hZ : IsOutwardPointingField Z)
    (hsource : e.source = Prod.fst ⁻¹' Iio 0)
    (he : ∀ p ∈ e.source, (e p : W) = forwardIntegralCurve (-Z) p.2 (-p.1)) :
    Continuous (collarGlueMap e) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨x, rfl⟩ | ⟨a, rfl⟩ := exists_subtypeVal_interior_or_boundary (n := n) x
  · rw [← ((𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional W).isOpenEmbedding_subtypeVal
      |>.continuousAt_iff, collarGlueMap_comp_subtypeVal]
    exact e.glueInl.continuous.continuousAt
  -- Near a boundary point, invert the flow-out of the boundary.
  obtain ⟨Ψ, haΨ, -, hΨ⟩ :=
    (hZ.isLocalDiffeomorphAt_flowOut_zero a).exists_partialDiffeomorph_eqOn isOpen_univ
      (mem_univ _)
  have ha : Ψ (a, 0) = (a : W) := by
    rw [← hΨ haΨ]
    exact forwardIntegralCurve_zero _ _
  have hat : (a : W) ∈ Ψ.target := ha ▸ Ψ.map_source haΨ
  have heq : collarGlueMap e =ᶠ[𝓝 (a : W)]
      (fun q : (𝓡∂ (n + 1)).boundary W × EuclideanHalfSpace 1 ↦
        e.glueInr (-(q.2.val 0), q.1)) ∘ Ψ.symm := by
    filter_upwards [Ψ.open_target.mem_nhds hat] with y hy
    rw [comp_apply, ← collarGlueMap_forwardIntegralCurve hsource he _ (Ψ.symm y).2.property]
    exact congrArg _ ((hΨ (Ψ.map_target hy)).trans (Ψ.right_inv hy)).symm
  refine ContinuousAt.congr ?_ heq.symm
  refine (e.glueInr.continuous.comp (Continuous.prodMk ?_ continuous_fst)).continuousAt.comp
    (Ψ.toOpenPartialHomeomorph.continuousAt_symm hat)
  exact ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_subtypeVal.comp continuous_snd)).neg

end Glue

section GlueManifold

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
/-- On the interior, the map from `W` into the gluing is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_collarGlueMap_comp_subtypeVal
    {Φ : PartialDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n))
      (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W) ∞}
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
      Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued]
    (hl : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
      Φ.toOpenPartialHomeomorph.glueInl) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓘(ℝ).prod (𝓡 n)) ∞
      (collarGlueMap Φ.toOpenPartialHomeomorph ∘ Subtype.val :
        (𝓡∂ (n + 1)).interior W → Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued) := by
  have h := fun x ↦ (interiorCylinderDiffeomorph.isLocalDiffeomorph x).comp
    (hg := hl (interiorCylinderDiffeomorph (n := n) (W := W) x))
  rwa [coe_interiorCylinderDiffeomorph, comp_id, ← collarGlueMap_comp_subtypeVal] at h

omit [T2Space W] [CompactSpace W] in
/-- On the interior, the map from `W` into the gluing pulls back a form `θ` restricting to the
restriction of `α` on the interior piece to the restriction of `α`. -/
private theorem mpullback_collarGlueMap_comp_subtypeVal
    {Φ : PartialDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n))
      (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W) ∞}
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
      Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued]
    (hl : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
      Φ.toOpenPartialHomeomorph.glueInl)
    [IsManifold (𝓘(ℝ).prod (𝓡 n)) ∞ Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued]
    {θ : SmoothForm (𝓘(ℝ).prod (𝓡 n)) Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued ℝ 1}
    (hθ : SmoothForm.mpullback Φ.toOpenPartialHomeomorph.glueInl hl.contMDiff θ =
      SmoothForm.mpullback Subtype.val isLocalDiffeomorph_subtypeVal_cylinder.contMDiff α) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓘(ℝ).prod (𝓡 n))
        (collarGlueMap Φ.toOpenPartialHomeomorph ∘ Subtype.val :
          (𝓡∂ (n + 1)).interior W → Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued) θ.val =
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) Subtype.val α.val := by
  set D := interiorCylinderDiffeomorph (n := n) (W := W)
  have hD : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓘(ℝ).prod (𝓡 n)) D :=
    D.mdifferentiable (by simp)
  have h₁ : Φ.toOpenPartialHomeomorph.glueInl ∘ D = collarGlueMap Φ.toOpenPartialHomeomorph ∘
      Subtype.val := by
    rw [coe_interiorCylinderDiffeomorph, comp_id, collarGlueMap_comp_subtypeVal]
  have h₂ : (Subtype.val ∘ D : (𝓡∂ (n + 1)).interior W → W) = Subtype.val := by
    rw [coe_interiorCylinderDiffeomorph, comp_id]
  rw [← h₁, mpullback_comp hD (hl.mdifferentiable (by simp)),
    ← SmoothForm.coe_mpullback _ hl.contMDiff, hθ, SmoothForm.coe_mpullback,
    ← mpullback_comp hD (isLocalDiffeomorph_subtypeVal_cylinder.mdifferentiable (by simp)), h₂]

/-- The map from `W` into the gluing along the backward flow collar is smooth. Near a boundary
point it reads, through the flow-out of the boundary, as `(s, u) ↦ (-u, s)` into the cylinder. -/
private theorem contMDiff_collarGlueMap
    {Φ : PartialDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n))
      (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W) ∞}
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
      Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued]
    (hl : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
      Φ.toOpenPartialHomeomorph.glueInl)
    (hr : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
      Φ.toOpenPartialHomeomorph.glueInr)
    (hZ : IsOutwardPointingField Z) (hsource : Φ.source = Prod.fst ⁻¹' Iio 0)
    (he : ∀ p ∈ Φ.toOpenPartialHomeomorph.source,
      (Φ.toOpenPartialHomeomorph p : W) = forwardIntegralCurve (-Z) p.2 (-p.1)) :
    ContMDiff (𝓡∂ (n + 1)) (𝓘(ℝ).prod (𝓡 n)) ∞ (collarGlueMap Φ.toOpenPartialHomeomorph) := by
  intro x
  obtain ⟨x, rfl⟩ | ⟨a, rfl⟩ := exists_subtypeVal_interior_or_boundary (n := n) x
  · rw [← ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞) x).contMDiffAt_comp_iff
      le_rfl]
    exact (isLocalDiffeomorph_collarGlueMap_comp_subtypeVal hl).contMDiff x
  have hG : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡 n)) ∞
      fun q : (𝓡∂ (n + 1)).boundary W × EuclideanHalfSpace 1 ↦ (-(q.2.val 0), q.1) :=
    (((EuclideanSpace.proj (0 : Fin 1)).contDiff.contMDiff.comp
      ((𝓡∂ 1).contMDiff.comp contMDiff_snd)).neg).prodMk contMDiff_fst
  have hcomp : collarGlueMap Φ.toOpenPartialHomeomorph ∘
      (fun q : (𝓡∂ (n + 1)).boundary W × EuclideanHalfSpace 1 ↦
        forwardIntegralCurve (-Z) q.1 (q.2.val 0)) =
      Φ.toOpenPartialHomeomorph.glueInr ∘
        (fun q : (𝓡∂ (n + 1)).boundary W × EuclideanHalfSpace 1 ↦ (-(q.2.val 0), q.1)) :=
    funext fun q ↦ collarGlueMap_forwardIntegralCurve hsource he q.1 q.2.property
  have h := ((hZ.isLocalDiffeomorphAt_flowOut_zero a).contMDiffAt_comp_iff
    (g := collarGlueMap Φ.toOpenPartialHomeomorph) le_rfl).1
      (hcomp ▸ (hr.contMDiff.comp hG) _)
  rwa [EuclideanHalfSpace.val_zero_apply, forwardIntegralCurve_zero] at h

end GlueManifold

/-! ### The completion -/

section Completion

variable [Nonempty ((𝓡∂ (n + 1)).boundary W)] (hZ : IsOutwardPointingField Z)
  (hZα : RoughForm.interior Z (mextDeriv α.val) = α.val)

/-- The Liouville collar along which the completion is glued, chosen once and for all. -/
private noncomputable def completionCollar :
    PartialDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n))
      (ℝ × (𝓡∂ (n + 1)).boundary W) ((𝓡∂ (n + 1)).interior W) ∞ :=
  (exists_liouvilleCollar hZ hZα).choose

/-- **The boundary form of the completion** of a Liouville domain with boundary: the one-form `β`
on `∂W` such that the backward Liouville flow collar of the boundary pulls `α` back to `eᵗ β`. The
Liouville form of the completion is `eᵗ β` on its cylindrical end
(`TauCeti.IsOutwardPointingField.mpullback_liouvilleCompletionEnd`), and `β` is the restriction
`α|_{∂W}` (`TauCeti.IsOutwardPointingField.liouvilleCompletionBoundaryForm_eq_mpullback`). -/
noncomputable def IsOutwardPointingField.liouvilleCompletionBoundaryForm :
    SmoothForm (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ℝ 1 :=
  (exists_liouvilleCollar hZ hZα).choose_spec.choose

/-- The chosen collar has source `(-∞, 0) × ∂W`, is the backward flow of `Z`, leaves a compact
complement outside `(-1, 0) × ∂W`, and pulls the restriction of `α` back to `eᵗ β`. -/
private theorem completionCollar_spec :
    (completionCollar hZ hZα).source = Prod.fst ⁻¹' Iio 0 ∧
      (∀ p ∈ (completionCollar hZ hZα).toOpenPartialHomeomorph.source,
        ((completionCollar hZ hZα).toOpenPartialHomeomorph p : W) =
          forwardIntegralCurve (-Z) p.2 (-p.1)) ∧
      IsCompact (completionCollar hZ hZα '' (Prod.fst ⁻¹' Ioo (-1) 0))ᶜ ∧
      ∀ y ∈ (completionCollar hZ hZα).source,
        mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) (completionCollar hZ hZα)
          (SmoothForm.mpullback Subtype.val isLocalDiffeomorph_subtypeVal_cylinder.contMDiff
            α).val y = (hZ.liouvilleCompletionBoundaryForm hZα).symplectization.val y :=
  (exists_liouvilleCollar hZ hZα).choose_spec.choose_spec

/-- **The completion of a Liouville domain with boundary.** For a compact Hausdorff manifold `W`
with nonempty boundary, modelled on the half-space `𝓡∂ (n + 1)`, whose Liouville field `Z`,
`ι_Z dα = α`, points outward along the boundary, this is `W ∪ ([0, ∞) × ∂W)`: the interior of
`W` and the cylinder `ℝ × ∂W` glued along the backward Liouville flow collar of the boundary. It
is a smooth manifold modelled on `ℝ × ℝⁿ`, with the one-form
`TauCeti.IsOutwardPointingField.liouvilleCompletionForm` and the inclusion
`TauCeti.IsOutwardPointingField.liouvilleCompletionMap` of `W`. -/
def IsOutwardPointingField.liouvilleCompletion : Type u :=
  (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.toGlueData.glued

variable {hZ hZα}

/-- The topology of the completion of a Liouville domain with boundary, as a gluing. -/
@[instance_reducible]
noncomputable def IsOutwardPointingField.instTopologicalSpaceLiouvilleCompletion :
    TopologicalSpace (hZ.liouvilleCompletion hZα) :=
  inferInstanceAs
    (TopologicalSpace (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.toGlueData.glued)

attribute [instance] IsOutwardPointingField.instTopologicalSpaceLiouvilleCompletion

/-- The charts of the completion of a Liouville domain with boundary, modelled on `ℝ × ℝⁿ`: the
glued atlas of the interior of `W` and of the cylinder `ℝ × ∂W`. -/
@[instance_reducible]
noncomputable def IsOutwardPointingField.instChartedSpaceLiouvilleCompletion :
    ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin n))) (hZ.liouvilleCompletion hZα) :=
  (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.chartedSpace _

attribute [instance] IsOutwardPointingField.instChartedSpaceLiouvilleCompletion

/-- The completion of a Liouville domain with boundary is a smooth manifold. -/
theorem IsOutwardPointingField.isManifold_liouvilleCompletion :
    IsManifold (𝓘(ℝ).prod (𝓡 n)) ∞ (hZ.liouvilleCompletion hZα) :=
  (completionCollar hZ hZα).isManifold_glueData

attribute [instance] IsOutwardPointingField.isManifold_liouvilleCompletion

/-- The completion of a Liouville domain with boundary is Hausdorff. -/
theorem IsOutwardPointingField.t2Space_liouvilleCompletion :
    T2Space (hZ.liouvilleCompletion hZα) :=
  hZ.t2Space_glueData (completionCollar_spec hZ hZα).1 (completionCollar_spec hZ hZα).2.1

attribute [instance] IsOutwardPointingField.t2Space_liouvilleCompletion

/-! The completion `hZ.liouvilleCompletion hZα` is by definition the glued type
`(completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.toGlueData.glued`, and its registered
charts and manifold structure are by definition `glueData.chartedSpace` and
`(completionCollar hZ hZα).isManifold_glueData`. The private lemmas of the section `Glue` are
stated for the glued type, so the declarations below reinstall these two structures as local
instances (`letI`/`haveI`) and apply those lemmas: their statements agree with the ones for the
completion by unfolding these definitions. -/

variable (hZ hZα)

/-- **The Liouville form of the completion** of a Liouville domain with boundary: the primitive
`α` on the interior of `W`, and `eᵗ β` on the cylinder `ℝ × ∂W`, for the one-form
`β = TauCeti.IsOutwardPointingField.liouvilleCompletionBoundaryForm` on `∂W` such that the backward
Liouville flow collar pulls `α` back to `eᵗ β`. -/
noncomputable def IsOutwardPointingField.liouvilleCompletionForm :
    SmoothForm (𝓘(ℝ).prod (𝓡 n)) (hZ.liouvilleCompletion hZα) ℝ 1 :=
  -- The charts of the completion, unfolded to those of the gluing (see the note above).
  letI := (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.chartedSpace
    (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
  haveI := (completionCollar hZ hZα).isManifold_glueData
  (completionCollar hZ hZα).glueForm (completionCollar hZ hZα).isLocalDiffeomorph_glueInl
    (completionCollar hZ hZα).isLocalDiffeomorph_glueInr _
    (hZ.liouvilleCompletionBoundaryForm hZα).symplectization (completionCollar_spec hZ hZα).2.2.2

/-- **The inclusion of a Liouville domain with boundary into its completion**: an interior point
of `W` goes to itself, and a boundary point `s` to the point `(0, s)` of the cylinder `ℝ × ∂W`. -/
noncomputable def IsOutwardPointingField.liouvilleCompletionMap :
    W → hZ.liouvilleCompletion hZα :=
  collarGlueMap (completionCollar hZ hZα).toOpenPartialHomeomorph

/-- **The completion of a Liouville domain with boundary is a Liouville completion**: if `dα` is
nondegenerate, the image of `W` is a Liouville domain in the completion, for the differential of
its Liouville form, and the whole completion is the completion of that domain. -/
theorem IsOutwardPointingField.isLiouvilleCompletion_liouvilleCompletionForm
    (hα : SmoothTwoForm.IsNondegenerate (mextDerivₗ (𝓡∂ (n + 1)) 1 α)) :
    IsLiouvilleCompletion (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1 (hZ.liouvilleCompletionForm hZα))
      (hZ.liouvilleCompletionForm hZα) (range (hZ.liouvilleCompletionMap hZα)) := by
  obtain ⟨hsource, hΦ, hK, hαβ⟩ := completionCollar_spec hZ hZα
  have := hZ.t2Space_glueData hsource hΦ
  have hval := isLocalDiffeomorph_subtypeVal_cylinder (n := n) (W := W)
  have hα₁ : SmoothTwoForm.IsNondegenerate (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1
      (SmoothForm.mpullback Subtype.val hval.contMDiff α)) := by
    rw [SmoothForm.mextDerivₗ_mpullback]
    exact hα.isNondegenerate_mpullback_of_isLocalDiffeomorph hval
  have : CompactSpace ((𝓡∂ (n + 1)).boundary W) := isCompact_iff_compactSpace.1
    ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional (M := W)).isCompact
  -- The charts of the completion, unfolded to those of the gluing (see the note above).
  let := (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.chartedSpace
    (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
  have := (completionCollar hZ hZα).isManifold_glueData
  have h := PartialDiffeomorph.isLiouvilleCompletion_glueForm
    (hl := (completionCollar hZ hZα).isLocalDiffeomorph_glueInl)
    (hr := (completionCollar hZ hZα).isLocalDiffeomorph_glueInr) (hαβ := hαβ) hsource hα₁ hK
  rw [← range_collarGlueMap hsource] at h
  exact h

/-- The inclusion of a Liouville domain with boundary into its completion is a closed
embedding. -/
theorem IsOutwardPointingField.isClosedEmbedding_liouvilleCompletionMap :
    IsClosedEmbedding (hZ.liouvilleCompletionMap hZα) := by
  obtain ⟨hsource, hΦ, -, -⟩ := completionCollar_spec hZ hZα
  have := hZ.t2Space_glueData hsource hΦ
  exact (continuous_collarGlueMap hZ hsource hΦ).isClosedEmbedding (injective_collarGlueMap hsource)

/-- The inclusion of a Liouville domain with boundary into its completion is smooth. -/
theorem IsOutwardPointingField.contMDiff_liouvilleCompletionMap :
    ContMDiff (𝓡∂ (n + 1)) (𝓘(ℝ).prod (𝓡 n)) ∞ (hZ.liouvilleCompletionMap hZα) :=
  -- The charts of the completion, unfolded to those of the gluing (see the note above).
  letI := (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.chartedSpace
    (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
  contMDiff_collarGlueMap (completionCollar hZ hZα).isLocalDiffeomorph_glueInl
    (completionCollar hZ hZα).isLocalDiffeomorph_glueInr hZ (completionCollar_spec hZ hZα).1
    (completionCollar_spec hZ hZα).2.1

/-- On the interior of `W`, the inclusion of a Liouville domain with boundary into its completion
is a local diffeomorphism. -/
theorem IsOutwardPointingField.isLocalDiffeomorph_liouvilleCompletionMap_comp_subtypeVal :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓘(ℝ).prod (𝓡 n)) ∞
      (hZ.liouvilleCompletionMap hZα ∘ Subtype.val :
        (𝓡∂ (n + 1)).interior W → hZ.liouvilleCompletion hZα) :=
  -- The charts of the completion, unfolded to those of the gluing (see the note above).
  letI := (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.chartedSpace
    (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
  isLocalDiffeomorph_collarGlueMap_comp_subtypeVal
    (completionCollar hZ hZα).isLocalDiffeomorph_glueInl

/-- On the interior of `W`, the inclusion of a Liouville domain with boundary into its completion
pulls the Liouville form of the completion back to `α`. -/
theorem IsOutwardPointingField.mpullback_liouvilleCompletionMap_comp_subtypeVal :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓘(ℝ).prod (𝓡 n))
        (hZ.liouvilleCompletionMap hZα ∘ Subtype.val :
          (𝓡∂ (n + 1)).interior W → hZ.liouvilleCompletion hZα)
        (hZ.liouvilleCompletionForm hZα).val =
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) Subtype.val α.val :=
  -- The charts of the completion, unfolded to those of the gluing (see the note above).
  letI := (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.chartedSpace
    (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
  haveI := (completionCollar hZ hZα).isManifold_glueData
  mpullback_collarGlueMap_comp_subtypeVal (completionCollar hZ hZα).isLocalDiffeomorph_glueInl
    PartialDiffeomorph.mpullback_glueInl_glueForm

/-- **The cylindrical end of the completion** of a Liouville domain with boundary: the inclusion
of the cylinder `ℝ × ∂W`, whose part `(-∞, 0) × ∂W` is glued to the interior of `W` along the
backward Liouville flow collar. -/
noncomputable def IsOutwardPointingField.liouvilleCompletionEnd :
    ℝ × (𝓡∂ (n + 1)).boundary W → hZ.liouvilleCompletion hZα :=
  (completionCollar hZ hZα).toOpenPartialHomeomorph.glueInr

/-- The inclusion of the cylindrical end into the completion is an open embedding. -/
theorem IsOutwardPointingField.isOpenEmbedding_liouvilleCompletionEnd :
    IsOpenEmbedding (hZ.liouvilleCompletionEnd hZα) :=
  (completionCollar hZ hZα).toOpenPartialHomeomorph.isOpenEmbedding_glueInr

/-- The inclusion of the cylindrical end into the completion is a local diffeomorphism. -/
theorem IsOutwardPointingField.isLocalDiffeomorph_liouvilleCompletionEnd :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞ (hZ.liouvilleCompletionEnd hZα) :=
  -- The charts of the completion, unfolded to those of the gluing (see the note above).
  letI := (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.chartedSpace
    (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
  (completionCollar hZ hZα).isLocalDiffeomorph_glueInr

/-- **The Liouville form of the completion is `eᵗ β` on the cylindrical end**, for the boundary
form `β = TauCeti.IsOutwardPointingField.liouvilleCompletionBoundaryForm`. -/
theorem IsOutwardPointingField.mpullback_liouvilleCompletionEnd :
    SmoothForm.mpullback (hZ.liouvilleCompletionEnd hZα)
        (hZ.isLocalDiffeomorph_liouvilleCompletionEnd hZα).contMDiff
        (hZ.liouvilleCompletionForm hZα) =
      (hZ.liouvilleCompletionBoundaryForm hZα).symplectization :=
  -- The charts of the completion, unfolded to those of the gluing (see the note above).
  letI := (completionCollar hZ hZα).toOpenPartialHomeomorph.glueData.chartedSpace
    (ModelProd ℝ (EuclideanSpace ℝ (Fin n)))
  haveI := (completionCollar hZ hZα).isManifold_glueData
  PartialDiffeomorph.mpullback_glueInr_glueForm

/-- The inclusion of `W` into its completion sends a boundary point `s` to the point `(0, s)` of
the cylindrical end. -/
theorem IsOutwardPointingField.liouvilleCompletionMap_boundary
    (s : (𝓡∂ (n + 1)).boundary W) :
    hZ.liouvilleCompletionMap hZα s = hZ.liouvilleCompletionEnd hZα (0, s) :=
  collarGlueMap_subtypeVal_boundary s

/-- **The gluing rule of the completion**: the inclusion of `W` sends the point `φ₋ᵤ(s)` reached
from a boundary point `s` by the backward Liouville flow for time `u ≥ 0` to the point `(-u, s)`
of the cylindrical end. -/
theorem IsOutwardPointingField.liouvilleCompletionMap_forwardIntegralCurve
    (s : (𝓡∂ (n + 1)).boundary W) {u : ℝ} (hu : 0 ≤ u) :
    hZ.liouvilleCompletionMap hZα (forwardIntegralCurve (-Z) s u) =
      hZ.liouvilleCompletionEnd hZα (-u, s) :=
  collarGlueMap_forwardIntegralCurve (completionCollar_spec hZ hZα).1
    (completionCollar_spec hZ hZα).2.1 s hu

/-- The image of `W` in its completion is the complement of the open end `(0, ∞) × ∂W`. -/
theorem IsOutwardPointingField.range_liouvilleCompletionMap :
    range (hZ.liouvilleCompletionMap hZα) =
      (hZ.liouvilleCompletionEnd hZα '' (Prod.fst ⁻¹' Ioi 0))ᶜ :=
  range_collarGlueMap (completionCollar_spec hZ hZα).1

/-- **The inclusion of `W` into its completion pulls the Liouville form back to `α`**, on all of
`W`, boundary included. -/
@[simp]
theorem IsOutwardPointingField.mpullback_liouvilleCompletionMap :
    SmoothForm.mpullback (hZ.liouvilleCompletionMap hZα) (hZ.contMDiff_liouvilleCompletionMap hZα)
      (hZ.liouvilleCompletionForm hZα) = α := by
  -- Both are smooth forms, so it suffices that they agree on the dense interior, where the
  -- inclusion of the interior has invertible differential.
  refine SmoothBundleForm.eq_of_forall_mem_dense
    ((𝓡∂ (n + 1)).dense_interior (M := W) (n := ∞) (by simp)) fun x hx ↦ ?_
  have hval := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (M := W) (n := ∞)
  refine (mpullback_apply_eq_mpullback_apply_iff (x := (⟨x, hx⟩ : (𝓡∂ (n + 1)).interior W))
    (hval.isInvertible_mfderiv (by simp) _).surjective).1 ?_
  rw [SmoothForm.coe_mpullback, ← mpullback_comp_at ((hval.contMDiff.mdifferentiable (by simp)) _)
    ((hZ.contMDiff_liouvilleCompletionMap hZα).mdifferentiable (by simp) _)]
  exact congrFun (hZ.mpullback_liouvilleCompletionMap_comp_subtypeVal hZα) _

/-- **The boundary form of the completion is the restriction of `α` to the boundary**: the
Liouville form of the completion is `eᵗ α|_{∂W}` on its cylindrical end. -/
@[simp]
theorem IsOutwardPointingField.liouvilleCompletionBoundaryForm_eq_mpullback :
    hZ.liouvilleCompletionBoundaryForm hZα =
      SmoothForm.mpullback Subtype.val (isSmoothEmbedding_subtypeVal_boundary W).contMDiff α := by
  -- A boundary point `s` goes to the point `(0, s)` of the end, and the slice at height `0` pulls
  -- `eᵗ β` back to `β`.
  have hcomp : hZ.liouvilleCompletionMap hZα ∘ (Subtype.val : (𝓡∂ (n + 1)).boundary W → W) =
      hZ.liouvilleCompletionEnd hZα ∘ Prod.mk 0 :=
    funext (hZ.liouvilleCompletionMap_boundary hZα)
  have hend := congrArg (SmoothForm.mpullback (Prod.mk (0 : ℝ))
    (contMDiff_const.prodMk contMDiff_id)) (hZ.mpullback_liouvilleCompletionEnd hZα)
  rw [SmoothForm.mpullback_prodMk_symplectization, Real.exp_zero, one_smul] at hend
  have hW := congrArg (SmoothForm.mpullback Subtype.val
    (isSmoothEmbedding_subtypeVal_boundary W).contMDiff) (hZ.mpullback_liouvilleCompletionMap hZα)
  rw [← hend, ← hW]
  exact SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _ hcomp.symm _

end Completion

/-- **The completion of a Liouville domain with boundary.** Let `W` be a compact Hausdorff manifold
with nonempty boundary, modelled on the half-space `𝓡∂ (n + 1)`, and `α` a one-form on `W` with
nondegenerate exterior derivative whose Liouville field `Z`, `ι_Z dα = α`, points outward along
the boundary. Then there are a smooth manifold `M` modelled on `ℝ × ℝⁿ`, a one-form `θ` on `M`
and a map `j : W → M` such that

* the image of `W` is a Liouville domain in `M` for `dθ`, with primitive `θ`, and `M` is its
  completion (`TauCeti.IsLiouvilleCompletion`);
* `j` is smooth and a closed embedding;
* on the interior of `W`, `j` is a local diffeomorphism pulling `θ` back to `α`.

The completion `TauCeti.IsOutwardPointingField.liouvilleCompletion` with its Liouville form and
the inclusion of `W` is such a triple: `M` is `W ∪ ([0, ∞) × ∂W)`, glued along the backward
Liouville flow collar of the boundary, and on the cylinder `ℝ × ∂W` the form `θ` is `eᵗ β` for the
restriction `β = α|_{∂W}` of `α` to the boundary. -/
theorem IsOutwardPointingField.exists_isLiouvilleCompletion
    [Nonempty ((𝓡∂ (n + 1)).boundary W)] (hZ : IsOutwardPointingField Z)
    (hα : SmoothTwoForm.IsNondegenerate (mextDerivₗ (𝓡∂ (n + 1)) 1 α))
    (hZα : RoughForm.interior Z (mextDeriv α.val) = α.val) :
    ∃ (M : Type u) (_ : TopologicalSpace M)
      (_ : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin n))) M)
      (_ : IsManifold (𝓘(ℝ).prod (𝓡 n)) ∞ M) (_ : T2Space M)
      (θ : SmoothForm (𝓘(ℝ).prod (𝓡 n)) M ℝ 1) (j : W → M),
      IsLiouvilleCompletion (mextDerivₗ (𝓘(ℝ).prod (𝓡 n)) 1 θ) θ (range j) ∧
        IsClosedEmbedding j ∧ ContMDiff (𝓡∂ (n + 1)) (𝓘(ℝ).prod (𝓡 n)) ∞ j ∧
        IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓘(ℝ).prod (𝓡 n)) ∞
          (j ∘ Subtype.val : (𝓡∂ (n + 1)).interior W → M) ∧
        mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓘(ℝ).prod (𝓡 n))
            (j ∘ Subtype.val : (𝓡∂ (n + 1)).interior W → M) θ.val =
          mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) Subtype.val α.val :=
  ⟨hZ.liouvilleCompletion hZα, inferInstance, inferInstance, inferInstance, inferInstance,
    hZ.liouvilleCompletionForm hZα, hZ.liouvilleCompletionMap hZα,
    hZ.isLiouvilleCompletion_liouvilleCompletionForm hZα hα,
    hZ.isClosedEmbedding_liouvilleCompletionMap hZα, hZ.contMDiff_liouvilleCompletionMap hZα,
    hZ.isLocalDiffeomorph_liouvilleCompletionMap_comp_subtypeVal hZα,
    hZ.mpullback_liouvilleCompletionMap_comp_subtypeVal hZα⟩

end TauCeti
