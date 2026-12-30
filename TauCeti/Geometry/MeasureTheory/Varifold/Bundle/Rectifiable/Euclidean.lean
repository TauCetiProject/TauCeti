/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.GrassmannBundle.Euclidean
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Rectifiable.IsRectifiable
public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.IsRectifiable

/-!
# Rectifiable varifolds on a Euclidean space, as varifolds on a Riemannian manifold

A Euclidean space `E` is a Riemannian manifold all of whose tangent spaces are `E`, so a point of
its Grassmann bundle is a pair of a point of `E` and a `k`-plane of `E`. This is the homeomorphism
`TauCeti.grassmannBundle.vectorSpaceHomeomorph : G_k(TE) ≃ₜ E × G(E, k)`.

Let `S ⊆ E` be countably `k`-rectifiable and `μHE[k]`-null-measurable. The homeomorphism carries the
part of `TauCeti.grassmannBundle.rectifiableVarifold`, the varifold `v(S, θ)` on the manifold `E`,
over an open set `W` to the varifold `Euclidean.rectifiableVarifold k W S θ` on `W`
(`TauCeti.grassmannBundle.map_vectorSpaceHomeomorph_restrict_rectifiableVarifold`), and its inverse
carries the latter back to the former
(`TauCeti.grassmannBundle.map_vectorSpaceHomeomorph_symm_rectifiableVarifold`). So the
predicates `IsRectifiable` and `IsIntegerRectifiable` for varifolds on a Riemannian manifold agree
with the Euclidean ones
(`TauCeti.grassmannBundle.isRectifiable_map_vectorSpaceHomeomorph_symm_iff` and
`TauCeti.grassmannBundle.isIntegerRectifiable_map_vectorSpaceHomeomorph_symm_iff`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §15 and §38.
-/

public section

noncomputable section

open Bundle Function Manifold MeasureTheory Measure Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {S : Set E} {θ : E → ℝ≥0∞}

/-- **Agreement with the Euclidean varifold.** Let `S ⊆ E` be countably `k`-rectifiable and
`μHE[k]`-null-measurable. Under the identification of `G_k(TE)` with `E × G(E, k)`, the part over an
open set `W` of the varifold `v(S, θ)` on the Riemannian manifold `E` is the varifold `v(S, θ)` on
`W`. -/
theorem map_vectorSpaceHomeomorph_restrict_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    ((rectifiableVarifold 𝓘(ℝ, E) k S θ).restrict (proj ⁻¹' W)).map (vectorSpaceHomeomorph E k) =
      (Euclidean.rectifiableVarifold k W S θ).map (Prod.map Subtype.val id) := by
  have hW := W.isOpen.measurableSet
  rcases isEmpty_or_nonempty (Euclidean.grassmannian ℝ E k) with hE | ⟨⟨P₀⟩⟩
  · rw [Measure.eq_zero_of_isEmpty (Measure.map _ _),
      Measure.eq_zero_of_isEmpty (Measure.map (Prod.map _ _) _)]
  obtain ⟨P, hPm, hP⟩ := hS.exists_measurable_isTangentPlaneField hSm P₀
  -- The same field, as a section of the Grassmann bundle.
  let P' (x : E) : Euclidean.grassmannian ℝ (TangentSpace 𝓘(ℝ, E) x) k :=
    ((fromTangentSpaceₗᵢ x).grassmannianCongr k).symm (P x)
  have hP'P (x : E) : fiberIncl E (TangentSpace 𝓘(ℝ, E) : E → Type _) k x (P' x) =
      (vectorSpaceHomeomorph E k).symm (x, P x) := (vectorSpaceHomeomorph_symm_apply x (P x)).symm
  have hP'm : Measurable fun x ↦ fiberIncl E (TangentSpace 𝓘(ℝ, E) : E → Type _) k x (P' x) := by
    simp only [hP'P]
    exact (vectorSpaceHomeomorph E k).symm.measurable.comp (measurable_id.prodMk hPm)
  have hP' : Manifold.IsTangentPlaneField 𝓘(ℝ, E) k S fun x ↦
      (P' x : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x).range := by
    refine (Manifold.isTangentPlaneField_iff_euclidean hS).2 (hP.congr (.of_forall fun x _ ↦ ?_))
    exact congrArg (fun A : E →L[ℝ] E ↦ A.range)
      (coe_grassmannianCongr_fromTangentSpaceₗᵢ_symm x (P x)).symm
  rw [restrict_rectifiableVarifold hS hSm hW,
    rectifiableVarifold_eq_map (hS.mono inter_subset_left) (hSm.inter hW.nullMeasurableSet) hP'm
      (hP'.mono inter_subset_left), Euclidean.rectifiableVarifold_eq_graphPlan hS hSm hPm hP,
    graphPlan_def, Measure.map_map (vectorSpaceHomeomorph E k).measurable hP'm,
    Measure.map_map (f := fun x : W ↦ (x, (P ∘ Subtype.val) x))
      (measurable_subtypeVal.prodMap measurable_id)
      (measurable_id.prodMk (hPm.comp measurable_subtypeVal))]
  have h₁ : vectorSpaceHomeomorph E k ∘
      (fun x ↦ fiberIncl E (TangentSpace 𝓘(ℝ, E) : E → Type _) k x (P' x)) =
        fun x ↦ (x, P x) := funext fun x ↦ by
    rw [Function.comp_apply, hP'P, Homeomorph.apply_symm_apply]
  have h₂ : (Prod.map Subtype.val id ∘ fun x : W ↦ (x, (P ∘ Subtype.val) x)) =
      (fun x ↦ (x, P x)) ∘ (Subtype.val : W → E) := rfl
  rw [h₁, h₂, ← Measure.map_map (g := fun x ↦ (x, P x)) (measurable_id.prodMk hPm)
    measurable_subtypeVal]
  refine congrArg (Measure.map _) (Eq.trans ?_ (map_comap_subtypeVal hW _).symm)
  rw [restrict_withDensity hW, Measure.restrict_restrict hW, inter_comm]

/-- The inclusion of `W × G(E, k)` in `G_k(TE)`. -/
private theorem measurableEmbedding_symm_comp :
    MeasurableEmbedding ((vectorSpaceHomeomorph E k).symm ∘
      Prod.map (Subtype.val : W → E) (id : Euclidean.grassmannian ℝ E k → _)) :=
  (vectorSpaceHomeomorph E k).symm.measurableEmbedding.comp
    ((W.isOpen.isOpenEmbedding_subtypeVal.prodMap .id).measurableEmbedding)

/-- Let `S ⊆ E` be countably `k`-rectifiable and `μHE[k]`-null-measurable. The Euclidean varifold
`v(S, θ)` on an open set `W`, carried to `G_k(TE)`, is the part over `W` of the varifold `v(S, θ)`
on the Riemannian manifold `E`. This is
`TauCeti.grassmannBundle.map_vectorSpaceHomeomorph_restrict_rectifiableVarifold` read in the other
direction. -/
theorem map_vectorSpaceHomeomorph_symm_rectifiableVarifold (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) :
    (Euclidean.rectifiableVarifold k W S θ).map ((vectorSpaceHomeomorph E k).symm ∘
      Prod.map Subtype.val id) =
        (rectifiableVarifold 𝓘(ℝ, E) k S θ).restrict (proj ⁻¹' W) := by
  rw [← Measure.map_map (vectorSpaceHomeomorph E k).symm.measurable
    (measurable_subtypeVal.prodMap measurable_id),
    ← map_vectorSpaceHomeomorph_restrict_rectifiableVarifold hS hSm,
    Measure.map_map (vectorSpaceHomeomorph E k).symm.measurable
      (vectorSpaceHomeomorph E k).measurable, Homeomorph.symm_comp_self, Measure.map_id]

/-- A varifold on `W` whose image in `G_k(TE)` is `v(S, θ)` is `v(S, θ)` on `W`. -/
private theorem eq_rectifiableVarifold_of_map_symm {V : Measure (W × Euclidean.grassmannian ℝ E k)}
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k])
    (h : V.map ((vectorSpaceHomeomorph E k).symm ∘ Prod.map Subtype.val id) =
      rectifiableVarifold 𝓘(ℝ, E) k S θ) : V = Euclidean.rectifiableVarifold k W S θ := by
  have he := measurableEmbedding_symm_comp (E := E) (k := k) (W := W)
  -- The image of `V` is carried by the planes over `W`.
  have hV : (V.map ((vectorSpaceHomeomorph E k).symm ∘ Prod.map Subtype.val id)).restrict
      (proj ⁻¹' (W : Set E)) =
        V.map ((vectorSpaceHomeomorph E k).symm ∘ Prod.map Subtype.val id) := by
    refine Measure.restrict_eq_self_of_ae_mem ((he.ae_map_iff).2 (.of_forall fun q ↦ ?_))
    rw [mem_preimage, Function.comp_apply, Prod.map_apply, vectorSpaceHomeomorph_symm_apply,
      proj_fiberIncl]
    exact q.1.property
  rw [← he.comap_map V, ← hV, h, ← map_vectorSpaceHomeomorph_symm_rectifiableVarifold hS hSm,
    he.comap_map]

/-- **Agreement of the notions of rectifiable varifold.** A varifold on an open subset `W` of a
Euclidean space `E` is rectifiable exactly when it is rectifiable as a varifold on the Riemannian
manifold `E`. -/
theorem isRectifiable_map_vectorSpaceHomeomorph_symm_iff
    {V : Measure (W × Euclidean.grassmannian ℝ E k)} :
    IsRectifiable (V.map ((vectorSpaceHomeomorph E k).symm ∘ Prod.map Subtype.val id)) ↔
      Euclidean.IsRectifiable V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨S, θ, hS, hSm, hθ, h⟩ := isRectifiable_iff.1 h
    exact Euclidean.isRectifiable_iff.2
      ⟨S, θ, hS, hSm, hθ, eq_rectifiableVarifold_of_map_symm hS hSm h⟩
  · obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := Euclidean.isRectifiable_iff.1 h
    rw [map_vectorSpaceHomeomorph_symm_rectifiableVarifold hS hSm]
    exact (isRectifiable_rectifiableVarifold hS hSm hθ).restrict W.isOpen.measurableSet

/-- **Agreement of the notions of integral varifold.** A varifold on an open subset `W` of a
Euclidean space `E` is integral exactly when it is integral as a varifold on the Riemannian manifold
`E`. -/
theorem isIntegerRectifiable_map_vectorSpaceHomeomorph_symm_iff
    {V : Measure (W × Euclidean.grassmannian ℝ E k)} :
    IsIntegerRectifiable (V.map ((vectorSpaceHomeomorph E k).symm ∘ Prod.map Subtype.val id)) ↔
      Euclidean.IsIntegerRectifiable V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨S, θ, hS, hSm, hθ, h⟩ := isIntegerRectifiable_iff.1 h
    exact Euclidean.isIntegerRectifiable_iff.2
      ⟨S, θ, hS, hSm, hθ, eq_rectifiableVarifold_of_map_symm hS hSm h⟩
  · obtain ⟨S, θ, hS, hSm, hθ, rfl⟩ := Euclidean.isIntegerRectifiable_iff.1 h
    rw [map_vectorSpaceHomeomorph_symm_rectifiableVarifold hS hSm]
    exact IsIntegerRectifiable.restrict (isIntegerRectifiable_iff.2 ⟨S, θ, hS, hSm, hθ, rfl⟩)
      W.isOpen.measurableSet

end TauCeti.grassmannBundle
