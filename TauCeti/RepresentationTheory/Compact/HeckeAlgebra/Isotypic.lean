/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Action
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# The compact-type idempotents project onto the isotypic components

Let `ρ` be a continuous locally finite representation of a compact group `G` on a vector space `V`
with no topology, over `ℝ` or `ℂ`. The Hecke algebra of `G` acts on `V`
(`Representation.IsContinuousGFinite.heckeAction`). For a finite-dimensional representation `σ`, the
values of `e_σ` lie in the `σ`-isotypic component of `V`, because integrating the action of `G`
against the matrix coefficients of a unitary `σ` gives intertwining maps from `σ` to `V`.

Over an algebraically closed field and for irreducible `σ`, the isotypic component is exactly the
set of vectors fixed by `e_σ`. For a finite set `S` of irreducible models the image of
`e_S = ∑_{σ ∈ S} e_σ` is the sum of the isotypic components of the types in `S`.

## Main statements

* `Representation.IsContinuousGFinite.integratedAction_matrixCoeff_apply_mem`: matrix coefficients
  of `σ` act with values in the `σ`-isotypic component.
* `Representation.IsContinuousGFinite.mem_isotypicComponent_iff_heckeAction_apply_eq_self`: the
  `σ`-isotypic component is the set of vectors fixed by `e_σ`.
* `Representation.IsContinuousGFinite.range_heckeAction_finiteTypeIdempotent`: the image of `e_S` is
  the sum of the isotypic components of the types in `S`.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33.1
  (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

open TauCeti ContRepresentation CompactHeckeAlgebra

namespace Representation.IsContinuousGFinite

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V}

/-- **Matrix coefficients of `σ` act with values in the `σ`-isotypic component**, for unitary `σ`:
the map `y ↦ ∫ g, ⟪σ g x, y⟫ • ρ g v` intertwines `σ` with `ρ`. -/
theorem integratedAction_matrixCoeff_apply_mem {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] {σ : ContRepresentation 𝕜 G W}
    (hρ : ρ.IsContinuousGFinite) (hσ : Continuous σ) (hu : σ.IsUnitary) (x y : W) (v : V) :
    hρ.integratedAction (matrixCoeff σ hσ x y) v ∈ ρ.isotypicComponent σ.toRepresentation := by
  let T : W →ₗ[𝕜] V :=
    { toFun y := hρ.integratedAction (matrixCoeff σ hσ x y) v
      map_add' := by simp
      map_smul' := by simp }
  refine apply_mem_isotypicComponent
    (T.intertwiningMap_of_isIntertwiningMap σ.toRepresentation ρ fun h w ↦ ?_) y
  refine hρ.integratedAction_apply_eq_iff.2 fun f ↦ ?_
  have hf := hρ.dual_integratedAction_apply (matrixCoeff σ hσ x w) v (f ∘ₗ ρ h)
  -- substitute `h⁻¹ * g` for `g`
  rw [← MeasureTheory.integral_mul_left_eq_self _ h⁻¹] at hf
  refine hf.trans (MeasureTheory.integral_congr_ae (.of_forall fun g ↦ ?_))
  have hw : matrixCoeff σ hσ x w (h⁻¹ * g) =
      matrixCoeff σ hσ x (toRepresentation 𝕜 G W σ h w) g := by
    rw [matrixCoeff_apply_mul_left hσ hu, inv_inv, toRepresentation_apply]
  simp only [hw, LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

variable [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {σ : ContRepresentation 𝕜 G W}

/-- The values of `e_σ` lie in the `σ`-isotypic component. -/
theorem heckeAction_compactTypeIdempotent_apply_mem (hρ : ρ.IsContinuousGFinite)
    (hσ : Continuous σ) (v : V) :
    hρ.heckeAction (compactTypeIdempotent σ hσ) v ∈ ρ.isotypicComponent σ.toRepresentation := by
  obtain ⟨e, hu⟩ := exists_isUnitary_congr_euclideanSpace σ hσ
  have hτ := ContinuousLinearEquiv.continuous_congr e hσ
  obtain ⟨φ⟩ := ContRepresentation.nonempty_equiv_iff.1 ⟨σ.congrEquiv e⟩
  have hle : ρ.isotypicComponent (ContinuousLinearEquiv.congr e σ).toRepresentation ≤
      ρ.isotypicComponent σ.toRepresentation := by
    refine (isotypicComponent_le_iff _ _).2 fun f ↦ ?_
    rintro _ ⟨w, rfl⟩
    simpa using apply_mem_isotypicComponent (f.comp φ.toIntertwiningMap) (φ.symm w)
  rw [compactTypeIdempotent_eq_of_equiv hσ hτ φ, heckeAction_eq_integratedAction,
    toContinuousMap_compactTypeIdempotent, isotypicKernel_eq_smul_star_character,
    star_character _ hτ (stdOrthonormalBasis 𝕜 _)]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  exact hle <| Submodule.smul_mem _ _ <| sum_mem fun i _ ↦
    hρ.integratedAction_matrixCoeff_apply_mem hτ hu _ _ v

/-- **The `σ`-isotypic component is the set of vectors fixed by `e_σ`**, for irreducible `σ` over an
algebraically closed field. -/
theorem mem_isotypicComponent_iff_heckeAction_apply_eq_self [IsAlgClosed 𝕜]
    (hρ : ρ.IsContinuousGFinite) (hσ : Continuous σ) (hirr : σ.toRepresentation.IsIrreducible)
    {v : V} : v ∈ ρ.isotypicComponent σ.toRepresentation ↔
      hρ.heckeAction (compactTypeIdempotent σ hσ) v = v := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ hρ.heckeAction_compactTypeIdempotent_apply_mem hσ v⟩
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  have : IsScalarTower ℝ 𝕜 W := .restrictScalars _ _ _
  suffices ρ.isotypicComponent σ.toRepresentation ≤
      LinearMap.eqLocus (hρ.heckeAction (compactTypeIdempotent σ hσ)) .id from this hv
  refine (ρ.isotypicComponent_le_iff _).2 fun f ↦ ?_
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_eqLocus, heckeAction_eq_integratedAction,
    hρ.integratedAction_apply_of_intertwines hσ (T := f.toLinearMap)
      fun g x ↦ f.isIntertwining _ _ g x]
  simp [integratedOperator_isotypicKernel_self σ hσ hirr]

variable {ι : Type*} {models : ι → IrrepModel 𝕜 G}

/-- The image of `e_S` is contained in the sum of the isotypic components of the types in `S`. -/
theorem range_heckeAction_finiteTypeIdempotent_le (hρ : ρ.IsContinuousGFinite) (S : Finset ι) :
    LinearMap.range (hρ.heckeAction (finiteTypeIdempotent models S)) ≤
      ⨆ i ∈ S, ρ.isotypicComponent (models i).rep.toRepresentation := by
  rintro _ ⟨v, rfl⟩
  rw [finiteTypeIdempotent_def, map_sum, LinearMap.sum_apply]
  exact sum_mem fun i hi ↦ Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem hi <|
    hρ.heckeAction_compactTypeIdempotent_apply_mem _ v

/-- **The image of `e_S` is the sum of the isotypic components of the types in `S`**, over an
algebraically closed field. -/
theorem range_heckeAction_finiteTypeIdempotent [IsAlgClosed 𝕜] (hρ : ρ.IsContinuousGFinite)
    (S : Finset ι) :
    LinearMap.range (hρ.heckeAction (finiteTypeIdempotent models S)) =
      ⨆ i ∈ S, ρ.isotypicComponent (models i).rep.toRepresentation := by
  refine (hρ.range_heckeAction_finiteTypeIdempotent_le S).antisymm (iSup₂_le fun i hi v hv ↦ ?_)
  -- `e_σ = e_S * a` for `σ` in `S`
  obtain ⟨a, ha⟩ := exists_finiteTypeIdempotent_mul_eq_of_subset models
    (Finset.singleton_subset_iff.2 hi)
  rw [finiteTypeIdempotent_singleton] at ha
  refine ⟨hρ.heckeAction a v, ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, ha]
  exact (hρ.mem_isotypicComponent_iff_heckeAction_apply_eq_self _ (models i).isIrreducible).1 hv

end Representation.IsContinuousGFinite
