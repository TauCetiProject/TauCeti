/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Bivector
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The sharp map of a bivector field as a bundle map

A bivector field `π` on a finite-dimensional manifold `M` defines a smooth bundle map
`π♯ : T*M → TM` with `β(π♯α) = π(α, β)`, the map `TauCeti.MultivectorField.sharpBundleMap`. On
covector fields it is `TauCeti.MultivectorField.sharp`. It determines `π`
(`TauCeti.MultivectorField.sharpBundleMap_injective`), and it is invertible at a point exactly
when `π` is nondegenerate there (`TauCeti.MultivectorField.isInvertible_sharpBundleMap_iff`). As for
multivector fields, `M` need only be a `C^1` manifold.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open FiberBundle (trivializationAt)
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

local notation "Ω¹" => Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯

namespace MultivectorField

/-- The sharp map of a bivector field at a point `x`: the covector `α` goes to the vector on which
every covector `β` takes the value `π(α, β)`. -/
private def sharpAt (π : MultivectorField I M 2) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  (bundleDoubleDualEquiv (𝕜 := ℝ) (F := E) (TangentSpace I : M → Type _) x).symm ∘L
    (π x).toAlternatingMap.toMultilinearMap.toBilinMap.toContinuousBilinearMap

private theorem apply_sharpAt_apply (π : MultivectorField I M 2) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : β (π.sharpAt x α) = π x ![α, β] := by
  simp [sharpAt]

private theorem sharpAt_apply (π : MultivectorField I M 2) (α : Ω¹) (x : M) :
    π.sharpAt x (α x) = π.sharp α x := by
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun β ↦ ?_
  rw [apply_sharpAt_apply, apply_sharp_apply]

/-- The coordinate expression of the sharp map at a point depends linearly on the coordinate
expression of the bivector field: it is its flat map, followed by the identification of the model
space with its double dual. -/
private theorem inCoordinates_sharpAt (π : MultivectorField I M 2) (x₀ x : M) :
    ContinuousLinearMap.inCoordinates (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) E
        (TangentSpace I : M → Type _) x₀ x x₀ x (π.sharpAt x) =
      (inclusionInDoubleDualEquiv ℝ E).symm.toContinuousLinearMap ∘L
        ContinuousAlternatingMap.flatL ℝ (E →L[ℝ] ℝ) ℝ
          (ContinuousAlternatingMap.inCoordinates (E →L[ℝ] ℝ) ℝ
            (E₁ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (E₂ := Bundle.Trivial M ℝ)
            x₀ x x₀ x (π x)) := by
  ext α : 1
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun β ↦ ?_
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let e' := trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀
  -- The dual frame turns `β`, evaluated in coordinates, into a covector at `x`.
  have hβ (v : TangentSpace I x) : β (e.continuousLinearMapAt ℝ x v) = e'.symmL ℝ x β v :=
    congr($(dual_trivializationAt_symmL_apply (TangentSpace I : M → Type _) x₀ x β) v).symm
  have hv : (fun i ↦ e'.symmL ℝ x (![α, β] i)) = ![e'.symmL ℝ x α, e'.symmL ℝ x β] :=
    Matrix.comp_vec2 (e'.symmL ℝ x) α β
  calc β (e.continuousLinearMapAt ℝ x (π.sharpAt x (e'.symmL ℝ x α)))
      = π x ![e'.symmL ℝ x α, e'.symmL ℝ x β] := by rw [hβ, apply_sharpAt_apply]
    _ = _ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        apply_inclusionInDoubleDualEquiv_symm, ContinuousAlternatingMap.flatL_apply_apply, ← hv]
      simp [ContinuousAlternatingMap.inCoordinates, Function.comp_def, e']

private theorem contMDiff_sharpAt (π : MultivectorField I M 2) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞ fun x ↦
      TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) x (π.sharpAt x) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [inCoordinates_sharpAt]
  -- Naming these instances keeps the nested spaces of linear maps within the search budget.
  let : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  let : NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  exact contMDiffAt_const.clm_comp
    ((ContinuousAlternatingMap.flatL ℝ (E →L[ℝ] ℝ) ℝ).contDiff.comp_contMDiffAt
      ((contMDiffAt_continuousAlternatingMap_bundle _).1 (π.contMDiff x₀)).2)

/-- The sharp map `π♯` of a bivector field `π`, as a smooth bundle map from the cotangent bundle to
the tangent bundle: `β(π♯α) = π(α, β)` for covectors `α`, `β` at a point. On covector fields it is
`TauCeti.MultivectorField.sharp`. -/
def sharpBundleMap (π : MultivectorField I M 2) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] E,
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x⟯ :=
  ⟨π.sharpAt, π.contMDiff_sharpAt⟩

variable (π : MultivectorField I M 2)

/-- A covector `β` takes `π♯α` to `π(α, β)`. -/
@[simp]
theorem apply_sharpBundleMap_apply (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    β (π.sharpBundleMap x α) = π x ![α, β] :=
  π.apply_sharpAt_apply x α β

/-- On the value of a covector field, the bundle map `π♯` is the value of the vector field `π♯α`. -/
@[simp]
theorem sharpBundleMap_apply (α : Ω¹) (x : M) : π.sharpBundleMap x (α x) = π.sharp α x :=
  π.sharpAt_apply α x

/-- A bundle map `T` with `β(T α) = π(α, β)` for all covectors is the sharp map of `π`. -/
private theorem sharpBundleMap_eq_of_forall {π : MultivectorField I M 2}
    {T : Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] E,
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x⟯}
    (h : ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ), β (T x α) = π x ![α, β]) :
    π.sharpBundleMap = T := by
  ext x α
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun β ↦ ?_
  rw [apply_sharpBundleMap_apply, h]

/-- The sharp map of the zero bivector field vanishes. -/
@[simp]
theorem zero_sharpBundleMap : (0 : MultivectorField I M 2).sharpBundleMap = 0 :=
  sharpBundleMap_eq_of_forall fun x α β ↦ by simp

@[simp]
theorem add_sharpBundleMap (π σ : MultivectorField I M 2) :
    (π + σ).sharpBundleMap = π.sharpBundleMap + σ.sharpBundleMap :=
  sharpBundleMap_eq_of_forall fun x α β ↦ by simp

/-- Multiplying a bivector field by a smooth function multiplies its sharp map by that function. -/
@[simp]
theorem smul_sharpBundleMap (u : C^∞⟮I, M; ℝ⟯) :
    (u • π).sharpBundleMap = u • π.sharpBundleMap :=
  sharpBundleMap_eq_of_forall fun x α β ↦ by simp

/-- Multiplying a bivector field by a real scalar multiplies its sharp map by that scalar. -/
@[simp]
theorem const_smul_sharpBundleMap (c : ℝ) : (c • π).sharpBundleMap = c • π.sharpBundleMap :=
  sharpBundleMap_eq_of_forall fun x α β ↦ by simp

@[simp]
theorem neg_sharpBundleMap : (-π).sharpBundleMap = -π.sharpBundleMap :=
  sharpBundleMap_eq_of_forall fun x α β ↦ by simp

@[simp]
theorem sub_sharpBundleMap (π σ : MultivectorField I M 2) :
    (π - σ).sharpBundleMap = π.sharpBundleMap - σ.sharpBundleMap :=
  sharpBundleMap_eq_of_forall fun x α β ↦ by simp

/-- A bivector field is determined by its sharp map. -/
theorem sharpBundleMap_injective :
    Function.Injective (sharpBundleMap : MultivectorField I M 2 → _) := by
  intro π σ h
  ext x v
  rw [← FinVec.etaExpand_eq v]
  exact (π.apply_sharpBundleMap_apply x (v 0) (v 1)).symm.trans
    (h ▸ σ.apply_sharpBundleMap_apply x (v 0) (v 1))

/-- A bivector field is zero exactly when its sharp map is zero. -/
@[simp]
theorem sharpBundleMap_eq_zero_iff : π.sharpBundleMap = 0 ↔ π = 0 := by
  rw [← zero_sharpBundleMap, sharpBundleMap_injective.eq_iff]

/-- The sharp map of a bivector field `π` is invertible at a point `x` exactly when `π` is
nondegenerate there: only the zero covector pairs to zero with every covector. -/
theorem isInvertible_sharpBundleMap_iff (x : M) :
    (π.sharpBundleMap x).IsInvertible ↔
      ∀ α : TangentSpace I x →L[ℝ] ℝ, (∀ β, π x ![α, β] = 0) → α = 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  have hker (α : TangentSpace I x →L[ℝ] ℝ) :
      π.sharpBundleMap x α = 0 ↔ ∀ β, π x ![α, β] = 0 := by
    rw [SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ)]
    simp only [apply_sharpBundleMap_apply]
  rw [ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    ContinuousLinearMap.dual_finrank_eq, injective_iff_map_eq_zero]
  simp only [hker]

end MultivectorField

end TauCeti
