/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tensor.Sum
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Dimension
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Cohomology of a tensor twist of a split projective bundle

Tensoring a finite split bundle by `𝒪(m)` shifts all summand degrees by `m`.
On the projective line this gives the dimension of the first cohomology group and
its precise vanishing threshold, including for the empty family of summands.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization TensorProduct TauCeti.ModuleTopology

namespace Projectivization

variable {ι : Type} [Fintype ι] (k : ι → ℤ) (m : ℤ)

/-- The analytic isomorphism shifting the degrees of a split bundle by `m` induces an
isomorphism from the cohomology of the actual tensor bundle in every degree. -/
def twistSumTensorCechIso (n q : ℕ) :
    holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (ProjectiveTensor ℂ (ι → ℂ) ℂ)
        (fun x : ℙ ℂ (Fin (n + 1) → ℂ) ↦ (twistSumCore k).Fiber x ⊗[ℂ] (twistCore m).Fiber x) q ≅
      holomorphicSectionCechCohomology 𝓘(ℂ, Fin n → ℂ) (ι → ℂ)
        (twistSumCore (𝕜 := ℂ) (n := n) (fun i ↦ k i + m)).Fiber q :=
  (sheafToPresheaf _ _ ⋙ Topology.cechCohomology _ (ModuleCat.{0} ℂ) q).mapIso
    (holomorphicSectionSheaf.isoOfLinearEquiv (fun x ↦ (twistSumTensorEquiv k m x).toLinearEquiv)
      ((twistSumTensorDiffeomorph (𝕜 := ℂ) (n := n) k m).contMDiff.congr fun p ↦
        (twistSumTensorDiffeomorph_apply k m p).symm)
      ((twistSumTensorDiffeomorph (𝕜 := ℂ) (n := n) k m).symm.contMDiff.congr fun p ↦
        (twistSumTensorDiffeomorph_symm_apply k m p).symm))

/-- Projection onto the summands of shifted degree at most `-2` identifies their biproduct
in first cohomology with the entire first cohomology of the tensor bundle. -/
def twistSumTensorCechOneIso :
    holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (ProjectiveTensor ℂ (ι → ℂ) ℂ)
        (fun x : ℙ ℂ (Fin 2 → ℂ) ↦ (twistSumCore k).Fiber x ⊗[ℂ] (twistCore m).Fiber x) 1 ≅
      ⨁ Subtype.restrict (fun i ↦ k i + m < -1) (fun i ↦
        holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) ℂ
          (twistCore (𝕜 := ℂ) (n := 1) (k i + m)).Fiber 1) := by
  classical
  refine twistSumTensorCechIso k m 1 1 ≪≫ twistSumCechIso 1 (fun i ↦ k i + m) 1 ≪≫ ?_
  exact (biproductSubtypeIsoOfIsZero _ (fun i ↦ k i + m < -1) fun i hi ↦
    isZero_holomorphicSectionCechCohomology_one_twistCore_of_neg_one_le _ (le_of_not_gt hi)).symm

/-- The component in a surviving summand is the cohomology map induced by projection
after identifying the tensor bundle with its shifted split model. -/
@[reassoc (attr := simp)]
theorem twistSumTensorCechOneIso_hom_π (i : {i // k i + m < -1}) :
    (twistSumTensorCechOneIso k m).hom ≫ biproduct.π _ i =
      (twistSumTensorCechIso k m 1 1).hom ≫
        (Topology.cechCohomology _ (ModuleCat.{0} ℂ) 1).map
          (twistSumSectionProj (n := 1) (fun j ↦ k j + m) i.val).hom := by
  classical
  simp [twistSumTensorCechOneIso]

open Classical in
/-- Inclusion of a surviving summand followed by the inverse splitting is induced by
its inclusion into the shifted split bundle. -/
@[reassoc (attr := simp)]
theorem ι_twistSumTensorCechOneIso_inv (i : {i // k i + m < -1}) :
    biproduct.ι _ i ≫ (twistSumTensorCechOneIso k m).inv =
      (Topology.cechCohomology _ (ModuleCat.{0} ℂ) 1).map
        (twistSumSectionSingle (n := 1) (fun j ↦ k j + m) i.val).hom ≫
          (twistSumTensorCechIso k m 1 1).inv := by
  classical
  simp [twistSumTensorCechOneIso]

/-- For a split bundle tensored by `𝒪(m)` on the projective line, each degree `k i`
contributes exactly `max(-k i - m - 1, 0)` to the first cohomology dimension. -/
@[simp]
theorem finrank_holomorphicSectionCechCohomology_one_twistSumTensor :
    Module.finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ)
      (ProjectiveTensor ℂ (ι → ℂ) ℂ)
      (fun x : ℙ ℂ (Fin 2 → ℂ) ↦ (twistSumCore k).Fiber x ⊗[ℂ] (twistCore m).Fiber x) 1) =
      ∑ i, (-(k i + m) - 1).toNat := by
  rw [(twistSumTensorCechIso k m 1 1).toLinearEquiv.finrank_eq,
    finrank_holomorphicSectionCechCohomology_one_twistSumCore]

/-- The first cohomology of a tensor twist of a finite split bundle on the projective line
vanishes exactly when the twist raises every summand degree to at least `-1`. -/
theorem isZero_holomorphicSectionCechCohomology_one_twistSumTensor_iff :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (ProjectiveTensor ℂ (ι → ℂ) ℂ)
      (fun x : ℙ ℂ (Fin 2 → ℂ) ↦ (twistSumCore k).Fiber x ⊗[ℂ] (twistCore m).Fiber x) 1) ↔
      ∀ i, -1 ≤ k i + m := by
  rw [(twistSumTensorCechIso k m 1 1).isZero_iff,
    isZero_holomorphicSectionCechCohomology_twistSumCore_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ModuleCat.isZero_iff_subsingleton, ← Module.finrank_zero_iff (R := ℂ),
    finrank_holomorphicSectionCechCohomology_one_twistCore]
  omega

end Projectivization
