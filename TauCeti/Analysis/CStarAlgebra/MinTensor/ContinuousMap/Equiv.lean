/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
import Mathlib.Analysis.RCLike.ContinuousMap
import TauCeti.Topology.PartitionOfUnity.Approximation

/-!
# `C(X) ⊗min B ≅ C(X, B)`

Let `X` be a compact Hausdorff space and `B` a unital C*-algebra. The minimal norm on
`C(X, ℂ) ⊗[ℂ] B` is the supremum norm of `f ⊗ b ↦ (x ↦ f x • b)`
(`TauCeti.minTensorNorm_eq_norm_continuousMapSMulTensorHom`). This file proves that the image of
the algebraic tensor product is dense in `C(X, B)`, so the minimal tensor product is `C(X, B)`:

* `TauCeti.denseRange_continuousMapSMulTensorHom`: every `g : C(X, B)` is a uniform limit of
  finite sums `Σᵢ ρᵢ • bᵢ` for partitions of unity `ρ` with each `ρᵢ` supported where `g` is
  close to `bᵢ` (`CompactlySupportedContinuousMap.exists_partitionOfUnity_dist_lt`);
* `TauCeti.MinTensorProduct.continuousMapEquiv`: the star isomorphism
  `C(X, ℂ) ⊗min B ≃⋆ₐ[ℂ] C(X, B)`, `f ⊗ b ↦ (x ↦ f x • b)`, natural in `B` for unital star
  homomorphisms (`TauCeti.MinTensorProduct.continuousMapEquiv_comp_map_right`) and in `X` for
  pullbacks along continuous maps (`TauCeti.MinTensorProduct.continuousMapEquiv_comp_map_left`);
* `TauCeti.MinTensorProduct.continuousMapProdEquiv`: for compact Hausdorff `X`, `Y`, the star
  isomorphism `C(X, ℂ) ⊗min C(Y, ℂ) ≃⋆ₐ[ℂ] C(X × Y, ℂ)`, the extension of
  `TauCeti.continuousMapTensorHom`, `f ⊗ g ↦ ((x, y) ↦ f x * g y)`.

This is the compact, unital case of `C₀(X) ⊗min A ≅ C₀(X, A)`.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.9.4.4.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra

universe u v w

namespace TauCeti

section Density

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {B : Type v}
  [NormedRing B] [NormedAlgebra ℂ B] [StarRing B] [StarModule ℂ B] [ContinuousStar B]

variable (X B) in
/-- **`C(X) ⊙ B` is dense in `C(X, B)`**: the image of `f ⊗ b ↦ (x ↦ f x • b)` is dense for
compact Hausdorff `X`. -/
theorem denseRange_continuousMapSMulTensorHom :
    DenseRange (continuousMapSMulTensorHom X B) := by
  refine Metric.denseRange_iff.2 fun g ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s, ρ, -, hρ⟩ := CompactlySupportedContinuousMap.exists_partitionOfUnity_dist_lt
    (CompactlySupportedContinuousMap.continuousMapEquiv g) (S := Set.univ) dense_univ
    (K := Set.univ) (by simp) hε2
  refine ⟨∑ i : s, ContinuousMap.realToRCLike ℂ (ρ i) ⊗ₜ (i.val.val : B), ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le hε2.le).2 fun x' ↦ ?_) (half_lt_self hε)
  have happ : continuousMapSMulTensorHom X B
      (∑ i : s, ContinuousMap.realToRCLike ℂ (ρ i) ⊗ₜ (i.val.val : B)) x' =
        ∑ i : s, ρ i x' • (i.val.val : B) := by
    rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [continuousMapSMulTensorHom_tmul_apply, ContinuousMap.realToRCLike_apply]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  rw [dist_eq_norm, happ]
  exact ρ.norm_sub_sum_smul_le g (fun i ↦ i.val.val) hε2.le
    (fun i x hx ↦ by simpa [dist_eq_norm] using (hρ i x hx).2.le) x'

end Density

namespace MinTensorProduct

open CStarTensorProduct

section Equiv

variable (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (B : Type v)
  [CStarAlgebra B]

/-- **`C(X) ⊗min B ≅ C(X, B)`** for compact Hausdorff `X` and a unital C*-algebra `B`: the
extension of `f ⊗ b ↦ (x ↦ f x • b)`. -/
def continuousMapEquiv : MinTensorProduct C(X, ℂ) B ≃⋆ₐ[ℂ] C(X, B) :=
  let f := continuousMapSMulTensorHom X B
  have hn : ∀ y, ‖f y‖ = minCStarTensorNorm C(X, ℂ) B y := fun y ↦ by
    rw [minCStarTensorNorm_apply, minTensorNorm_eq_norm_continuousMapSMulTensorHom]
  .ofBijective (extend f fun y ↦ (hn y).le)
    ⟨extend_injective f hn,
      extend_surjective f _ (denseRange_continuousMapSMulTensorHom X B)⟩

variable {X B}

/-- On the algebraic tensor product, `TauCeti.MinTensorProduct.continuousMapEquiv` is
`TauCeti.continuousMapSMulTensorHom`. -/
@[simp]
theorem continuousMapEquiv_of (y : C(X, ℂ) ⊗[ℂ] B) :
    continuousMapEquiv X B (of (minCStarTensorNorm C(X, ℂ) B) y) =
      continuousMapSMulTensorHom X B y :=
  extend_of (continuousMapSMulTensorHom X B) _ y

theorem continuousMapEquiv_of_tmul_apply (f : C(X, ℂ)) (b : B) (x : X) :
    continuousMapEquiv X B (of (minCStarTensorNorm C(X, ℂ) B) (f ⊗ₜ b)) x = f x • b := by
  rw [continuousMapEquiv_of, continuousMapSMulTensorHom_tmul_apply]

/-- **Naturality in `B`**: a unital star homomorphism on the right factor acts on `C(X, B)` by
composition. -/
theorem continuousMapEquiv_comp_map_right {B' : Type w} [CStarAlgebra B'] (ψ : B →⋆ₐ[ℂ] B') :
    (continuousMapEquiv X B').toNonUnitalStarAlgHom.comp
        (map (.id ℂ C(X, ℂ)) ψ.toNonUnitalStarAlgHom) =
      (ContinuousMap.compStarAlgHom X ψ (map_continuous ψ)).toNonUnitalStarAlgHom.comp
        (continuousMapEquiv X B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun f b ↦ by ext; simp [continuousMapSMulTensorHom_tmul_apply, map_smul]

/-- Pointwise form of `TauCeti.MinTensorProduct.continuousMapEquiv_comp_map_right`. -/
theorem continuousMapEquiv_map_right {B' : Type w} [CStarAlgebra B'] (ψ : B →⋆ₐ[ℂ] B')
    (u : MinTensorProduct C(X, ℂ) B) (x : X) :
    continuousMapEquiv X B' (map (.id ℂ C(X, ℂ)) ψ.toNonUnitalStarAlgHom u) x =
      ψ (continuousMapEquiv X B u x) :=
  DFunLike.congr_fun (DFunLike.congr_fun (continuousMapEquiv_comp_map_right ψ) u) x

/-- **Naturality in `X`**: pulling back along a continuous map `φ : Y → X` on the left factor
acts on `C(X, B)` by precomposition with `φ`. -/
theorem continuousMapEquiv_comp_map_left {Y : Type w} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (φ : C(Y, X)) :
    (continuousMapEquiv Y B).toNonUnitalStarAlgHom.comp
        (map (ContinuousMap.compStarAlgHom' ℂ ℂ φ).toNonUnitalStarAlgHom (.id ℂ B)) =
      (ContinuousMap.compStarAlgHom' ℂ B φ).toNonUnitalStarAlgHom.comp
        (continuousMapEquiv X B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun f b ↦ by ext; simp [continuousMapSMulTensorHom_tmul_apply]

/-- Pointwise form of `TauCeti.MinTensorProduct.continuousMapEquiv_comp_map_left`. -/
theorem continuousMapEquiv_map_left {Y : Type w} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (φ : C(Y, X)) (u : MinTensorProduct C(X, ℂ) B) (y : Y) :
    continuousMapEquiv Y B
        (map (ContinuousMap.compStarAlgHom' ℂ ℂ φ).toNonUnitalStarAlgHom (.id ℂ B) u) y =
      continuousMapEquiv X B u (φ y) :=
  DFunLike.congr_fun (DFunLike.congr_fun (continuousMapEquiv_comp_map_left φ) u) y

end Equiv

section Prod

variable (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (Y : Type v)
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- **`C(X) ⊗min C(Y) ≅ C(X × Y)`** for compact Hausdorff `X` and `Y`: the extension of
`TauCeti.continuousMapTensorHom`, `f ⊗ g ↦ ((x, y) ↦ f x * g y)`. -/
def continuousMapProdEquiv : MinTensorProduct C(X, ℂ) C(Y, ℂ) ≃⋆ₐ[ℂ] C(X × Y, ℂ) :=
  let f := continuousMapTensorHom ℂ X Y
  have hn : ∀ z, ‖f z‖ = minCStarTensorNorm C(X, ℂ) C(Y, ℂ) z := fun z ↦ by
    rw [minCStarTensorNorm_apply, minTensorNorm_continuousMap]
  .ofBijective (extend f fun z ↦ (hn z).le)
    ⟨extend_injective f hn, extend_surjective f _ denseRange_continuousMapTensorHom⟩

variable {X Y}

/-- On the algebraic tensor product, `TauCeti.MinTensorProduct.continuousMapProdEquiv` is
`TauCeti.continuousMapTensorHom`. -/
@[simp]
theorem continuousMapProdEquiv_of (z : C(X, ℂ) ⊗[ℂ] C(Y, ℂ)) :
    continuousMapProdEquiv X Y (of (minCStarTensorNorm C(X, ℂ) C(Y, ℂ)) z) =
      continuousMapTensorHom ℂ X Y z :=
  extend_of (continuousMapTensorHom ℂ X Y) _ z

theorem continuousMapProdEquiv_of_tmul_apply (f : C(X, ℂ)) (g : C(Y, ℂ)) (p : X × Y) :
    continuousMapProdEquiv X Y (of (minCStarTensorNorm C(X, ℂ) C(Y, ℂ)) (f ⊗ₜ g)) p =
      f p.1 * g p.2 := by
  rw [continuousMapProdEquiv_of, continuousMapTensorHom_tmul_apply]

end Prod

end MinTensorProduct

end TauCeti
