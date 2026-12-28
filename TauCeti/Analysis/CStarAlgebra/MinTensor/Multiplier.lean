/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Unital
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Idealizer
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Multipliers on the minimal tensor product

The canonical unital homomorphism `multiplierMap` from `M(A) ⊗min M(B)` to `M(A ⊗min B)`
allows a pair of unitary multipliers to act on the tensor product even when neither algebra
has a unit. It is the map of the ideal extension (`NonUnitalStarAlgHom.idealToMultiplier`)
obtained by tensoring the two canonical inclusions. The closed range argument follows
`TauCeti.MaxTensorProduct.mul_mem_range_map_starAlgHom` for the maximal tensor product.
-/

public section

noncomputable section

open TensorProduct
open scoped MultiplierAlgebra CStarAlgebra

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Tensoring two star homomorphisms with ideal ranges gives a map with ideal range. -/
theorem mul_map_mem_range {D E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
    {ι : A →⋆ₙₐ[ℂ] D} {κ : B →⋆ₙₐ[ℂ] E}
    (hι : ∀ d a, d * ι a ∈ Set.range ι) (hκ : ∀ e b, e * κ b ∈ Set.range κ)
    (x : MinTensorProduct D E) (y : MinTensorProduct A B) :
    x * map ι κ y ∈ Set.range (map ι κ) := by
  have hc := (map ι κ).isClosed_setRange
  refine induction_on x (hc.preimage (continuous_id.mul continuous_const)) fun v ↦ ?_
  refine induction_on y (hc.preimage (continuous_const.mul (map_continuous (map ι κ)))) fun w ↦ ?_
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' =>
    rw [map_add, add_mul]
    exact (map ι κ).range.add_mem hv hv'
  | tmul d e =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, map_add, mul_add]
      exact (map ι κ).range.add_mem hw hw'
    | tmul a b =>
      obtain ⟨a', ha⟩ := hι d a
      obtain ⟨b', hb⟩ := hκ e b
      exact ⟨of _ (a' ⊗ₜ b'), by
        rw [map_of_tmul, map_of_tmul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ha, hb]⟩

open DoubleCentralizer

private theorem mul_map_coeHom_mem_range (x : MinTensorProduct 𝓜(ℂ, A) 𝓜(ℂ, B))
    (y : MinTensorProduct A B) :
    x * map (coeHom (𝕜 := ℂ)) (coeHom (𝕜 := ℂ)) y ∈
      Set.range (map (coeHom (𝕜 := ℂ) (A := A)) (coeHom (𝕜 := ℂ) (A := B))) :=
  mul_map_mem_range (fun m a ↦ ⟨m.fst a, (mul_coe_eq_coe_fst m a).symm⟩)
    (fun n b ↦ ⟨n.fst b, (mul_coe_eq_coe_fst n b).symm⟩) x y

variable (A B) in
/-- The canonical unital star homomorphism `M(A) ⊗min M(B) → M(A ⊗min B)`. -/
def multiplierMap :
    MinTensorProduct 𝓜(ℂ, A) 𝓜(ℂ, B) →⋆ₐ[ℂ] 𝓜(ℂ, MinTensorProduct A B) :=
  let ι := map (coeHom (𝕜 := ℂ) (A := A)) (coeHom (𝕜 := ℂ) (A := B))
  have hi : Function.Injective ι := map_injective coe_injective coe_injective
  let f := ι.idealToMultiplier hi mul_map_coeHom_mem_range
  have h1 : f 1 = 1 := DoubleCentralizer.ext_fst fun a ↦
    hi (by simp [f, ι])
  { __ := f
    map_one' := h1
    commutes' r := by
      rw [NonUnitalAlgHom.toFun_eq_coe, NonUnitalStarAlgHom.coe_toNonUnitalAlgHom,
        Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one] }

/-- On the image of `A ⊗min B`, the canonical homomorphism is the multiplier inclusion. -/
@[simp]
theorem multiplierMap_map_coeHom (x : MinTensorProduct A B) :
    multiplierMap A B (map (coeHom (𝕜 := ℂ)) (coeHom (𝕜 := ℂ)) x) =
      (x : 𝓜(ℂ, MinTensorProduct A B)) :=
  NonUnitalStarAlgHom.idealToMultiplier_apply_map
    (map_injective coe_injective coe_injective) mul_map_coeHom_mem_range x

/-- The left action of a tensor of multipliers on elementary tensors. -/
@[simp]
theorem multiplierMap_of_tmul_fst (m : 𝓜(ℂ, A)) (n : 𝓜(ℂ, B)) (a : A) (b : B) :
    (multiplierMap A B (of _ (m ⊗ₜ n))).fst (of _ (a ⊗ₜ b)) =
      of (minCStarTensorNorm A B) (m.fst a ⊗ₜ n.fst b) := by
  apply map_injective (φ := coeHom (𝕜 := ℂ)) (ψ := coeHom (𝕜 := ℂ)) coe_injective coe_injective
  refine (NonUnitalStarAlgHom.map_idealToMultiplier_fst
    (map_injective coe_injective coe_injective) mul_map_coeHom_mem_range
    (of _ (m ⊗ₜ n)) _).trans ?_
  rw [map_of_tmul, map_of_tmul, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul]
  simp only [coeHom_apply, mul_coe_eq_coe_fst]

/-- The right action of a tensor of multipliers on elementary tensors. -/
@[simp]
theorem multiplierMap_of_tmul_snd (m : 𝓜(ℂ, A)) (n : 𝓜(ℂ, B)) (a : A) (b : B) :
    (multiplierMap A B (of _ (m ⊗ₜ n))).snd (of _ (a ⊗ₜ b)) =
      of (minCStarTensorNorm A B) (m.snd a ⊗ₜ n.snd b) := by
  apply map_injective (φ := coeHom (𝕜 := ℂ)) (ψ := coeHom (𝕜 := ℂ)) coe_injective coe_injective
  refine (NonUnitalStarAlgHom.map_idealToMultiplier_snd
    (map_injective coe_injective coe_injective) mul_map_coeHom_mem_range
    (of _ (m ⊗ₜ n)) _).trans ?_
  rw [map_of_tmul, map_of_tmul, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul]
  simp only [coeHom_apply, coe_mul_eq_coe_snd]

end TauCeti.MinTensorProduct
