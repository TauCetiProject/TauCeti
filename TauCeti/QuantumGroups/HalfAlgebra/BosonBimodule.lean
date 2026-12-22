/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Basic

/-!
# The half algebra as a bimodule over the quantum boson algebra of a simple root

Let `f` be Lusztig's half algebra over a field for a symmetric bicharacter `χ`, and let `i` be an
index with `χ i i = p⁻²`. Left and right multiplication by `θᵢ`, the skew derivatives `Lᵢ` and `Rᵢ`,
and the scaling `θⱼ ↦ χ i j θⱼ` make `f` a `TauCeti.BosonBimodule` with parameter `p`.

For a Cartan datum, Kashiwara's bicharacter `q^(-(αᵢ, αⱼ))` has `p = qᵢ`, and Lusztig's
`q^((αᵢ, αⱼ))` has `p = qᵢ⁻¹`.
-/

public section

noncomputable section

namespace TauCeti

variable {K I : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)

/-- Multiplication by `θᵢ` on the two sides and the skew derivatives `Lᵢ`, `Rᵢ` make the half
algebra a bimodule over the boson algebra with parameter `p`, when `χ i i = p⁻²`. -/
@[expose, simps]
def halfBosonBimodule {p : K} (i : I) (hp : χ i i = p ^ (-2 : ℤ)) :
    BosonBimodule p (Half χ hχ) where
  mulLeft := LinearMap.mulLeft K (halfGenerator χ hχ i)
  mulRight := LinearMap.mulRight K (halfGenerator χ hχ i)
  removeLeft := (halfRemove χ hχ i).toLinearMap
  removeRight := halfRemoveRight χ hχ i
  scale := (halfScale χ hχ (χ i)).toLinearMap
  removeLeft_mulLeft x := by simp [SigmaDerivation.leibniz, hp, add_comm]
  removeRight_mulRight x := by simp [halfRemoveRight_mul, hp]
  removeLeft_mulRight x := by simp [SigmaDerivation.leibniz, add_comm]
  removeRight_mulLeft x := by simp [halfRemoveRight_mul]
  mulLeft_mulRight x := by simp [mul_assoc]
  removeLeft_removeRight x := by simp [halfRemove_halfRemoveRight]
  scale_mulLeft x := by simp [hp]
  scale_mulRight x := by simp [hp]
  removeLeft_scale x := by simp [halfRemove_halfScale, hp]
  removeRight_scale x := by simp [halfRemoveRight_halfScale, hp]

end TauCeti
