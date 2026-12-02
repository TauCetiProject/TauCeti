/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.ZeroAtInfty
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry

/-!
# `C₀(X) ⊗min C₀(Y) ≅ C₀(X × Y)`

For a locally compact Hausdorff space `X`, a topological space `Y` and a C*-algebra `B`, the
minimal tensor product `C₀(X) ⊗min C₀(Y, B)` is `C₀(X × Y, B)`: compose
`TauCeti.MinTensorProduct.zeroAtInftyEquiv : C₀(X) ⊗min C₀(Y, B) ≅ C₀(X, C₀(Y, B))` with uncurrying
`ZeroAtInftyContinuousMap.uncurryStarAlgEquiv : C₀(X, C₀(Y, B)) ≅ C₀(X × Y, B)`. On elementary
tensors it is `f ⊗ g ↦ ((x, y) ↦ f x • g y)`. For `B = ℂ` this is
`C₀(X) ⊗min C₀(Y) ≅ C₀(X × Y)`, `f ⊗ g ↦ ((x, y) ↦ f x * g y)`, the locally compact form of
`TauCeti.MinTensorProduct.continuousMapProdEquiv`.

## Main declarations

* `TauCeti.MinTensorProduct.zeroAtInftyProdEquiv`, `zeroAtInftyProdEquiv_of_tmul_apply`.
* `TauCeti.MinTensorProduct.zeroAtInftyProdEquivComplex`,
  `zeroAtInftyProdEquivComplex_of_tmul_apply`.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.9.4.4.
-/

public section

noncomputable section

open TensorProduct
open scoped ZeroAtInfty

universe u v w

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (Y : Type v)
  [TopologicalSpace Y] (B : Type w) [NonUnitalCStarAlgebra B]

/-- **`C₀(X) ⊗min C₀(Y, B) ≅ C₀(X × Y, B)`**, `f ⊗ g ↦ ((x, y) ↦ f x • g y)`. -/
def zeroAtInftyProdEquiv : MinTensorProduct C₀(X, ℂ) C₀(Y, B) ≃⋆ₐ[ℂ] C₀(X × Y, B) :=
  (zeroAtInftyEquiv X C₀(Y, B)).trans (ZeroAtInftyContinuousMap.uncurryStarAlgEquiv X Y B)

variable {X Y B}

theorem zeroAtInftyProdEquiv_of_tmul_apply (f : C₀(X, ℂ)) (g : C₀(Y, B)) (p : X × Y) :
    zeroAtInftyProdEquiv X Y B (of (minCStarTensorNorm C₀(X, ℂ) C₀(Y, B)) (f ⊗ₜ g)) p =
      f p.1 • g p.2 := by
  simp [zeroAtInftyProdEquiv]

variable (X Y)

/-- **`C₀(X) ⊗min C₀(Y) ≅ C₀(X × Y)`**, `f ⊗ g ↦ ((x, y) ↦ f x * g y)`. -/
def zeroAtInftyProdEquivComplex : MinTensorProduct C₀(X, ℂ) C₀(Y, ℂ) ≃⋆ₐ[ℂ] C₀(X × Y, ℂ) :=
  zeroAtInftyProdEquiv X Y ℂ

variable {X Y}

theorem zeroAtInftyProdEquivComplex_of_tmul_apply (f : C₀(X, ℂ)) (g : C₀(Y, ℂ)) (p : X × Y) :
    zeroAtInftyProdEquivComplex X Y (of (minCStarTensorNorm C₀(X, ℂ) C₀(Y, ℂ)) (f ⊗ₜ g)) p =
      f p.1 * g p.2 :=
  zeroAtInftyProdEquiv_of_tmul_apply f g p

end TauCeti.MinTensorProduct
