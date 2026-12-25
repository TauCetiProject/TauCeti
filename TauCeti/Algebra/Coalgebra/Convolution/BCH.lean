/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Convolution.Ideal
public import TauCeti.Algebra.Lie.BCHGroup

/-!
# The Baker–Campbell–Hausdorff formula in a convolution algebra

Let `C` be a coalgebra over `R` and `B` a commutative `R`-algebra which is a `ℚ`-algebra. A
homomorphism `f` from a nilpotent rational Lie algebra to the convolution algebra of linear maps
`C → B`, with values in the maps `C → I` for a nilpotent ideal `I`, satisfies
`exp (f (bch x y)) = exp (f x) * exp (f y)` (`LieHom.exp_map_bch_of_forall_mem`): a convolution
product of `n` maps with values in `I` has values in `I ^ n`, so long products of values of `f`
vanish and the general formula `LieHom.exp_map_bch` applies.
-/

public section

open WithConv
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The Baker–Campbell–Hausdorff formula in a convolution algebra.** Let `f` be a homomorphism of
rational Lie algebras from a nilpotent Lie algebra `L` to the convolution algebra of linear maps
`C → B`, with values in the maps `C → I` for a nilpotent ideal `I`. Then `exp ∘ f` takes the BCH
product to the convolution product. -/
theorem LieHom.exp_map_bch_of_forall_mem {R C B L : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [CommRing B] [Algebra R B] [Algebra ℚ B] [LieRing L]
    [LieAlgebra ℚ L] [LieRing.IsNilpotent L] {I : Ideal B} (hI : IsNilpotent I)
    (f : L →ₗ⁅ℚ⁆ WithConv (C →ₗ[R] B)) (hf : ∀ x c, (f x).ofConv c ∈ I) (x y : L) :
    IsNilpotent.exp (f (TauCeti.bch x y)) = IsNilpotent.exp (f x) * IsNilpotent.exp (f y) := by
  obtain ⟨n, hn⟩ := hI
  -- A product of `m` maps with values in `I` has values in `I ^ m`.
  have hpow (m : ℕ) : ∀ F ∈ Set.range f ^ (m + 1), ∀ c, F.ofConv c ∈ I ^ (m + 1) := by
    induction m with
    | zero =>
      rintro F hF c
      rw [zero_add, pow_one] at hF ⊢
      obtain ⟨z, rfl⟩ := hF
      exact hf z c
    | succ m ih =>
      rw [pow_succ]
      rintro _ ⟨F, hF, _, ⟨z, rfl⟩, rfl⟩ c
      rw [pow_succ]
      exact LinearMap.convMul_apply_mem_ideal_mul (ih F hF) (hf z) c
  refine f.exp_map_bch (c := n) (fun F hF => ofConv_injective (LinearMap.ext fun c => ?_)) x y
  simpa [pow_succ, hn] using hpow n F hF c
