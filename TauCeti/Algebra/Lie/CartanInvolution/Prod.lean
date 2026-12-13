/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Prod
import TauCeti.Algebra.Lie.CartanInvolution.Ideal
import TauCeti.Algebra.Lie.Killing.Prod

/-!
# Cartan involutions of a product of Lie algebras

The Killing form of `L × L'` is the sum of the Killing forms of the factors
(`LieAlgebra.killingForm_prod_apply`), so the product `θ × θ'` of Cartan involutions of
finite-dimensional factors is a Cartan involution of the product, with `𝔨 = 𝔨_θ × 𝔨_θ'` and
`𝔭 = 𝔭_θ × 𝔭_θ'`. Conversely, a Cartan involution of `L × L'` preserves the ideals `L × 0` and
`0 × L'` (`LieEquiv.IsCartanInvolution.map_eq`), so it is such a product.

## Main results

* `LieEquiv.IsCartanInvolution.prodCongr`: the product of two Cartan involutions is a Cartan
  involution of the product.
* `LieEquiv.IsCartanInvolution.exists_eq_prodCongr`: every Cartan involution of the product is the
  product of Cartan involutions of the factors.
* `LieEquiv.mem_fixedSubalgebra_prodCongr`, `LieEquiv.mem_cartanP_prodCongr`: the fixed
  subalgebra and the `-1`-eigenspace of a product are the products of those of the factors.

## References

* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §7.
-/

public section

open LieAlgebra

namespace LieEquiv

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L'] {θ : L ≃ₗ⁅R⁆ L} {θ' : L' ≃ₗ⁅R⁆ L'}

/-- The fixed subalgebra of `θ × θ'` is the product of the fixed subalgebras. -/
theorem mem_fixedSubalgebra_prodCongr {p : L × L'} :
    p ∈ (θ.prodCongr θ').toLieHom.fixedSubalgebra ↔
      p.1 ∈ θ.toLieHom.fixedSubalgebra ∧ p.2 ∈ θ'.toLieHom.fixedSubalgebra := by
  simp only [LieHom.mem_fixedSubalgebra, coe_toLieHom, prodCongr_apply, Prod.ext_iff]

/-- The `-1`-eigenspace of `θ × θ'` is the product of the `-1`-eigenspaces. -/
theorem mem_cartanP_prodCongr {p : L × L'} :
    p ∈ (θ.prodCongr θ').cartanP ↔ p.1 ∈ θ.cartanP ∧ p.2 ∈ θ'.cartanP := by
  simp only [mem_cartanP, prodCongr_apply, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg]

/-- **The product of two Cartan involutions is a Cartan involution** of the product of two
finite-dimensional Lie algebras over an ordered field. -/
theorem IsCartanInvolution.prodCongr {K L L' : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    {θ : L ≃ₗ⁅K⁆ L} {θ' : L' ≃ₗ⁅K⁆ L'} (hθ : θ.IsCartanInvolution)
    (hθ' : θ'.IsCartanInvolution) : (θ.prodCongr θ').IsCartanInvolution := by
  have := hθ.finiteDimensional
  have := hθ'.finiteDimensional
  refine isCartanInvolution_iff.mpr
    ⟨fun p ↦ by simp [hθ.involutive p.1, hθ'.involutive p.2], fun p hp ↦ ?_⟩
  rw [killingForm_prod_apply, prodCongr_apply]
  -- Each summand is nonpositive, and the summand of a nonzero component is negative.
  rcases eq_or_ne p.1 0 with h | h
  · exact add_neg_of_nonpos_of_neg (hθ.killingForm_apply_apply_nonpos _)
      (hθ'.killingForm_apply_apply_neg fun h' ↦ hp (Prod.ext h h'))
  · exact add_neg_of_neg_of_nonpos (hθ.killingForm_apply_apply_neg h)
      (hθ'.killingForm_apply_apply_nonpos _)

/-- **A Cartan involution of a product is a product of Cartan involutions** of the factors. -/
theorem IsCartanInvolution.exists_eq_prodCongr {K L L' : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    {Θ : (L × L') ≃ₗ⁅K⁆ (L × L')} (hΘ : Θ.IsCartanInvolution) :
    ∃ (θ : L ≃ₗ⁅K⁆ L) (θ' : L' ≃ₗ⁅K⁆ L'), θ.IsCartanInvolution ∧ θ'.IsCartanInvolution ∧
      Θ = θ.prodCongr θ' := by
  have := hΘ.finiteDimensional
  have : FiniteDimensional K L := .of_surjective (LinearMap.fst K L L') Prod.fst_surjective
  have : FiniteDimensional K L' := .of_surjective (LinearMap.snd K L L') Prod.snd_surjective
  -- `Θ` preserves the ideals `L × 0` and `0 × L'`, the kernels of the projections.
  have h₁ (x : L) : Θ (x, 0) = ((Θ (x, 0)).1, 0) :=
    Prod.ext rfl <| LieHom.mem_ker.mp <|
      hΘ.apply_mem (I := (LieHom.snd K L L').ker) (x := (x, 0)) (by simp)
  have h₂ (y : L') : Θ (0, y) = (0, (Θ (0, y)).2) :=
    Prod.ext (LieHom.mem_ker.mp <|
      hΘ.apply_mem (I := (LieHom.fst K L L').ker) (x := (0, y)) (by simp)) rfl
  -- The components of `Θ` on the factors are involutive Lie algebra endomorphisms.
  let f : L →ₗ⁅K⁆ L := (LieHom.fst K L L').comp (Θ.toLieHom.comp (LieHom.inl K L L'))
  let f' : L' →ₗ⁅K⁆ L' := (LieHom.snd K L L').comp (Θ.toLieHom.comp (LieHom.inr K L L'))
  have hf (x : L) : f (f x) = x := by
    simp only [f, LieHom.comp_apply, LieHom.inl_apply, LieHom.fst_apply, coe_toLieHom]
    rw [← h₁, hΘ.involutive]
  have hf' (y : L') : f' (f' y) = y := by
    simp only [f', LieHom.comp_apply, LieHom.inr_apply, LieHom.snd_apply, coe_toLieHom]
    rw [← h₂, hΘ.involutive]
  let θ : L ≃ₗ⁅K⁆ L := { f with invFun := f, left_inv := hf, right_inv := hf }
  let θ' : L' ≃ₗ⁅K⁆ L' := { f' with invFun := f', left_inv := hf', right_inv := hf' }
  have hθ (x : L) : θ x = (Θ (x, 0)).1 := rfl
  have hθ' (y : L') : θ' y = (Θ (0, y)).2 := rfl
  have hΘθ : Θ = θ.prodCongr θ' := LieEquiv.ext fun p ↦ by
    conv_lhs => rw [← Prod.fst_add_snd p, map_add, h₁, h₂]
    simp [hθ, hθ']
  refine ⟨θ, θ', isCartanInvolution_iff.mpr ⟨hf, fun x hx ↦ ?_⟩,
    isCartanInvolution_iff.mpr ⟨hf', fun y hy ↦ ?_⟩, hΘθ⟩
  · -- `B(x, θ x)` is `B((x, 0), Θ (x, 0))` for the Killing form of the product.
    simpa [hΘθ] using hΘ.killingForm_apply_apply_neg (x := (x, 0)) (by simpa using hx)
  · simpa [hΘθ] using hΘ.killingForm_apply_apply_neg (x := (0, y)) (by simpa using hy)

end LieEquiv
