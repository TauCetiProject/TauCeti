/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Pair difference-and-sum coordinates

This file defines the endomorphism `(x, y) ↦ (x - y, x + y)` of `V × V`
(`TauCeti.LinearMap.prodSubAdd`), its linear equivalence version when doubling is invertible on `V`
(`TauCeti.LinearEquiv.prodSubAdd`), and computes their determinants over a free module.

## Main definitions

* `TauCeti.LinearMap.prodSubAdd`: the endomorphism `(x, y) ↦ (x - y, x + y)` of `V × V`.
* `TauCeti.LinearEquiv.prodSubAdd`: the same map as a linear equivalence when doubling is
  invertible on `V`, with inverse `(u, w) ↦ (2⁻¹ (w + u), 2⁻¹ (w - u))`.

## Main results

* `TauCeti.LinearMap.det_prodSubAdd`: over a free module its determinant is `2 ^ finrank R V`,
  whether or not two is a unit.
* `TauCeti.LinearEquiv.det_prodSubAdd`: over a free module, when two is also a unit of the
  scalars, its determinant is the unit two raised to the finrank.
-/

public section

namespace TauCeti

namespace LinearMap

open _root_.LinearMap

section SubAdd

variable (R V : Type*) [Semiring R] [AddCommGroup V] [Module R V]

/-- The endomorphism of `V × V` sending a pair of vectors to its difference and sum. -/
def prodSubAdd : Module.End R (V × V) :=
  (fst R V V - snd R V V).prod (fst R V V + snd R V V)

variable {R V}

/-- The first coordinate is the difference and the second is the sum. -/
@[simp]
theorem prodSubAdd_apply (p : V × V) : prodSubAdd R V p = (p.1 - p.2, p.1 + p.2) :=
  (rfl)

end SubAdd

/-- When `V` is a free module, the determinant of the difference-and-sum map is two to the power of
the finrank, whether or not two is a unit. When `V` has no finite basis, both sides are one. -/
@[simp]
theorem det_prodSubAdd {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] :
    LinearMap.det (prodSubAdd R V) = (2 : R) ^ Module.finrank R V := by
  by_cases hV : Module.Finite R V
  · -- After the shear `(a, b) ↦ (a - b, b)`, the map is `(x, y) ↦ (x, x + 2 y)`.
    let g : Module.End R (V × V) := (fst R V V).prod (fst R V V + (2 : R) • snd R V V)
    have h : prodSubAdd R V = g ∘ₗ (-(LinearMap.id : V →ₗ[R] V)).shear.toLinearMap := by
      ext p <;> simp [g, two_smul]
    -- `g` fixes the first coordinate and doubles the second block.
    have hg1 : ∀ z, (g z).1 = z.1 := fun z ↦ by simp [g]
    have hg : snd R V V ∘ₗ g ∘ₗ inr R V V = (2 : R) • LinearMap.id := by
      ext v
      simp [g]
    have hdet : LinearMap.det g = 2 ^ Module.finrank R V := by
      rw [det_eq_det_snd_comp_comp_inr hg1, hg]
      simp
    simp [h, hdet]
  · have hprod : ¬Module.Finite R (V × V) := fun h ↦
      hV (Module.Finite.of_surjective _ ((LinearMap.fst_surjective (R := R) (M := V) (M₂ := V))))
    have hdim : Module.finrank R V = 0 :=
      finrank_eq_zero_of_not_exists_basis_finset fun ⟨_, ⟨b⟩⟩ ↦
        hV (Module.Finite.of_basis b)
    rw [LinearMap.det_eq_one_of_not_module_finite hprod, hdim, pow_zero]

end LinearMap

namespace LinearEquiv

open _root_.LinearEquiv

section SubAdd

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- Change a pair of vectors to its difference and sum when doubling is invertible on `V`. The
inverse sends `(u, w)` to the halves of `w + u` and `w - u`. -/
noncomputable def prodSubAdd (h2 : IsUnit (2 : Module.End R V)) : (V × V) ≃ₗ[R] (V × V) :=
  -- Halving the sum and the difference of `x - y` and `x + y` recovers `x` and `y`.
  have half : ∀ x y : V, (↑h2.unit⁻¹ : Module.End R V) ((x + y) + (x - y)) = x ∧
      (↑h2.unit⁻¹ : Module.End R V) ((x + y) - (x - y)) = y := fun x y ↦ by
    -- The sum and the difference are the doubles of `x` and `y`.
    have hx : (x + y) + (x - y) = (2 : Module.End R V) x := by
      rw [Module.End.ofNat_apply, two_nsmul]; abel
    have hy : (x + y) - (x - y) = (2 : Module.End R V) y := by
      rw [Module.End.ofNat_apply, two_nsmul]; abel
    rw [hx, hy]
    exact ⟨Module.End.isUnit_inv_apply_apply_of_isUnit h2 x,
      Module.End.isUnit_inv_apply_apply_of_isUnit h2 y⟩
  { toLinearMap := LinearMap.prodSubAdd R V
    invFun p :=
      ((↑h2.unit⁻¹ : Module.End R V) (p.2 + p.1), (↑h2.unit⁻¹ : Module.End R V) (p.2 - p.1))
    left_inv p := by
      ext <;> simp only [LinearMap.toFun_eq_coe, LinearMap.prodSubAdd_apply]
      exacts [(half p.1 p.2).1, (half p.1 p.2).2]
    right_inv p := by
      ext <;> simp only [LinearMap.toFun_eq_coe, LinearMap.prodSubAdd_apply, ← map_sub, ← map_add]
      exacts [(half p.2 p.1).2, (half p.2 p.1).1] }

/-- The underlying linear map is the difference-and-sum map. -/
@[simp]
theorem prodSubAdd_toLinearMap (h2 : IsUnit (2 : Module.End R V)) :
    (prodSubAdd h2).toLinearMap = LinearMap.prodSubAdd R V :=
  (rfl)

/-- The first coordinate is the difference and the second is the sum. -/
@[simp]
theorem prodSubAdd_apply (h2 : IsUnit (2 : Module.End R V)) (p : V × V) :
    prodSubAdd h2 p = (p.1 - p.2, p.1 + p.2) :=
  (rfl)

/-- Recover the original components of `(u, w)` by halving `w + u` and `w - u`. -/
@[simp]
theorem prodSubAdd_symm_apply (h2 : IsUnit (2 : Module.End R V)) (p : V × V) :
    (prodSubAdd h2).symm p =
      ((↑h2.unit⁻¹ : Module.End R V) (p.2 + p.1), (↑h2.unit⁻¹ : Module.End R V) (p.2 - p.1)) :=
  (rfl)

/-- When two is a unit of the scalars, the inverse sends `(u, w)` to the scalar halves of `w + u`
and `w - u`. -/
theorem prodSubAdd_symm_apply_eq_smul (h2 : IsUnit (2 : Module.End R V)) (h2' : IsUnit (2 : R))
    (p : V × V) :
    (prodSubAdd h2).symm p =
      ((↑h2'.unit⁻¹ : R) • (p.2 + p.1), (↑h2'.unit⁻¹ : R) • (p.2 - p.1)) := by
  -- Doubling the scalar half gives back the vector, so the inverse of doubling returns the half.
  have key (v : V) : (↑h2.unit⁻¹ : Module.End R V) v = (↑h2'.unit⁻¹ : R) • v := by
    have h : (2 : Module.End R V) ((↑h2'.unit⁻¹ : R) • v) = v := by
      simp [← ofNat_smul_eq_nsmul (R := R), smul_smul]
    simpa [h] using Module.End.isUnit_inv_apply_apply_of_isUnit h2 ((↑h2'.unit⁻¹ : R) • v)
  simp [key]

end SubAdd

/-- When `V` is a free module and two is also a unit of the scalars, the determinant is that unit
raised to the finrank of `V`. -/
@[simp]
theorem det_prodSubAdd {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
    (h2 : IsUnit (2 : Module.End R V)) (h2' : IsUnit (2 : R)) :
    (prodSubAdd h2).det = h2'.unit ^ Module.finrank R V :=
  Units.ext (by simp)

end LinearEquiv

end TauCeti
