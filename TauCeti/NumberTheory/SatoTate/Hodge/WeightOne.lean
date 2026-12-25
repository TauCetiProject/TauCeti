/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SatoTate.Hodge.Condition

import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.NumberTheory.SatoTate.Torus

/-!
# The Hodge circle of weight one

For an abelian variety of dimension `g`, the Hodge numbers are `HodgeNumbers.weightOne g`, and a
Hodge circle `θ : U(1) → U(2g)` has characteristic polynomial `(X - u⁻¹) ^ g (X - u) ^ g` at `u`:
its eigenvalues are `u` and `u⁻¹`, each counted `g` times, so `2g` times when `u = u⁻¹`. The
standard such circle is `weightOneCircle g : u ↦ diag(u I_g, ū I_g)`, which lies in the unitary
symplectic group `USp(2g)` of Fité–Kedlaya–Rotger–Sutherland, and every Hodge circle for these
Hodge numbers, in any closed subgroup of `U(2g)`, is conjugate to it by a single unitary matrix
(`TauCeti.SatoTate.IsHodgeCircle.exists_conj_eq_weightOneCircle`). In particular, after a unitary
change of coordinates every weight-one Hodge circle takes values in `USp(2g)`.

## Main definitions

* `TauCeti.SatoTate.weightOneCircle`: the circle `u ↦ diag(u I_g, ū I_g)` in `USp(2g)`.

## Main results

* `TauCeti.SatoTate.isHodgeCircle_weightOneCircle`: it is a Hodge circle of `USp(2g)` for
  `HodgeNumbers.weightOne g`.
* `TauCeti.SatoTate.IsHodgeCircle.exists_conj_eq_weightOneCircle`: every Hodge circle for
  `HodgeNumbers.weightOne g` is conjugate to it.

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), §3.
-/

public section

open Matrix Polynomial

namespace TauCeti.SatoTate

variable {g : ℕ}

/-- The diagonal matrix `diag(u I_g, u⁻¹ I_g)` lies in `USp(2g)`: it is the element
`TauCeti.SatoTate.uSpTorusHom g (fun _ ↦ u)` of the diagonal torus of `USp(g + g)`. -/
private theorem unitaryTorusHom_weightOne_mem_USp (u : Circle) :
    unitaryTorusHom (Fin (2 * g)) (fun i ↦ if (i : ℕ) < g then u else u⁻¹) ∈ USp (2 * g) := by
  rw [two_mul]
  convert uSpTorusHom_mem_USp (g := g) fun _ ↦ u using 1
  rw [uSpTorusHom_apply]
  congr 1
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

variable (g) in
/-- **The standard Hodge circle of weight one**, `u ↦ diag(u I_g, ū I_g)`, a continuous
homomorphism from the circle into the unitary symplectic group `USp(2g)`. -/
noncomputable def weightOneCircle : Circle →ₜ* (uSpClosed (2 * g)).toSubgroup where
  toFun u := ⟨unitaryTorusHom (Fin (2 * g)) (fun i ↦ if (i : ℕ) < g then u else u⁻¹),
    (toSubgroup_uSpClosed (2 * g)).symm ▸ unitaryTorusHom_weightOne_mem_USp u⟩
  map_one' := Subtype.ext <| by
    simp only [inv_one, ite_self, OneMemClass.coe_one]
    exact map_one _
  map_mul' u v := Subtype.ext <| by
    dsimp only
    rw [Subgroup.coe_mul, ← map_mul]
    congr 1
    funext i
    by_cases h : (i : ℕ) < g <;> simp [h, mul_comm]
  continuous_toFun := by
    refine (continuous_unitaryTorusHom.comp (continuous_pi fun i ↦ ?_)).subtype_mk _
    split_ifs
    exacts [continuous_id, continuous_inv]

/-- The standard Hodge circle of weight one, as a matrix: `diag(u I_g, u⁻¹ I_g)`. -/
@[simp]
theorem coe_weightOneCircle (u : Circle) :
    ((weightOneCircle g u : U (2 * g)) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ) =
      diagonal fun i : Fin (2 * g) ↦ ((if (i : ℕ) < g then u else u⁻¹ : Circle) : ℂ) :=
  coe_unitaryTorusHom _

/-- The characteristic polynomial of `diag(u I_g, u⁻¹ I_g)` is `(X - u⁻¹) ^ g (X - u) ^ g`. -/
theorem charpoly_weightOneCircle (u : Circle) :
    ((weightOneCircle g u : U (2 * g)) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ).charpoly =
      (X - C ((u⁻¹ : Circle) : ℂ)) ^ g * (X - C (u : ℂ)) ^ g := by
  rw [coe_weightOneCircle, charpoly_diagonal,
    Fin.prod_univ_eq_prod_range (fun k ↦ X - C ((if k < g then u else u⁻¹ : Circle) : ℂ)),
    two_mul, Finset.prod_range_add, mul_comm]
  congr 1
  · rw [Finset.prod_eq_pow_card (b := X - C ((u⁻¹ : Circle) : ℂ)) fun k _ ↦ by simp,
      Finset.card_range]
  · rw [Finset.prod_eq_pow_card (b := X - C (u : ℂ)) fun k hk ↦ by
      simp [Finset.mem_range.1 hk], Finset.card_range]

/-- The standard circle `u ↦ diag(u I_g, ū I_g)` is a Hodge circle of `USp(2g)` for the Hodge
numbers `(g, g)` of an abelian variety of dimension `g`. -/
theorem isHodgeCircle_weightOneCircle :
    IsHodgeCircle (HodgeNumbers.weightOne g) (uSpClosed (2 * g)) (weightOneCircle g) := by
  refine (isHodgeCircle_iff_charpoly _ _ _).2 fun u ↦ ?_
  rw [charpoly_weightOneCircle, Fin.prod_univ_two]
  simp

/-- **Every Hodge circle of weight one is conjugate to `u ↦ diag(u I_g, ū I_g)`**: a Hodge circle
for the Hodge numbers `(g, g)` in a closed subgroup `G` of `U(2g)` is conjugate by a single
unitary matrix to `TauCeti.SatoTate.weightOneCircle g`, so after this change of coordinates it
takes values in `USp(2g)`. -/
theorem IsHodgeCircle.exists_conj_eq_weightOneCircle {G : ClosedSubgroup (U (2 * g))}
    {θ : Circle →ₜ* G.toSubgroup} (hθ : IsHodgeCircle (HodgeNumbers.weightOne g) G θ) :
    ∃ P : U (2 * g), ∀ u, P * (θ u : U (2 * g)) * P⁻¹ = weightOneCircle g u :=
  hθ.exists_conj_eq isHodgeCircle_weightOneCircle

end TauCeti.SatoTate
