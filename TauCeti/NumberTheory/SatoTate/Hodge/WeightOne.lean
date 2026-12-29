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
* `TauCeti.SatoTate.hodgeCondition_uSpClosed_two`: `USp(2) = SU(2)` satisfies the Hodge condition
  for `HodgeNumbers.weightOne 1`, because every element is conjugate to a value of the standard
  circle (`TauCeti.SatoTate.hodgeSubgroup_uSpClosed_two`).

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

/-! ### The Hodge condition for `USp(2)` -/

/-! The torus API of `TauCeti.SatoTate.uSpTorusHom` lives in `U (g + g)` and the standard circle
`TauCeti.SatoTate.weightOneCircle` in `U (2 * g)`. In genus one the closed numerals `2`, `1 + 1`
and `2 * 1` reduce to each other, so `U 2`, `U (1 + 1)` and `U (2 * 1)` are the same type; the
results below are stated at `U 2` and move between the two APIs by this definitional equality. -/

/-- In genus one, the elements of the diagonal torus of `USp(2)` are the values of the standard
Hodge circle: `diag(u, u⁻¹)` is `TauCeti.SatoTate.weightOneCircle 1 u`. -/
private theorem uSpTorusHom_one_eq_weightOneCircle (u : Fin 1 → Circle) :
    (uSpTorusHom 1 u : U 2) = (weightOneCircle 1 (u 0) : U 2) := by
  refine Subtype.ext ?_
  rw [coe_uSpTorusHom, coe_weightOneCircle]
  congr 1
  funext i
  fin_cases i
  · simpa using congrArg ((↑) : Circle → ℂ) (uSpTorusFun_castAdd u 0)
  · simpa using congrArg ((↑) : Circle → ℂ) (uSpTorusFun_addNat u 0)

/-- **The weight-one Hodge circles generate `USp(2) = SU(2)`**: every element of `USp(2)` is
conjugate in `USp(2)` to a value `diag(u, u⁻¹)` of the standard Hodge circle, so the normal
subgroup generated by the Hodge circles is everything. -/
theorem hodgeSubgroup_uSpClosed_two :
    hodgeSubgroup (HodgeNumbers.weightOne 1) (uSpClosed 2) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  -- View `x` in `U (1 + 1)`, the same type as `U 2`, to use the torus API of `USp (g + g)`.
  have hx : (x : U (1 + 1)) ∈ USp (1 + 1) := toSubgroup_uSpClosed 2 ▸ x.property
  obtain ⟨h, hh, hu⟩ := exists_conj_mem_uSpTorus hx
  obtain ⟨u, hu⟩ := mem_uSpTorus_iff_exists_uSpTorusHom.1 hu
  let h' : (uSpClosed 2).toSubgroup := ⟨h, (toSubgroup_uSpClosed 2).symm ▸ hh⟩
  have hconj : h' * x * h'⁻¹ = weightOneCircle 1 (u 0) :=
    Subtype.ext (hu.symm.trans (uSpTorusHom_one_eq_weightOneCircle u))
  have hmem := (isHodgeCircle_weightOneCircle (g := 1)).apply_mem_hodgeSubgroup (u 0)
  rw [← hconj] at hmem
  simpa [mul_assoc] using
    (hodgeSubgroup_normal (H := HodgeNumbers.weightOne 1)).conj_mem _ hmem h'⁻¹

/-- **`USp(2) = SU(2)` satisfies the Hodge condition** for the Hodge numbers `(1, 1)` of an
elliptic curve: it is connected and generated by its Hodge circles. -/
theorem hodgeCondition_uSpClosed_two : HodgeCondition (HodgeNumbers.weightOne 1) (uSpClosed 2) where
  exists_isHodgeCircle := ⟨_, isHodgeCircle_weightOneCircle⟩
  closure_hodgeSubgroup := by
    have := (numComponents_eq_one_iff (uSpClosed 2)).mp (numComponents_uSpClosed 1)
    rw [hodgeSubgroup_uSpClosed_two, identityComponent, Subgroup.connectedComponentOfOne_eq_top,
      Subgroup.coe_top, closure_univ]

end TauCeti.SatoTate
