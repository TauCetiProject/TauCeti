/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
import Mathlib.Tactic.Group

/-!
# Nonvanishing of parabolic Hecke sandwiches

For standard parabolics `W_J` and `W_K` and a distinguished double-coset representative `d`,
the coefficient of `T_d` in `C_J(a) T_d C_K(b)` is a weighted sum over the pairs
`(x, y) ∈ W_J × W_K` with `x d y = d`. If `W_J ∩ d W_K d⁻¹` is trivial, this coefficient is `1`.
Consequently the sandwich generates a free rank-one submodule over every commutative coefficient
ring, for arbitrary weights `a` and `b`.

For a row symmetrizer and column antisymmetrizer, the trivial-intersection condition means that
no row meets a column twice. The coefficient calculation supplies integral nonvanishing for the
Young symmetrizer construction, including singular Hecke parameters. It uses neither division by
a quantum integer nor semisimplicity. Only the two parabolic subgroups must be finite.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

open scoped Classical in
/-- The distinguished PBW coordinate of a parabolic sandwich is the weighted stabilizer sum.
The weights need not satisfy the Hecke quadratic relation. -/
theorem basisTw_repr_parabolicEigenSum_mul_Tw_mul_parabolicEigenSum
    (J K : Set (Fin (n - 1))) [Fintype (cs.parabolic J)] [Fintype (cs.parabolic K)]
    (a b : R) {d : W} (hJ : cs.IsMinimalCosetRep J d⁻¹)
    (hK : cs.IsMinimalCosetRep K d) :
    (basisTw q cs).repr (parabolicEigenSum cs J a * Tw q cs d *
      parabolicEigenSum cs K b) d =
        ∑ x : cs.parabolic J, ∑ y : cs.parabolic K,
          if (x : W) * d * y = d then a ^ cs.length x * b ^ cs.length y else 0 := by
  classical
  rw [parabolicEigenSum_eq_sum, parabolicEigenSum_eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hleft := cs.length_mul_of_isMinimalCosetRep hJ (inv_mem y.property)
  have hright : cs.length ((x : W) * d⁻¹) = cs.length x + cs.length d⁻¹ := by
    calc
      cs.length ((x : W) * d⁻¹) = cs.length (d * (x : W)⁻¹) := by
        simpa only [mul_inv_rev, inv_inv] using (cs.length_inv ((x : W) * d⁻¹)).symm
      _ = cs.length d + cs.length (x : W)⁻¹ :=
        cs.length_mul_of_isMinimalCosetRep hK (inv_mem x.property)
      _ = cs.length x + cs.length d⁻¹ := by simp [Nat.add_comm]
  rw [basisTw_repr_Tw_mul_Tw_mul_Tw cs
    (by simpa only [← mul_inv_rev, cs.length_inv, Nat.add_comm] using hleft)
    hright]
  split_ifs <;> simp [mul_comm]

/-- A collision-free parabolic sandwich has distinguished PBW coefficient `1`, over every
commutative coefficient ring and at every unit Hecke parameter. -/
theorem basisTw_repr_parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_of_disjoint
    (J K : Set (Fin (n - 1))) [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
    (a b : R) {d : W} (hJ : cs.IsMinimalCosetRep J d⁻¹)
    (hK : cs.IsMinimalCosetRep K d)
    (hdis : Disjoint (cs.parabolic J)
      ((cs.parabolic K).map (MulAut.conj d).toMonoidHom)) :
    (basisTw q cs).repr (parabolicEigenSum cs J a * Tw q cs d *
      parabolicEigenSum cs K b) d = 1 := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofFinite (cs.parabolic K)
  have hpair (x : cs.parabolic J) (y : cs.parabolic K) :
      (x : W) * d * y = d ↔ x = 1 ∧ y = 1 := by
    constructor
    · intro h
      have hx : (x : W) ∈ (cs.parabolic K).map (MulAut.conj d).toMonoidHom := by
        refine ⟨(y : W)⁻¹, inv_mem y.property, ?_⟩
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
        calc d * (y : W)⁻¹ * d⁻¹ = ((x : W) * d * y) * (y : W)⁻¹ * d⁻¹ := by rw [h]
             _ = x := by group
      have hx1 : x = 1 := Subtype.ext (hdis.le_bot ⟨x.property, hx⟩)
      exact ⟨hx1, Subtype.ext (by simpa [hx1] using h)⟩
    · rintro ⟨rfl, rfl⟩
      simp
  rw [basisTw_repr_parabolicEigenSum_mul_Tw_mul_parabolicEigenSum cs J K a b hJ hK]
  simp only [hpair, ite_and]
  simp

/-- Scalar multiples of a collision-free parabolic sandwich are uniquely determined by their
scalar. This remains true over rings with zero divisors. -/
theorem smul_parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_injective
    (J K : Set (Fin (n - 1))) [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
    (a b : R) {d : W} (hJ : cs.IsMinimalCosetRep J d⁻¹)
    (hK : cs.IsMinimalCosetRep K d)
    (hdis : Disjoint (cs.parabolic J)
      ((cs.parabolic K).map (MulAut.conj d).toMonoidHom)) :
    Function.Injective (fun r : R => r • (parabolicEigenSum cs J a * Tw q cs d *
      parabolicEigenSum cs K b)) := by
  intro r s h
  have hc := congrArg (fun z => (basisTw q cs).repr z d) h
  simpa only [map_smul, Finsupp.smul_apply,
    basisTw_repr_parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_of_disjoint cs J K a b hJ hK hdis,
    smul_eq_mul, mul_one] using hc

/-- A collision-free parabolic sandwich is nonzero whenever its coefficient ring is nontrivial.
No separation of the two Hecke eigenvalues is required. -/
theorem parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_ne_zero
    [Nontrivial R] (J K : Set (Fin (n - 1)))
    [Finite (cs.parabolic J)] [Finite (cs.parabolic K)] (a b : R) {d : W}
    (hJ : cs.IsMinimalCosetRep J d⁻¹) (hK : cs.IsMinimalCosetRep K d)
    (hdis : Disjoint (cs.parabolic J)
      ((cs.parabolic K).map (MulAut.conj d).toMonoidHom)) :
    parabolicEigenSum cs J a * Tw q cs d * parabolicEigenSum (q := q) cs K b ≠ 0 := by
  intro h
  have hc := basisTw_repr_parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_of_disjoint
    (q := q) cs J K a b hJ hK hdis
  simp [h] at hc

end TauCeti.TypeAHeckeAlgebra
