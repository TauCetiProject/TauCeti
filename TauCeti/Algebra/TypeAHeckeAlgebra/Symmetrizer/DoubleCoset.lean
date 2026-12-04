/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.DoubleCoset

/-!
# Double-coset reduction for parabolic Hecke sandwiches

Let `C_J(a)` and `C_K(b)` be weighted parabolic sums, with weights satisfying the Hecke quadratic.
Every PBW sandwich `C_J(a) T_w C_K(b)` is a scalar multiple of one whose middle permutation has
no left descent in `J` and no right descent in `K`. Factor `w = x * d * y` with additive lengths;
the two parabolic factors are absorbed with scalar `a ^ length x * b ^ length y`.

Consequently, to prove `C_J(a) h C_K(b) = 0` for every algebra element `h`, it suffices to check
the distinguished double-coset representatives `d`. This is the reduction used before the
row/column collision argument in dominance vanishing for Murphy elements. No quantum integer
is inverted, so the statements also apply when the Hecke quadratic has a repeated root.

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
variable (J K : Set (Fin (n - 1))) [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
variable {a b : R}

/-- Absorb the outside factors of a length-additive parabolic factorization into the two
weighted sums. The weights may be either root of the Hecke quadratic, independently. -/
theorem parabolicEigenSum_mul_Tw_mul_of_length_additive
    (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1)
    (hb : b * b = ((q : R) - ↑q⁻¹) * b + 1)
    {x d y : W} (hx : x ∈ cs.parabolic J) (hy : y ∈ cs.parabolic K)
    (hlen : cs.length (x * d * y) = cs.length x + cs.length d + cs.length y) :
    parabolicEigenSum cs J a * Tw q cs (x * d * y) * parabolicEigenSum cs K b =
      (a ^ cs.length x * b ^ cs.length y) •
        (parabolicEigenSum cs J a * Tw q cs d * parabolicEigenSum cs K b) := by
  have hxd : cs.length (x * d) = cs.length x + cs.length d := by
    have := cs.length_mul_le x d
    have := cs.length_mul_le (x * d) y
    omega
  have hdy : cs.length (x * d * y) = cs.length (x * d) + cs.length y := by omega
  rw [← Tw_mul_Tw cs hdy, ← Tw_mul_Tw cs hxd]
  calc
    parabolicEigenSum cs J a * (Tw q cs x * Tw q cs d * Tw q cs y) *
        parabolicEigenSum cs K b =
        (parabolicEigenSum cs J a * Tw q cs x) * Tw q cs d *
          (Tw q cs y * parabolicEigenSum cs K b) := by simp only [mul_assoc]
    _ = _ := by
      rw [parabolicEigenSum_mul_Tw cs J ha hx, Tw_mul_parabolicEigenSum cs K hb hy]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (b ^ cs.length y)]

/-- Every PBW sandwich reduces to a distinguished parabolic double-coset representative, with
coefficient a product of nonnegative powers of the two weights. -/
theorem exists_parabolicEigenSum_mul_Tw_mul_eq_smul
    (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1)
    (hb : b * b = ((q : R) - ↑q⁻¹) * b + 1) (w : W) :
    ∃ d : W, cs.IsMinimalCosetRep J d⁻¹ ∧ cs.IsMinimalCosetRep K d ∧
      ∃ k l : ℕ, parabolicEigenSum cs J a * Tw q cs w * parabolicEigenSum cs K b =
        (a ^ k * b ^ l) •
          (parabolicEigenSum cs J a * Tw q cs d * parabolicEigenSum cs K b) := by
  obtain ⟨x, d, y, hx, hy, hdJ, hdK, rfl, hlen⟩ :=
    cs.exists_length_additive_parabolic_double_factorization J K w
  exact ⟨d, hdJ, hdK, cs.length x, cs.length y,
    parabolicEigenSum_mul_Tw_mul_of_length_additive cs J K ha hb hx hy hlen⟩

/-- A parabolic sandwich vanishes on the whole Hecke algebra exactly when it vanishes on all
PBW elements minimal on the left for `J` and on the right for `K`. -/
theorem forall_parabolicEigenSum_mul_eq_zero_iff
    (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1)
    (hb : b * b = ((q : R) - ↑q⁻¹) * b + 1) :
    (∀ h : TypeAHeckeAlgebra R q n,
      parabolicEigenSum cs J a * h * parabolicEigenSum cs K b = 0) ↔
      ∀ d : W, cs.IsMinimalCosetRep J d⁻¹ → cs.IsMinimalCosetRep K d →
        parabolicEigenSum cs J a * Tw q cs d * parabolicEigenSum cs K b = 0 := by
  refine ⟨fun h d _ _ => h (Tw q cs d), fun h => ?_⟩
  have hlin : (LinearMap.mulRight R (parabolicEigenSum (q := q) cs K b)).comp
      (LinearMap.mulLeft R (parabolicEigenSum cs J a)) = 0 := by
    apply (basisTw q cs).ext
    intro w
    obtain ⟨d, hdJ, hdK, k, l, heq⟩ :=
      exists_parabolicEigenSum_mul_Tw_mul_eq_smul cs J K ha hb w
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      coe_basisTw, LinearMap.zero_apply, h d hdJ hdK, smul_zero] using heq
  intro x
  exact LinearMap.congr_fun hlin x

end TauCeti.TypeAHeckeAlgebra
