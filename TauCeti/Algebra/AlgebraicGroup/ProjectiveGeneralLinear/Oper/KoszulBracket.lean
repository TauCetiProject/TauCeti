/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.VectorField

/-!
# The bracket of continuous differentials on the space of `PGL₂`-opers

The continuous differentials on the space of `PGL₂`-opers form a Lie algebroid for the Poisson
bracket `r {·, ·}` (`TauCeti.PoissonBracket.completedKoszulBracket`). This file computes the value
of the bracket `[ξ, η]` at the oper with coordinate `q`. The values `ξ(q)` and `η(q)` are Laurent
series, and

`[ξ, η](q) = r (ξ(q)' η(q) - ξ(q) η(q)') + ∂_(P_q(r ξ(q))) η(q) - ∂_(P_q(r η(q))) ξ(q)`,

where `P_q(v) = v q' + 2 v' q - (1/2) v'''` and `∂_u ξ(q)` is the derivative at `q` of the value of
`ξ` in the direction `u` (`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential.valueDeriv`). So
the bracket is the bracket of the vector fields `ξ(q) ∂_X` and `η(q) ∂_X`, up to the factor `-r`,
corrected by the derivatives of the values along the Hamiltonian vector fields of `ξ` and `η`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.valueAt_completedKoszulBracket`: the value of the bracket.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2–4.3, for the Lie
  algebroid structure on the cotangent sheaf of the space of opers.
-/

public section

open scoped LaurentSeries
open TauCeti.LaurentCoordinateAlgebra

namespace TauCeti.ProjectiveGeneralLinear

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {q : S⸨X⸩} {r : R}

local notation "𝒜" => LaurentCoordinateAlgebra Unit R
local notation "Ω" => CompletedDifferential Unit R
local notation "ρ" => r • completedOperPoisson R
local notation "ev" => eval (ι := Unit) (k := R) (fun _ ↦ q) (exists_isPoleBound _)
local notation "val" => CompletedDifferential.valueAt (k := R) (fun _ : Unit ↦ q)
  (exists_isPoleBound _)

variable (q r) in
/-- The coefficient of `X ^ n` in `r (ξ(q)' η(q) - ξ(q) η(q)')`. -/
private noncomputable def wronskianCoeff (n : ℤ) (ξ η : Ω) : S :=
  algebraMap R S r * (LaurentSeries.derivative S (val ξ ()) * val η () -
    val ξ () * LaurentSeries.derivative S (val η ())).coeff n

private theorem wronskianCoeff_swap (n : ℤ) (ξ η : Ω) :
    wronskianCoeff q r n ξ η = -wronskianCoeff q r n η ξ := by
  rw [wronskianCoeff, wronskianCoeff, ← mul_neg, ← HahnSeries.coeff_neg, neg_sub,
    mul_comm (val ξ ()), mul_comm (LaurentSeries.derivative S (val ξ ()))]

/-- Integration by parts: `wronskianCoeff` is a residue pairing with the value of `η`. -/
private theorem exists_forall_wronskianCoeff_eq (n : ℤ) (ξ : Ω) :
    ∃ u : Unit → S⸨X⸩, ∀ η, wronskianCoeff q r n ξ η =
      ∑ l, LaurentSeries.residueProductPairing S (val η l) (u l) := by
  let m : S⸨X⸩ := HahnSeries.single (-1 - n) 1
  refine ⟨fun _ ↦ algebraMap R S r • (m * LaurentSeries.derivative S (val ξ ()) +
    LaurentSeries.derivative S (m * val ξ ())), fun η ↦ ?_⟩
  have hm (a : S⸨X⸩) : a.coeff n = (m * a).coeff (-1) := by simp [m, HahnSeries.coeff_single_mul]
  have h := LaurentSeries.residuePairing_eq_neg_swap (R := S) (val η ()) (m * val ξ ())
  simp only [LaurentSeries.residuePairing_apply] at h
  have hsplit : m * (LaurentSeries.derivative S (val ξ ()) * val η () -
      val ξ () * LaurentSeries.derivative S (val η ())) =
      val η () * (m * LaurentSeries.derivative S (val ξ ())) -
        m * val ξ () * LaurentSeries.derivative S (val η ()) := by ring
  simp only [wronskianCoeff, hm, hsplit, HahnSeries.coeff_sub, Fintype.sum_unique, map_smul,
    map_add, LaurentSeries.residueProductPairing_apply, smul_eq_mul, PUnit.default_eq_unit, h]
  rw [sub_eq_add_neg]

variable [Invertible (2 : R)]
  (hρ : Continuous fun y : LaurentCoordinateAlgebra Unit R × LaurentCoordinateAlgebra Unit R ↦
    (r • completedOperPoisson R) y.1 y.2)

private theorem wronskianCoeff_d_coord_d_coord (n i j : ℤ) :
    wronskianCoeff q r n (d Unit R (coord () i)) (d Unit R (coord () j)) =
      (val (d Unit R ((ρ) (coord () i) (coord () j))) ()).coeff n := by
  classical
  -- the cocycle of the bracket is constant, so the differential kills it
  have hd : d Unit R ((ρ) (coord () i) (coord () j)) =
      algebraMap R 𝒜 (r * (j - i : ℤ)) • d Unit R (coord () (i + j + 2)) := by
    have hp : completedOperPoisson R (coord () i) (coord () j) =
        ((j - i : ℤ) : R) • coord () (i + j + 2) + algebraMap R 𝒜
          (if i + j + 4 = 0 then ⅟(2 : R) * ((i + 1) * (i + 2) * (i + 3) : ℤ) else 0) := by
      rw [completedOperPoisson_coord_coord, operPoisson_X_X, ← MvPolynomial.algebraMap_eq,
        Algebra.smul_def]
      split_ifs <;> simp [-map_intCast, -MvPolynomial.algebraMap_eq]
    rw [PoissonBracket.smul_apply, _root_.smul_apply, hp, Derivation.map_smul, map_add,
      Derivation.map_smul, Derivation.map_algebraMap, add_zero, smul_smul, algebraMap_smul]
  -- the values of the `dq_j` are monomials, and `X ^ a` and `X ^ b` have the Wronskian
  -- `(a - b) X ^ (a + b - 1)`
  have hW : LaurentSeries.derivative S (HahnSeries.single (-1 - i) (1 : S)) *
        HahnSeries.single (-1 - j) 1 - HahnSeries.single (-1 - i) 1 *
          LaurentSeries.derivative S (HahnSeries.single (-1 - j) (1 : S)) =
      HahnSeries.single (-1 - (i + j + 2)) ((j - i : ℤ) : S) := by
    have hder (m : ℤ) : LaurentSeries.derivative S (HahnSeries.single m (1 : S)) =
        HahnSeries.single (m - 1) (m : S) := by simp
    have h₁ : -1 - i - 1 + (-1 - j) = -1 - (i + j + 2) := by ring
    have h₂ : -1 - i + (-1 - j - 1) = -1 - (i + j + 2) := by ring
    simp only [hder, HahnSeries.single_mul_single, h₁, h₂, ← HahnSeries.single_sub]
    congr 1
    push_cast
    ring
  simp only [hd, wronskianCoeff, CompletedDifferential.coeff_valueAt]
  simp only [CompletedDifferential.valueAt_d, gradient_coord, Pi.single_eq_same, hW,
    HahnSeries.coeff_single, map_smul, coeff_d_coord]
  have hn : ((), -1 - n) = ((), i + j + 2) ↔ n = -1 - (i + j + 2) := by
    rw [Prod.mk.injEq, eq_self, true_and]
    omega
  simp only [hn]
  split_ifs <;> simp

/-- **The value of the bracket of two continuous differentials** at the oper with coordinate `q`,
for the Poisson bracket `r {·, ·}`:
`[ξ, η](q) = r (ξ(q)' η(q) - ξ(q) η(q)') + ∂_(P_q(r ξ(q))) η(q) - ∂_(P_q(r η(q))) ξ(q)`. -/
theorem valueAt_completedKoszulBracket [Invertible (2 : S)] (ξ η : Ω) :
    ((ρ).completedKoszulBracket hρ ξ η).valueAt (fun _ ↦ q) (exists_isPoleBound _) () =
      algebraMap R S r •
          (LaurentSeries.derivative S (ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) *
              η.valueAt (fun _ ↦ q) (exists_isPoleBound _) () -
            ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) () *
              LaurentSeries.derivative S (η.valueAt (fun _ ↦ q) (exists_isPoleBound _) ())) +
        CompletedDifferential.valueDeriv (fun _ ↦ q) (exists_isPoleBound _)
          (fun _ ↦ operLieDeriv
            (algebraMap R S r • ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q)
          (exists_isPoleBound _) η () -
        CompletedDifferential.valueDeriv (fun _ ↦ q) (exists_isPoleBound _)
          (fun _ ↦ operLieDeriv
            (algebraMap R S r • η.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q)
          (exists_isPoleBound _) ξ () := by
  ext n
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul]
  refine PoissonBracket.coeff_valueAt_completedKoszulBracket _ _ _ (φ := wronskianCoeff q r n)
    (fun η ↦ ?_) (exists_forall_wronskianCoeff_eq n)
    (fun _ i _ j ↦ wronskianCoeff_d_coord_d_coord n i j) _ _
    (fun f ↦ (eval_completedSharp_smul_completedOperPoisson hρ ξ f).symm)
    fun f ↦ (eval_completedSharp_smul_completedOperPoisson hρ η f).symm
  obtain ⟨u, hu⟩ := exists_forall_wronskianCoeff_eq (q := q) (r := r) n η
  exact ⟨-u, fun ξ ↦ by rw [wronskianCoeff_swap, hu]; simp⟩

end TauCeti.ProjectiveGeneralLinear
