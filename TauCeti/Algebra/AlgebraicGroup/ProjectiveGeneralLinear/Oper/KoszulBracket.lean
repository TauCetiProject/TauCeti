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
/-- The coefficient of `X ^ n` in `r (ξ(q)' η(q) - ξ(q) η(q)')`, as a linear map in `η`. -/
private noncomputable def wronskianCoeff (n : ℤ) (ξ : Ω) : Ω →ₛₗ[(ev : 𝒜 →+* S)] S where
  toFun η := algebraMap R S r * (LaurentSeries.derivative S (val ξ ()) * val η () -
    val ξ () * LaurentSeries.derivative S (val η ())).coeff n
  map_add' η η' := by
    simp only [map_add, Pi.add_apply, mul_add, HahnSeries.coeff_sub, HahnSeries.coeff_add]
    ring
  map_smul' f η := by
    simp only [map_smulₛₗ, Pi.smul_apply, RingHom.id_apply, mul_smul_comm, HahnSeries.coeff_sub,
      HahnSeries.coeff_smul, smul_eq_mul]
    ring

private theorem wronskianCoeff_apply (n : ℤ) (ξ η : Ω) :
    wronskianCoeff q r n ξ η =
      algebraMap R S r * (LaurentSeries.derivative S (val ξ ()) * val η () -
        val ξ () * LaurentSeries.derivative S (val η ())).coeff n :=
  rfl

private theorem wronskianCoeff_swap (n : ℤ) (ξ η : Ω) :
    wronskianCoeff q r n ξ η = -wronskianCoeff q r n η ξ := by
  rw [wronskianCoeff_apply, wronskianCoeff_apply, ← mul_neg, ← HahnSeries.coeff_neg, neg_sub,
    mul_comm (val ξ ()), mul_comm (LaurentSeries.derivative S (val ξ ()))]

private theorem continuous_wronskianCoeff [TopologicalSpace S] (n : ℤ) (ξ : Ω) :
    Continuous (wronskianCoeff q r n ξ) := by
  refine continuous_le_rng bot_le ?_
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have hcoeff (a b : S⸨X⸩) (n : ℤ) : (a * b).coeff n =
      LaurentSeries.residueProductPairing S b (HahnSeries.single (-1 - n) 1 * a) := by
    rw [LaurentSeries.residueProductPairing_apply, mul_left_comm, mul_comm b,
      HahnSeries.coeff_single_mul]
    simp
  have hc (a : S⸨X⸩) (n : ℤ) : Continuous fun η : Ω ↦ (a * val η ()).coeff n := by
    simp only [hcoeff]
    exact CompletedDifferential.continuous_residueProductPairing_valueAt _ _ _
  -- `ξ η' = (ξ η)' - ξ' η`
  have h (η : Ω) : wronskianCoeff q r n ξ η = algebraMap R S r *
      (2 * (LaurentSeries.derivative S (val ξ ()) * val η ()).coeff n -
        ((n + 1 : ℤ) : S) * (val ξ () * val η ()).coeff (n + 1)) := by
    have h' := LaurentSeries.coeff_derivative (R := S) (val ξ () * val η ()) n
    rw [zsmul_eq_mul, _root_.LaurentSeries.derivative_mul, HahnSeries.coeff_add] at h'
    rw [wronskianCoeff_apply, ← h', HahnSeries.coeff_sub]
    ring
  rw [show ⇑(wronskianCoeff q r n ξ) = _ from funext h]
  exact continuous_const.mul ((continuous_const.mul (hc _ _)).sub (continuous_const.mul (hc _ _)))

variable [Invertible (2 : R)]
  (hρ : Continuous fun y : LaurentCoordinateAlgebra Unit R × LaurentCoordinateAlgebra Unit R ↦
    (r • completedOperPoisson R) y.1 y.2)

variable (q) in
/-- The part of the bracket `[ξ, η]` which is bilinear over the functions: the value at `q` of the
coefficient at `p` of `[ξ, η] - ∇_ξ η + ∇_η ξ`, where `∇_ξ` applies the Hamiltonian derivation of
`ξ` to the coefficients. -/
private noncomputable def torsionValue (p : Unit × ℤ) (ξ : Ω) :
    Ω →ₛₗ[(ev : 𝒜 →+* S)] S where
  toFun η := ev (CompletedDifferential.coeff p ((ρ).completedKoszulBracket hρ ξ η)) -
    ev ((ρ).completedSharp hρ ξ (CompletedDifferential.coeff p η)) +
      ev ((ρ).completedSharp hρ η (CompletedDifferential.coeff p ξ))
  map_add' η η' := by simp only [map_add, _root_.add_apply]; ring
  map_smul' f η := by
    simp only [PoissonBracket.completedKoszulBracket_smul_right, map_add, map_smul, smul_eq_mul,
      Derivation.leibniz, map_mul, _root_.smul_apply, RingHom.coe_coe]
    ring

private theorem torsionValue_apply (p : Unit × ℤ) (ξ η : Ω) :
    torsionValue q hρ p ξ η =
      ev (CompletedDifferential.coeff p ((ρ).completedKoszulBracket hρ ξ η)) -
        ev ((ρ).completedSharp hρ ξ (CompletedDifferential.coeff p η)) +
          ev ((ρ).completedSharp hρ η (CompletedDifferential.coeff p ξ)) :=
  rfl

private theorem torsionValue_swap (p : Unit × ℤ) (ξ η : Ω) :
    torsionValue q hρ p ξ η = -torsionValue q hρ p η ξ := by
  rw [torsionValue_apply, torsionValue_apply, ← PoissonBracket.completedKoszulBracket_skew, map_neg,
    map_neg]
  ring

private theorem continuous_torsionValue [TopologicalSpace S] (p : Unit × ℤ) (ξ : Ω) :
    Continuous (torsionValue q hρ p ξ) := by
  refine continuous_le_rng bot_le ?_
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have hc := CompletedDifferential.continuous_coeff (k := R) p
  have hs := (ρ).continuous_completedSharp_uncurry hρ
  have he : Continuous (ev : 𝒜 → S) := continuous_eval _
  exact ((he.comp (hc.comp (((ρ).continuous_completedKoszulBracket hρ).comp (.prodMk_right ξ)))).sub
    (he.comp (hs.comp (continuous_const.prodMk hc)))).add (he.comp (hs.comp (.prodMk_left _)))

private theorem torsionValue_d_coord_d_coord (n i j : ℤ) :
    torsionValue q hρ ((), -1 - n) (d Unit R (coord () i)) (d Unit R (coord () j)) =
      wronskianCoeff q r n (d Unit R (coord () i)) (d Unit R (coord () j)) := by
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
  -- the coefficients of the `dq_j` are constant, so the Hamiltonian derivations kill them
  have hsharp (i j : ℤ) (ξ : Ω) : (ρ).completedSharp hρ ξ
      (CompletedDifferential.coeff ((), i) (d Unit R (coord () j))) = 0 := by
    rw [coeff_d_coord]
    split_ifs <;> simp
  -- the values of the `dq_j` are monomials, and `X ^ a` and `X ^ b` have the Wronskian
  -- `(a - b) X ^ (a + b - 1)`
  have hW : LaurentSeries.derivative S (HahnSeries.single (-1 - i) (1 : S)) *
        HahnSeries.single (-1 - j) 1 - HahnSeries.single (-1 - i) 1 *
          LaurentSeries.derivative S (HahnSeries.single (-1 - j) (1 : S)) =
      HahnSeries.single (-1 - (i + j + 2)) ((j - i : ℤ) : S) := by
    have hder (m : ℤ) : LaurentSeries.derivative S (HahnSeries.single m (1 : S)) =
        HahnSeries.single (m - 1) (m : S) := by simp
    rw [hder, hder, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      show -1 - i - 1 + (-1 - j) = -1 - (i + j + 2) by ring,
      show -1 - i + (-1 - j - 1) = -1 - (i + j + 2) by ring, ← HahnSeries.single_sub]
    congr 1
    push_cast
    ring
  rw [torsionValue_apply, PoissonBracket.completedKoszulBracket_d_d, hsharp, hsharp, hd,
    wronskianCoeff_apply, CompletedDifferential.valueAt_d, CompletedDifferential.valueAt_d,
    gradient_coord, gradient_coord, Pi.single_eq_same, Pi.single_eq_same, hW,
    HahnSeries.coeff_single, map_smul, coeff_d_coord]
  have hn : ((), -1 - n) = ((), i + j + 2) ↔ n = -1 - (i + j + 2) := by
    rw [Prod.mk.injEq, eq_self, true_and]
    omega
  simp only [hn]
  split_ifs <;> simp

private theorem torsionValue_eq_wronskianCoeff (n : ℤ) (ξ η : Ω) :
    torsionValue q hρ ((), -1 - n) ξ η = wronskianCoeff q r n ξ η := by
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have step (ξ : Ω) (h : ∀ j, torsionValue q hρ ((), -1 - n) ξ (d Unit R (coord () j)) =
      wronskianCoeff q r n ξ (d Unit R (coord () j))) (η : Ω) :
      torsionValue q hρ ((), -1 - n) ξ η = wronskianCoeff q r n ξ η :=
    LinearMap.congr_fun (CompletedDifferential.linearMap_ext_of_continuous
      (continuous_torsionValue hρ _ ξ) (continuous_wronskianCoeff n ξ) fun _ j ↦ h j) η
  refine step ξ (fun j ↦ ?_) η
  rw [torsionValue_swap, wronskianCoeff_swap,
    step _ (fun i ↦ torsionValue_d_coord_d_coord hρ n j i) ξ]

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
  have h := torsionValue_eq_wronskianCoeff (q := q) hρ n ξ η
  rw [torsionValue_apply, wronskianCoeff_apply] at h
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, ← h,
    CompletedDifferential.coeff_valueAt, CompletedDifferential.coeff_valueDeriv,
    CompletedDifferential.coeff_valueDeriv, ← eval_completedSharp_smul_completedOperPoisson hρ ξ,
    ← eval_completedSharp_smul_completedOperPoisson hρ η]
  ring

end TauCeti.ProjectiveGeneralLinear
