/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Regular.Locus
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Value
public import TauCeti.RingTheory.Poisson.CompletedCotangent

/-!
# Hamiltonian vector fields on the space of `PGL₂`-opers

A `PGL₂`-oper on the punctured disc in canonical form has a coordinate `q`, an arbitrary Laurent
series, and the functions of `q` form the topological algebra `LaurentCoordinateAlgebra Unit R`
with the Poisson bracket `TauCeti.ProjectiveGeneralLinear.completedOperPoisson`. This file computes
the Hamiltonian vector field of an arbitrary function `f` in this algebra. At the oper `q` it is

`P_q(∇f(q)) = q' ∇f + 2 q (∇f)' - (1/2) (∇f)'''`,

where `∇f(q)` is the gradient of `f` (`TauCeti.LaurentCoordinateAlgebra.gradient`), a Laurent
series. For the linear functions `Res(a q dX)`, with constant gradient `a`, this is
`TauCeti.ProjectiveGeneralLinear.aeval_operPoisson_operFunctional_X`.

The vectors `P_q(a)` are tangent to the gauge classes. Hence every Hamiltonian vector field on the
space of opers deforms an oper, to first order, only by a gauge transformation: over the dual
numbers `S[ε]`, the opers with coordinates `q` and `q + ε P_q(a)` are gauge equivalent
(`TauCeti.ProjectiveGeneralLinear.exists_pointGauge_operTangent_eq_dualNumber`).

## Main results

* `TauCeti.ProjectiveGeneralLinear.eval_completedOperPoisson_coord`: the value of `{f, q_j}` at
  `q` is the coefficient of `X ^ j` in `P_q(∇f(q))`.
* `TauCeti.ProjectiveGeneralLinear.evalFirstOrder_operLieDeriv_gradient`: the first-order flow
  `g(q + ε P_q(∇f(q))) = g(q) + ε {f, g}(q)`.
* `TauCeti.ProjectiveGeneralLinear.eval_completedOperPoisson`: the bracket at `q` is
  `{f, g}(q) = Res(∇g(q) P_q(∇f(q)) dX)`.
* `TauCeti.ProjectiveGeneralLinear.hamiltonianOperator_completedOperPoisson`,
  `TauCeti.ProjectiveGeneralLinear.hamiltonianOperator_smul_completedOperPoisson`: the Hamiltonian
  operators of the brackets `{·, ·}` and `r {·, ·}` at `q` are `v ↦ P_q(v)` and `v ↦ P_q(r v)`.
* `TauCeti.ProjectiveGeneralLinear.eval_completedSharp_smul_completedOperPoisson`: the anchor of a
  continuous differential `ξ` at `q` is the vector `P_q(ξ(q))`.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. 30 (1985), 1975–2036, for the Poisson structure on opers.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4, for the Poisson structure and isomonodromy on the space of opers.
-/

public section

open scoped LaurentSeries LaurentPolynomial
open MvPolynomial TrivSqZeroExt TauCeti.LaurentCoordinateAlgebra

namespace TauCeti.ProjectiveGeneralLinear

section VectorField

variable {R S : Type*} [CommRing R] [Invertible (2 : R)] [CommRing S] [Algebra R S]
  [Invertible (2 : S)] {q : S⸨X⸩}

/-- The Hamiltonian vector field of the coordinate `q_i` is `P_q(X ^ (-1 - i))`. -/
private theorem eval_completedOperPoisson_coord_coord (i j : ℤ) :
    eval (fun _ ↦ q) (exists_isPoleBound _) (completedOperPoisson R (coord () i) (coord () j)) =
      (operLieDeriv (HahnSeries.single (-1 - i) 1) q).coeff j := by
  have h := aeval_operPoisson_operFunctional_X (R := R) (.T (-1 - i)) q j
  rw [operFunctional_T, sub_sub_cancel] at h
  rw [completedOperPoisson_coord_coord, eval_toOperCompletion, h]
  simp

/-- **The Hamiltonian vector field of a function on opers**: at the oper with coordinate `q`, the
value of `{f, q_j}` is the coefficient of `X ^ j` in `P_q(∇f(q))`. -/
theorem eval_completedOperPoisson_coord (f : LaurentCoordinateAlgebra Unit R) (j : ℤ) :
    eval (fun _ ↦ q) (exists_isPoleBound _) (completedOperPoisson R f (coord () j)) =
      (operLieDeriv (gradient (fun _ ↦ q) (exists_isPoleBound _) f ()) q).coeff j := by
  -- by skewness this is minus the derivative of `f` along the Hamiltonian vector field of `q_j`
  have h := evalFirstOrder_eq_of_derivation (exists_isPoleBound _)
    (exists_isPoleBound fun _ ↦ operLieDeriv (HahnSeries.single (-1 - j) 1) q)
    (completedOperPoisson R (coord () j))
    ((continuous_completedOperPoisson R).comp (.prodMk_right _))
    (fun _ i ↦ eval_completedOperPoisson_coord_coord j i) f
  have h' := congrArg snd h
  rw [snd_evalFirstOrder_eq_sum_residueProductPairing, Fintype.sum_unique,
    residueProductPairing_operLieDeriv_eq_neg_swap] at h'
  rw [← PoissonBracket.apply_skew, map_neg]
  simpa [LaurentSeries.residueProductPairing_apply, HahnSeries.coeff_single_mul, neg_eq_iff_eq_neg]
    using h'.symm

/-- **The first-order flow of a function on opers**:
`g(q + ε P_q(∇f(q))) = g(q) + ε {f, g}(q)` for all functions `f` and `g`. -/
theorem evalFirstOrder_operLieDeriv_gradient (f g : LaurentCoordinateAlgebra Unit R) :
    evalFirstOrder (fun _ ↦ q)
        (fun _ ↦ operLieDeriv (gradient (fun _ ↦ q) (exists_isPoleBound _) f ()) q)
        (exists_isPoleBound _) (exists_isPoleBound _) g =
      inl (eval (fun _ ↦ q) (exists_isPoleBound _) g) +
        inr (eval (fun _ ↦ q) (exists_isPoleBound _) (completedOperPoisson R f g)) :=
  evalFirstOrder_eq_of_derivation _ _ (completedOperPoisson R f)
    ((continuous_completedOperPoisson R).comp (.prodMk_right _))
    (fun _ ↦ eval_completedOperPoisson_coord f) g

/-- **The Hamiltonian operator on the space of opers** at the oper with coordinate `q` is
`v ↦ P_q(v)`. -/
@[simp]
theorem hamiltonianOperator_completedOperPoisson
    (hρ : Continuous fun y : LaurentCoordinateAlgebra Unit R × LaurentCoordinateAlgebra Unit R ↦
      completedOperPoisson R y.1 y.2) (v : Unit → S⸨X⸩) :
    (completedOperPoisson R).hamiltonianOperator hρ (fun _ ↦ q) v =
      fun _ ↦ operLieDeriv (v ()) q := by
  ext ⟨⟩ j
  have hH : derivationValue (fun _ : Unit ↦ q) (exists_isPoleBound _)
      (completedOperPoisson R (coord () j)) (hρ.comp (.prodMk_right (coord () j))) () =
        operLieDeriv (HahnSeries.single (-1 - j) 1) q := by
    ext l
    rw [coeff_derivationValue, eval_completedOperPoisson_coord_coord]
  rw [PoissonBracket.coeff_hamiltonianOperator, Fintype.sum_unique, hH,
    residueProductPairing_operLieDeriv_eq_neg_swap]
  simp [LaurentSeries.residueProductPairing_apply, HahnSeries.coeff_single_mul]

/-- The Hamiltonian operator of the bracket `r {·, ·}` on the space of opers is `v ↦ P_q(r v)`. -/
@[simp]
theorem hamiltonianOperator_smul_completedOperPoisson {r : R}
    (hρ : Continuous fun y : LaurentCoordinateAlgebra Unit R × LaurentCoordinateAlgebra Unit R ↦
      (r • completedOperPoisson R) y.1 y.2) (v : Unit → S⸨X⸩) :
    (r • completedOperPoisson R).hamiltonianOperator hρ (fun _ ↦ q) v =
      fun _ ↦ operLieDeriv (algebraMap R S r • v ()) q := by
  rw [PoissonBracket.hamiltonianOperator_smul _ (continuous_completedOperPoisson R),
    LinearMap.smul_apply, hamiltonianOperator_completedOperPoisson]
  ext1
  rw [Pi.smul_apply, operLieDeriv_smul]

/-- **The Poisson bracket of two functions on opers** is the Hamiltonian operator applied to their
gradients: `{f, g}(q) = Res(∇g(q) P_q(∇f(q)) dX)`. -/
theorem eval_completedOperPoisson (f g : LaurentCoordinateAlgebra Unit R) :
    eval (fun _ ↦ q) (exists_isPoleBound _) (completedOperPoisson R f g) =
      LaurentSeries.residueProductPairing S (gradient (fun _ ↦ q) (exists_isPoleBound _) g ())
        (operLieDeriv (gradient (fun _ ↦ q) (exists_isPoleBound _) f ()) q) := by
  rw [PoissonBracket.eval_apply_eq_sum_residueProductPairing _ (continuous_completedOperPoisson R),
    Fintype.sum_unique, hamiltonianOperator_completedOperPoisson]

/-- **The anchor of a continuous differential on the space of opers**: at the oper with coordinate
`q`, the Hamiltonian derivation of `ξ` for the bracket `r {·, ·}` is the vector `P_q(r ξ(q))`, where
the value `ξ(q)` of `ξ` at `q` is a Laurent series. -/
theorem eval_completedSharp_smul_completedOperPoisson {r : R}
    (hρ : Continuous fun y : LaurentCoordinateAlgebra Unit R × LaurentCoordinateAlgebra Unit R ↦
      (r • completedOperPoisson R) y.1 y.2)
    (ξ : CompletedDifferential Unit R) (g : LaurentCoordinateAlgebra Unit R) :
    eval (fun _ ↦ q) (exists_isPoleBound _)
        ((r • completedOperPoisson R).completedSharp hρ ξ g) =
      (evalFirstOrder (fun _ ↦ q)
        (fun _ ↦ operLieDeriv
          (algebraMap R S r • ξ.valueAt (fun _ ↦ q) (exists_isPoleBound _) ()) q)
        (exists_isPoleBound _) (exists_isPoleBound _) g).snd := by
  rw [← PoissonBracket.snd_evalFirstOrder_hamiltonianOperator_valueAt]
  simp only [hamiltonianOperator_smul_completedOperPoisson]

/-! ### Poisson maps from the functions on opers -/

variable {C : Type*} [CommRing C] [Algebra R C] {ρ : PoissonBracket R C} {r : R}
  {ψ : LaurentCoordinateAlgebra Unit R →ₐ[R] C}
  (hψ : PoissonBracket.IsPoissonHom (r • completedOperPoisson R) ρ ψ)
  {χ : C →ₐ[R] S} (hχ : χ.comp ψ = eval (fun _ ↦ q) (exists_isPoleBound _))

include hψ hχ in
/-- Let `ψ` be a homomorphism from the functions on opers to a Poisson algebra which multiplies the
brackets by `r`, and let `χ` be a point over the oper with coordinate `q`. At `χ` the Hamiltonian
derivation of `ψ f` moves this oper along the vector `P_q(r ∇f(q))`. -/
theorem apply_poissonBracket_eq_snd_evalFirstOrder (f g : LaurentCoordinateAlgebra Unit R) :
    χ (ρ (ψ f) (ψ g)) =
      (evalFirstOrder (fun _ ↦ q)
        (fun _ ↦ operLieDeriv
          (algebraMap R S r • gradient (fun _ ↦ q) (exists_isPoleBound _) f ()) q)
        (exists_isPoleBound _) (exists_isPoleBound _) g).snd := by
  rw [← hψ.map_apply, ← AlgHom.comp_apply, hχ, PoissonBracket.smul_apply, _root_.smul_apply,
    map_smul, eval_completedOperPoisson, snd_evalFirstOrder_eq_sum_residueProductPairing,
    Fintype.sum_unique, operLieDeriv_smul, map_smul, algebraMap_smul]

include hψ hχ in
/-- Let `ψ` be a homomorphism from the functions on opers to a Poisson algebra `C` which multiplies
the brackets by a constant, and let `χ` be a point of `C` over the oper with coordinate `q`. The
anchor of every differential in the `C`-span of the `d (ψ f)` moves this oper at `χ` along a vector
`P_q(v)`. -/
theorem exists_apply_lie_eq_snd_evalFirstOrder {α : ρ.Cotangent}
    (hα : α ∈ Submodule.span C (Set.range fun f ↦ ρ.d (ψ f))) :
    ∃ v : S⸨X⸩, ∀ g, χ ⁅α, ψ g⁆ =
      (evalFirstOrder (fun _ ↦ q) (fun _ ↦ operLieDeriv v q)
        (exists_isPoleBound _) (exists_isPoleBound _) g).snd := by
  simp only [snd_evalFirstOrder_eq_sum_residueProductPairing, Fintype.sum_unique]
  induction hα using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨f, rfl⟩ := hα
    exact ⟨_, fun g ↦ by rw [PoissonBracket.d_lie,
      apply_poissonBracket_eq_snd_evalFirstOrder hψ hχ,
      snd_evalFirstOrder_eq_sum_residueProductPairing, Fintype.sum_unique]⟩
  | zero => exact ⟨0, fun g ↦ by simp⟩
  | add α β _ _ hα hβ =>
    obtain ⟨v, hv⟩ := hα
    obtain ⟨w, hw⟩ := hβ
    exact ⟨v + w, fun g ↦ by rw [add_lie, map_add, hv, hw, operLieDeriv_add, map_add]⟩
  | smul c α _ hα =>
    obtain ⟨v, hv⟩ := hα
    exact ⟨χ c • v, fun g ↦ by
      rw [LieRinehartRing.lie_smul_eq_mul, map_mul, hv, operLieDeriv_smul, map_smul, smul_eq_mul]⟩

end VectorField

end TauCeti.ProjectiveGeneralLinear
