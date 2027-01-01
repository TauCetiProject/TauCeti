/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Regular.Locus
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.VectorField
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Value
public import TauCeti.RingTheory.Poisson.CompletedCotangent
import TauCeti.Algebra.Ring.Invertible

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
* `TauCeti.ProjectiveGeneralLinear.completedOperPoisson_residueFunctional_residueFunctional`: the
  brackets of the linear functions `H_a = Res(a q dX)`, with their central term.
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

/-- **The Poisson bracket of two functions on opers** is the Hamiltonian operator applied to their
gradients: `{f, g}(q) = Res(∇g(q) P_q(∇f(q)) dX)`. -/
theorem eval_completedOperPoisson (f g : LaurentCoordinateAlgebra Unit R) :
    eval (fun _ ↦ q) (exists_isPoleBound _) (completedOperPoisson R f g) =
      LaurentSeries.residueProductPairing S (gradient (fun _ ↦ q) (exists_isPoleBound _) g ())
        (operLieDeriv (gradient (fun _ ↦ q) (exists_isPoleBound _) f ()) q) := by
  have h := congrArg snd (evalFirstOrder_operLieDeriv_gradient (q := q) f g)
  rw [snd_evalFirstOrder_eq_sum_residueProductPairing, Fintype.sum_unique] at h
  simpa using h.symm

/-- **The brackets of the linear functions**: the functions `H_a = Res(a q dX)` satisfy
`{H_a, H_b} = H_(a' b - a b') - (1/2) Res(b a''' dX)`. -/
theorem completedOperPoisson_residueFunctional_residueFunctional (a b : R⸨X⸩) :
    completedOperPoisson R (residueFunctional () a) (residueFunctional () b) =
      residueFunctional () (relativeLaurentSeriesDerivation R R a * b -
        a * relativeLaurentSeriesDerivation R R b) -
          algebraMap R _ (⅟2 * (b * relativeLaurentSeriesDerivation R R
            (relativeLaurentSeriesDerivation R R (relativeLaurentSeriesDerivation R R a))).coeff
              (-1)) := by
  ext N : 1
  let _ : Invertible (2 : Stage Unit R N) :=
    invertibleTwoOfRingHom (algebraMap R (Stage Unit R N))
  -- `g` extends the scalars of Laurent series from `R` to the stage.
  let g := HahnSeries.mapAlgHom (Γ := ℤ) (Algebra.ofId R (Stage Unit R N))
  have hgD (x : R⸨X⸩) : g (relativeLaurentSeriesDerivation R R x) =
      LaurentSeries.derivative (Stage Unit R N) (g x) := by
    rw [← relativeLaurentSeriesDerivation_apply R, relativeLaurentSeriesDerivation_mapAlgHom]
  have hq : genericTuple Unit R N = fun _ ↦ genericTuple Unit R N () := funext fun ⟨⟩ ↦ rfl
  -- the linear term of the bracket
  have hlin (c : R⸨X⸩) : proj N (residueFunctional () c) =
      LaurentSeries.residueProductPairing _ (genericTuple Unit R N ()) (g c) := by
    rw [← eval_genericTuple, eval_residueFunctional, LaurentSeries.residueProductPairing_apply,
      LaurentSeries.residueProductPairing_apply, mul_comm]
  -- the central term of the bracket
  have hcen (c : R⸨X⸩) : proj N (algebraMap R _ (⅟2 * c.coeff (-1))) = ⅟2 * (g c).coeff (-1) := by
    rw [AlgHom.commutes, map_mul, TauCeti.map_invOf_ofNat]
    simp [g, Algebra.ofId_apply]
  have hbr : proj N (completedOperPoisson R (residueFunctional () a) (residueFunctional () b)) =
      LaurentSeries.residueProductPairing _ (g b)
        (operLieDeriv (g a) (genericTuple Unit R N ())) := by
    have h := eval_completedOperPoisson (q := genericTuple Unit R N ()) (residueFunctional () a)
      (residueFunctional () b)
    simp only [← hq, eval_genericTuple, gradient_residueFunctional, Pi.single_eq_same] at h
    exact h
  rw [map_sub, hbr, hlin, hcen, residueProductPairing_operLieDeriv]
  simp only [hgD, map_sub, map_mul, LaurentSeries.residuePairing_apply, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id_eq]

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
  -- on the differentials of the coordinates this is the Hamiltonian vector field of `-r g`
  rw [PoissonBracket.eval_completedSharp_eq_sum_residueProductPairing _ hρ (exists_isPoleBound _)
    (u := fun _ ↦ -(algebraMap R S r •
      operLieDeriv (gradient (fun _ ↦ q) (exists_isPoleBound _) g ()) q)) (fun ⟨⟩ j ↦ by
        simp [← PoissonBracket.apply_skew _ (coord () j) g, eval_completedOperPoisson_coord,
          Algebra.smul_def])]
  simp [snd_evalFirstOrder_eq_sum_residueProductPairing, operLieDeriv_smul,
    residueProductPairing_operLieDeriv_eq_neg_swap (gradient _ _ g ()), -algebraMap_smul]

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
