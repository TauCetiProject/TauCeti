/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GaugeChart.JacobianBound
public import TauCeti.RingTheory.Henselian.Approximation.Newton

/-!
# Effective approximation of solutions of the gauge chart equations

Let `A` be an `O`-algebra which is `p`-adically complete and `p`-torsion free, and let
`G₁, …, G₅` be the equations of one of the three polynomial gauge charts
(`TauCeti.GaugeChart.equations`), with coefficients in `O`. If a point `b ∈ A⁸` solves the
equations modulo `p ^ n` with `n > 6`, and the coordinate `invertedCoordinate w` is a unit at
`b`, then there is an exact solution `b°` with `b° ≡ b` modulo `p ^ (n - 3)` (BHHMS23, proof of
Proposition 4.2.1, pp. 31–32).

This is Elkik's approximation lemma with `h = 3`. The effective Jacobian bound
`p³ ∈ (G₁, …, G₅) + J₅`
(`TauCeti.GaugeChart.apply_C_pow_three_mem_map_ideal_sup_jacobianMinorsIdeal`), evaluated at
`b`, puts `p³` in Elkik's Jacobian ideal at `b` modulo `p ^ (n - 3)`; then damped Newton
iteration (`TauCeti.HenselianApproximation.exists_eval_eq_zero_of_isAdicComplete_span_singleton`)
converges to an exact solution. The comparison of the polynomial model of a chart with the actual
deformation-theoretic chart, modulo a power of `p` depending on the genericity of the type, uses
this to produce a map from the model to the actual chart.

## Main results

* `TauCeti.GaugeChart.pow_three_mem_map_elkikJacobianIdeal_sup_span`: the Jacobian bound at a point
  where the inverted coordinate is a unit.
* `TauCeti.GaugeChart.exists_aeval_equations_eq_zero`: effective approximation of approximate
  solutions by exact ones.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod `p` cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128; arXiv:2009.03127v7, proof of
  Proposition 4.2.1 (pp. 31–32).
* R. Elkik, *Solutions d'équations à coefficients dans un anneau hensélien*, Ann. Sci. École
  Norm. Sup. (4) 6 (1973), §0.2 and Lemme 1, pp. 555–557.
-/

public section

namespace TauCeti.GaugeChart

open MvPolynomial

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]

/-- **The Jacobian bound at a point.** When `2` is a unit of `O`, the chart equations hold at
`b ∈ A⁸` modulo `p ^ m`, and the coordinate `invertedCoordinate w` is a unit at `b`, then `p³`
lies in Elkik's Jacobian ideal of the equations (with coefficients moved to `A`) evaluated at
`b`, modulo `p ^ m`. -/
theorem pow_three_mem_map_elkikJacobianIdeal_sup_span (w : Shape) (a : O) {p : O}
    (h2 : IsUnit (2 : O)) (b : Param → A)
    (hb : IsUnit (aeval b (invertedCoordinate w : MvPolynomial Param O))) {m : ℕ}
    (hG : ∀ i, algebraMap O A p ^ m ∣ aeval b (equations w a p i)) :
    algebraMap O A p ^ 3 ∈
      (elkikJacobianIdeal fun i ↦ map (algebraMap O A) (equations w a p i)).map (eval b) ⊔
        Ideal.span {algebraMap O A p ^ m} := by
  let φ : MvPolynomial Param O →+* A := (aeval b).toRingHom
  have hφ : φ = (eval b).comp (map (algebraMap O A)) := by
    ext : 2 <;> simp [φ]
  have hbound := apply_C_pow_three_mem_map_ideal_sup_jacobianMinorsIdeal w a (p := p) h2 φ hb
  rw [Ideal.map_sup] at hbound
  have hφp : φ (C (p ^ 3)) = algebraMap O A p ^ 3 := by simp [φ]
  rw [hφp] at hbound
  -- The chart ideal maps into `(p ^ m)`, since every equation vanishes there at `b`.
  have hideal : (ideal w a p).map φ ≤ Ideal.span {algebraMap O A p ^ m} := by
    rw [ideal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hG i)
  -- The minor ideal maps into Elkik's ideal, after moving the coefficients to `A`.
  have hminors : (jacobianMinorsIdeal (equations w a p) Finset.univ).map φ ≤
      (elkikJacobianIdeal fun i ↦ map (algebraMap O A) (equations w a p i)).map (eval b) := by
    rw [hφ, ← Ideal.map_map, map_jacobianMinorsIdeal]
    exact Ideal.map_mono (jacobianMinorsIdeal_univ_le_elkikJacobianIdeal _)
  exact ((sup_le_sup hideal hminors).trans (sup_comm _ _).le) hbound

/-- **Effective approximation in the gauge charts** (BHHMS23, proof of Proposition 4.2.1, after
Elkik, Lemme 1, with `h = 3`). Let `A` be a `p`-adically complete `p`-torsion-free `O`-algebra,
with `2` a unit of `O`. If `b ∈ A⁸` is a point at which the coordinate `invertedCoordinate w` is
a unit and the chart equations vanish modulo `p ^ n` with `n > 6`, there is an exact solution
`b'` of the chart equations with `b' ≡ b` modulo `p ^ (n - 3)`. -/
theorem exists_aeval_equations_eq_zero (w : Shape) (a : O) {p : O} (h2 : IsUnit (2 : O))
    [IsAdicComplete (Ideal.span {algebraMap O A p}) A] (hp : IsLeftRegular (algebraMap O A p))
    (b : Param → A) (hb : IsUnit (aeval b (invertedCoordinate w : MvPolynomial Param O)))
    {n : ℕ} (hn : 6 < n) (hG : ∀ i, algebraMap O A p ^ n ∣ aeval b (equations w a p i)) :
    ∃ b' : Param → A, (∀ k, algebraMap O A p ^ (n - 3) ∣ b' k - b k) ∧
      ∀ i, aeval b' (equations w a p i) = 0 := by
  have heval (c : Param → A) (i : Fin 5) :
      eval c (map (algebraMap O A) (equations w a p i)) = aeval c (equations w a p i) := by
    rw [eval_map, aeval_def]
  have hjac := pow_three_mem_map_elkikJacobianIdeal_sup_span w a h2 b hb (m := n - 3)
    fun i ↦ (pow_dvd_pow _ (Nat.sub_le n 3)).trans (hG i)
  obtain ⟨b', hb'b, hb', -⟩ :=
    HenselianApproximation.exists_eval_eq_zero_of_isAdicComplete_span_singleton (algebraMap O A p)
      (fun i ↦ map (algebraMap O A) (equations w a p i)) b (h := 3) (by omega) (hp.pow 3)
      (fun i ↦ heval b i ▸ hG i) hjac
  exact ⟨b', hb'b, fun i ↦ heval b' i ▸ hb' i⟩

end TauCeti.GaugeChart
