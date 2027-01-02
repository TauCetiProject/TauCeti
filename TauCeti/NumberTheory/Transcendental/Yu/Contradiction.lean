/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.AuxiliaryCoefficients
public import TauCeti.NumberTheory.Transcendental.Yu.MainInduction

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# The contradiction from Yu's auxiliary system

Yu's auxiliary coefficients are constructed over a number field `E`. The Kummer roots needed
for the induction may lie in a larger number field `F`. Keeping these fields distinct lets the
basis monomials of `E` remain independent over `ℚ`, while their images belong to the coefficient
field used for Kummer separation.

This file combines the nonzero integer array of `TauCeti.Yu.exists_auxiliaryCoefficients` with
Yu's main induction. The arithmetic estimates use a uniform majorant for the length of every
row, obtained from the explicit coefficient bound. Consequently they no longer depend on which
integer solution of the initial system was chosen. Under the hypotheses of
`TauCeti.Yu.exists_auxiliaryCoefficients` (in particular the initial equation deficit) and of
`TauCeti.Yu.eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt` (in particular
Kummer independence over a field `F₀` of the parts `y_j` of the `q`-th roots
`γ_j = y_j ε ^ r_j`, `L_n < q ^ J₀` and the final counting inequality), the strict comparisons
between the analytic upper bounds and these arithmetic lower bounds cannot hold at every stage.
The radii, grids, derivative counts and numerical comparisons remain explicit parameters.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113,
  §2.3, Lemma 2.1, §§2.4–2.5, and the proof of Proposition 2.1.
-/

public section

open Finset NormedSpace NumberField Polynomial
open scoped Nat

namespace TauCeti.Yu

variable {ι D : Type*}

/-- On a class with fixed exponent vector, translation and polynomial degree, projection to
Yu's basis index is injective. Thus independence of the basis monomials gives independence on
the class, even though several coefficients share an exponent vector. -/
private theorem linearIndepOn_auxiliary_class {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {ξ : D → V} (hξ : LinearIndependent R ξ)
    (t : Finset ((ℕ × ℕ × (Option ι → ℕ)) × D))
    (i₀ : (ℕ × ℕ × (Option ι → ℕ)) × D) :
    LinearIndepOn R (fun i ↦ ξ i.2)
      {i | i ∈ t ∧ (fun j ↦ (i.1.2.2 j : ℤ)) = (fun j ↦ (i₀.1.2.2 j : ℤ)) ∧
        i.1.1 = i₀.1.1 ∧ i.1.2.1 + 1 = i₀.1.2.1 + 1} := by
  rw [LinearIndepOn]
  apply hξ.comp
  intro x y hxy
  apply Subtype.ext
  refine Prod.ext ?_ hxy
  refine Prod.ext (x.property.2.2.1.trans y.property.2.2.1.symm) (Prod.ext ?_ ?_)
  · exact Nat.add_right_cancel (x.property.2.2.2.trans y.property.2.2.2.symm)
  · funext j
    exact_mod_cast congrFun (x.property.2.1.trans y.property.2.1.symm) j

variable [Fintype ι]

/-- The length of a row on any digit class is bounded uniformly using the integer coefficient
bound and all admissible indices. The maximum with `1` also covers a row of length zero. -/
private theorem auxiliary_arithmetic_log_le
    {aI : (ℕ × ℕ × (Option ι → ℕ)) → D → ℤ} {P : ℝ}
    (hab : ∀ l d, |(aI l d : ℝ)| ≤ P)
    (t : Finset ((ℕ × ℕ × (Option ι → ℕ)) × D))
    (L₁ L₀ q J s τ₀ : ℕ) (b : Option ι → ℤ) (v : ℕ → Option ι → ℤ) (τ : ι → ℕ) :
    let Λ := fun i : (ℕ × ℕ × (Option ι → ℕ)) × D ↦
      |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (i.1.2.1 + 1))).eval
          ((s : ℚ) / q ^ (J + 1) + i.1.1) *
        ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
          ((b none * ((i.1.2.2 (some j) : ℤ) / q ^ J) -
            b (some j) * ((i.1.2.2 none : ℤ) / q ^ J) : ℤ) : ℚ) : ℚ) : ℝ)|
    let d : ℝ := (L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ (J + 1)) ^ ((L₁ + 1) * (L₀ + 1))
    Real.log (d * ∑ i ∈ t with ∀ J' < J, ∀ j, (i.1.2.2 j : ℤ) / q ^ J' % q = v J' j,
      |(aI i.1 i.2 : ℝ)| * Λ i) ≤ Real.log (max 1 (d * ∑ i ∈ t, P * Λ i)) := by
  classical
  intro Λ d
  -- `log X ≤ log⁺ X ≤ log⁺ Y = log (max 1 Y)` for `0 ≤ X ≤ Y`.
  have hX : 0 ≤ d * ∑ i ∈ t with ∀ J' < J, ∀ j, (i.1.2.2 j : ℤ) / q ^ J' % q = v J' j,
      |(aI i.1 i.2 : ℝ)| * Λ i := by positivity
  have hXY : d * ∑ i ∈ t with ∀ J' < J, ∀ j, (i.1.2.2 j : ℤ) / q ^ J' % q = v J' j,
      |(aI i.1 i.2 : ℝ)| * Λ i ≤ d * ∑ i ∈ t, P * Λ i := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hab i.1 i.2) (abs_nonneg _)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ ↦ mul_nonneg ((abs_nonneg _).trans (hab i.1 i.2)) (abs_nonneg _))
  exact (le_max_right 0 _).trans ((Real.posLog_le_posLog (by linarith) hXY).trans_eq
    (Real.posLog_eq_log_max_one (hX.trans hXY)))

variable [Fintype D]

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- The equations constructed over a number field become exactly the stage-zero exponential
sums of the induction after applying the chosen `p`-adic embedding. This is the transport
`TauCeti.Yu.sum_mul_aeval_hasseDeriv_mul_exp_eq_map` with `u = 1` and `m_i = λ₋₁`. -/
private theorem auxiliary_initial_vanishing [CompleteSpace K]
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    (σ : F →+* K) {δ : E} {β : Option ι → E} {ζ : F} {N : ℕ} {r : Option ι → ℕ}
    (hα : ∀ j, ‖σ (algebraMap E F (β j) ^ N * ζ ^ r j) - 1‖ < amiceRadius p 0)
    {e₀ : D → ℕ} {k : D → Option ι → ℕ} {b : Option ι → ℤ} {L₁ : ℕ}
    {u : Finset (ℕ × ℕ × (Option ι → ℕ))}
    {a : (ℕ × ℕ × (Option ι → ℕ)) → D → ℤ} {s τ₀ : ℕ} {τ : ι → ℕ}
    (hz : ∑ l ∈ u, ∑ d, (a l d : F) * algebraMap E F
      (δ ^ e₀ d * (∏ j, β j ^ k d j) *
        (((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (l.2.1 + 1))).eval
          ((s + l.1 : ℕ) : ℚ) * ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
          ((b none * l.2.2 (some j) - b (some j) * l.2.2 none : ℤ) : ℚ) : ℚ) : E)) *
        ∏ j, (algebraMap E F (β j) ^ N * ζ ^ r j) ^ (l.2.2 j * s) = 0) :
    ∑ i ∈ u ×ˢ (univ : Finset D), (a i.1 i.2 : K) *
      σ (∏ o : Option (Option ι), (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)) ^
        (o.elim (e₀ i.2) (k i.2))) * algebraMap ℚ_[p] K
        (aeval ((s + i.1.1 : ℤ_[p]) : ℚ_[p])
          (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (i.1.2.1 + 1))) *
          ∏ j, aeval ((b none * (i.1.2.2 (some j) : ℤ) -
            b (some j) * (i.1.2.2 none : ℤ) : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
      exp ((s : K) * ∑ j, ((i.1.2.2 j : ℤ) : K) *
        log (σ (algebraMap E F (β j)) ^ N * σ ζ ^ r j)) = 0 := by
  have h := sum_mul_aeval_hasseDeriv_mul_exp_eq_map σ (t := u ×ˢ univ) (fun i ↦ a i.1 i.2)
    (fun i ↦ ∏ o : Option (Option ι), (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)) ^
      (o.elim (e₀ i.2) (k i.2)))
    (fun j ↦ algebraMap E F (β j)) ζ (fun j ↦ by simpa only [map_mul, map_pow] using hα j) b
    (l := fun i j ↦ (i.1.2.2 j : ℤ)) (fun _ _ _ ↦ Int.natCast_nonneg _) 1 (fun i ↦ (i.1.1 : ℤ_[p]))
    L₁ (fun i ↦ i.1.2.1 + 1) s (x := fun i ↦ ((s + i.1.1 : ℕ) : ℚ)) (fun _ _ ↦ by push_cast; ring)
    τ₀ τ
  rw [one_mul] at h
  rw [h, ← map_zero σ, ← hz, sum_product]
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, Function.comp_apply,
    map_mul, map_pow, map_prod, map_ratCast, ← Nat.cast_mul, Int.toNat_natCast, mul_assoc]

/-- **The contradiction from Yu's auxiliary system.** Let `E ⊆ F` be number fields, `σ` an
embedding of `F` into the `p`-adic field `K` with `w(z) ^ ρ ≤ ‖σ z‖` at the finite place `w`.
Suppose the monomials `δ ^ e₀ d ∏ j, β j ^ k d j` (with `δ` of finite order and `k d j ≤ M`)
form a `ℚ`-basis of `E`, which need not span `F`, and that their images under `σ` have norm at
most `C`. Let `γ_j ∈ F` be `q`-th roots of `β_j ^ N ζ ^ r_j` lying in the exponential disc,
where `ζ ^ G₀ = δ ^ a`, write `γ_j = y_j ε ^ r_j` with `y_j, ε ∈ F`, let `G₁ ∣ G₀` be prime to `q`,
and assume the Kummer condition: for `q ∤ s` the monomials in the `σ(y_j) ^ s` with exponents
below `q` are linearly independent over a field `F₀ → K` whose image contains the `σ(y_j) ^ q`,
`σ(ε) ^ G₁` and the `σ` images of `δ` and the `β_j`. In Yu's notation `ε` is the root of unity
`ξ` and `y_j = (α_j ^ (1 / q)) ^ (p ^ κ)` (his (2.25)); the admissible exponents satisfy
`G₁ ∣ ∑ j, r_j l_j`, which is what lets the factor `ε ^ r_j` stay outside `F₀`. Let `b` be
the linear form with `b_n ≠ 0` and `‖b_j‖ ≤ ‖b_n‖` in `K`, `A` bound the cross terms
`|b_n| L_j + |b_j| L_n`, and `L_n < q ^ J₀`. For each stage `J < J₀`, let `c J ≥ 1` be a radius
satisfying the convergence condition `hγc` on the reduced linear forms, `Ξ ≥ 1` bound the
logarithms as in `hℓ`, and let `N' J` and `T J` be the grid size and the (nonincreasing)
vanishing order. Assume the initial equation deficit `hdeficit` (with `c₀ > 1`, and `Θ ≥ e`
bounding `lcm(1, …, L₁ + 1)`) and the last-stage counting inequality `hcount`.

Let `P` be the explicit integer coefficient bound of Yu's Lemma 2.1
(`TauCeti.Yu.exists_auxiliaryCoefficients`) and `t` the admissible exponents paired with the
basis indices. Then the analytic upper bounds cannot be smaller, at every stage `J < J₀`, point
`s < N' (J + 1)` with `q ∤ s` and derivative order `(τ₀, τ)` with `τ₀ + ∑ τ ≤ T (J + 1)`, than
the arithmetic lower bounds in which the length of the chosen coefficient row on a support
class is replaced by the uniform majorant `max 1 (denominator * ∑ i ∈ t, P * |Λ_i|)`. This is
the auxiliary-system contradiction in the proof of Yu 1990, Proposition 2.1, with the numerical
comparisons left explicit. -/
theorem not_forall_auxiliary_comparison_lt [DecidableEq ι] [CompleteSpace K]
    {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    (σ : F →+* K) (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {δ : E} (hδ : IsOfFinOrder δ)
    (β : Option ι → E) {V : Option ι → ℝ} (hV : ∀ j, absLogHeight₁ (β j) ≤ V j)
    (e₀ : D → ℕ) (k : D → Option ι → ℕ) {M : ℕ} (hk : ∀ d j, k d j ≤ M)
    (hD : Fintype.card D = Module.finrank ℚ E)
    (hξ : LinearIndependent ℚ fun d ↦ algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))
    {C : ℝ} (hCξ : ∀ d, ‖σ (algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))‖ ≤ C)
    {ζ : F} {a G₀ G₁ N q : ℕ}
    (hG₀ : 0 < G₀) (hG₁ : G₁ ∣ G₀) (hζG : ζ ^ G₀ = algebraMap E F δ ^ a)
    (hq : p.Coprime q) (r : Option ι → ℕ) {γ : Option ι → F}
    (hγ : ∀ j, ‖σ (γ j) - 1‖ < amiceRadius p 0)
    (hγq : ∀ j, γ j ^ q = algebraMap E F (β j) ^ N * ζ ^ r j)
    {y : Option ι → F} {ε : F} (hγy : ∀ j, γ j = y j * ε ^ r j) (hG₁q : G₁.Coprime q)
    {F₀ : Type*} [Field F₀] [Algebra F₀ K] {α₀ : Option ι → F₀}
    (hα₀ : ∀ j, algebraMap F₀ K (α₀ j) = σ (y j) ^ q) {ε₀ : F₀}
    (hε₀ : algebraMap F₀ K ε₀ = σ ε ^ G₁) {η₀ : Option (Option ι) → F₀}
    (hη₀ : ∀ o, algebraMap F₀ K (η₀ o) =
      σ (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)))
    (hli : ∀ s : ℕ, ¬q ∣ s →
      LinearIndependent F₀ fun v : Option ι → Fin q ↦ ∏ j, (σ (y j) ^ s) ^ (v j : ℕ))
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    (L₁ L₀ : ℕ) (L : Option ι → ℕ) {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    {J₀ : ℕ} (hJ₀ : L none < q ^ J₀) {c : ℕ → ℝ} (hc : ∀ J < J₀, 1 ≤ c J)
    (hγc : ∀ J < J₀, ∀ l ∈ (range (L₁ + 1) ×ˢ range (L₀ + 1) ×ˢ
        Fintype.piFinset (fun j ↦ range (L j + 1))).filter (fun l ↦ G₁ ∣ ∑ j, r j * l.2.2 j),
      ‖∑ j : ι, ((((l.2.2 (some j) : ℤ) / q ^ J : ℤ) : K) -
        (b (some j) : K) / (b none : K) * (((l.2.2 none : ℤ) / q ^ J : ℤ) : K)) *
          log (σ (algebraMap E F (β (some j))) ^ N * σ ζ ^ r (some j))‖ * c J <
            (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ)
    (hℓ : ∀ j : ι, ‖log (σ (algebraMap E F (β (some j))) ^ N * σ ζ ^ r (some j))‖ ≤
      Ξ * ‖(b none : K)‖ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    (N' T : ℕ → ℕ) (hT : ∀ J < J₀, T (J + 1) ≤ T J)
    (hcount : (L₁ + 1) * (L₀ + 1) <
      (T J₀ + 1 - ∑ j : ι, L (some j) / q ^ J₀) * #((range (N' J₀)).filter (¬q ∣ ·)))
    {c₀ : ℝ} (hc₀ : 1 < c₀)
    (hdeficit : c₀ * G₀ * #((range (N' 0)).filter (¬q ∣ ·)) *
      (T 0 + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
        (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ))
    {Θ : ℝ} (hΘ : (Nat.lcmUpto (L₁ + 1) : ℝ) ≤ Θ) (hΘe : Real.exp 1 ≤ Θ) :
    let t := (range (L₁ + 1) ×ˢ range (L₀ + 1) ×ˢ
      Fintype.piFinset (fun j ↦ range (L j + 1))).filter (fun l ↦ G₁ ∣ ∑ j, r j * l.2.2 j) ×ˢ
        (univ : Finset D)
    let P := ((((Module.finrank ℚ E * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) *
      (Θ ^ T 0 * (Real.exp 1 * (2 + (N' 0 - 1 : ℕ) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
        (1 + Fintype.card ι * A / T 0) ^ T 0)) *
      Real.exp (∑ j, ((N * (N' 0 - 1) * L j + M : ℕ) : ℝ) * V j)) ^ (c₀ - 1)⁻¹
    ¬∀ J < J₀, ∀ s < N' (J + 1), ¬q ∣ s → ∀ (τ₀ : ℕ) (τ : ι → ℕ),
      τ₀ + ∑ i, τ i ≤ T (J + 1) →
      max (max ((c J)⁻¹ ^ τ₀ * (C * (c J ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ (L₀ + 1)) *
          (‖((N' J / q)! : ℤ_[p])‖ ^ (q - 1) / c J ^ ((range (N' J)).filter (¬q ∣ ·)).card) ^
            (T J + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T J * ‖∏ j, σ (algebraMap E F (β j)) ^ b j - 1‖ / ‖(b none : K)‖ *
          (c J ^ (((range (N' J)).filter (¬q ∣ ·)).card - 1) / ‖((N' J - 1)! : ℤ_[p])‖) ^
            (T J + 1 - (τ₀ + ∑ i, τ i)) *
              (Ξ * c J * max (N' J : ℝ) 1) ^ (T J - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T J * ‖∏ j, σ (algebraMap E F (β j)) ^ b j - 1‖ / ‖(b none : K)‖) <
      Real.exp (-(ρ * (Module.finrank ℚ F *
        Real.log (max 1 ((L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ (J + 1)) ^ ((L₁ + 1) * (L₀ + 1)) *
          ∑ i ∈ t, P *
            |(((hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ (i.1.2.1 + 1))).eval
                ((s : ℚ) / q ^ (J + 1) + i.1.1) *
              ∏ j : ι, (Ring.multichoose (X + 1 : ℚ[X]) (τ j)).eval
                ((b none * ((i.1.2.2 (some j) : ℤ) / q ^ J) -
                  b (some j) * ((i.1.2.2 none : ℤ) / q ^ J) : ℤ) : ℚ) : ℚ) : ℝ)|)) +
        (s / q * N * ∑ j, ((L j / q ^ J : ℕ) : ℝ) * Height.logHeight₁ (algebraMap E F (β j)) +
          ∑ o : Option (Option ι), ((o.elim (univ.sup e₀) (fun _ ↦ M) : ℕ) : ℝ) *
            Height.logHeight₁ (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)))))) := by
  classical
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  intro t P hlt
  have hζ := IsOfFinOrder.of_pow (n := G₀)
    (hζG.symm ▸ ((algebraMap E F).toMonoidHom.isOfFinOrder hδ).pow) hG₀.ne'
  obtain ⟨aI, ⟨l₀, hl₀, hlG, d₀, had₀⟩, hab, haz⟩ :=
    exists_auxiliaryCoefficients hD hδ β hV e₀ k hk ζ hG₀ hG₁ hζG r N b L₁ L₀ L hA
      ((range (N' 0)).filter (¬q ∣ ·)) (S := N' 0 - 1)
      (fun s hs ↦ by have := (mem_range.1 (mem_filter.1 hs).1); omega)
      (T 0) hc₀ hdeficit hΘ hΘe
  have hi₀ : (l₀, d₀) ∈ t := mem_product.2 ⟨mem_filter.2 ⟨hl₀, hlG⟩, mem_univ _⟩
  have hbox (i) (hi : i ∈ t) :
      i.1.1 ≤ L₁ ∧ i.1.2.1 ≤ L₀ ∧ ∀ j, i.1.2.2 j ≤ L j := by
    simpa only [mem_product, mem_range, Fintype.mem_piFinset, Nat.lt_succ_iff] using
      (mem_filter.1 (mem_product.1 hi).1).1
  -- Construct the coefficient array first, then supply its bounds and initial zeros to the
  -- induction. The explicit arguments below keep the basis and Kummer fields distinct.
  have hvanish := eq_zero_of_forall_sum_mul_aeval_hasseDeriv_mul_exp_eq_zero_of_lt
    σ w hσ hζ hq hγ hγq hγy hG₁q hα₀ hε₀ hη₀ hli hb hb_le
    (t := t) (β := fun j ↦ algebraMap E F (β j))
    (l := fun i j ↦ (i.1.2.2 j : ℤ))
    (fun i hi j ↦ ⟨Int.natCast_nonneg _, by exact_mod_cast (hbox i hi).2.2 j⟩)
    (fun i hi ↦ by exact_mod_cast (mem_filter.1 (mem_product.1 hi).1).2)
    hJ₀ hc (fun J hJ i hi ↦ hγc J hJ i.1 (mem_product.1 hi).1)
    hΞ hℓ (a := fun i ↦ aI i.1 i.2)
    (g := fun i o ↦ o.elim (e₀ i.2) (k i.2))
    (G := fun o ↦ o.elim (univ.sup e₀) (fun _ ↦ M))
    (fun i _ o ↦ by cases o with
      | none => exact le_sup (f := e₀) (mem_univ _)
      | some j => exact hk i.2 j)
    ((norm_nonneg _).trans (hCξ d₀)) (fun i _ ↦ by
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one K _)
        (norm_nonneg _)).trans ?_
      simpa only [one_mul, Fintype.prod_option, Option.elim, Function.comp_apply,
        map_mul, map_pow, map_prod] using hCξ i.2)
    (m := fun i ↦ i.1.1) (fun i hi ↦ (hbox i hi).1)
    (e := fun i ↦ i.1.2.1 + 1) (fun i hi ↦ ⟨by omega, Nat.add_le_add_right (hbox i hi).2.1 1⟩)
    hT hcount (fun s hs hsq τ₀ τ hτ ↦ by
      apply auxiliary_initial_vanishing σ
        (fun j ↦ by simpa only [map_mul, map_pow] using
          norm_map_pow_mul_map_pow_sub_one_lt σ (hγ j) (hγq j))
      exact haz s (mem_filter.2 ⟨mem_range.2 hs, hsq⟩) (fun o ↦ o.elim τ₀ τ)
        (by simpa only [Fintype.sum_option, Option.elim] using hτ))
    (fun J hJ v s hs hsq τ₀ τ hτ ↦ (hlt J hJ s hs hsq τ₀ τ hτ).trans_le <|
      Real.exp_le_exp.mpr <| neg_le_neg <| mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left
          (auxiliary_arithmetic_log_le hab t L₁ L₀ q J s τ₀ b v τ) (Nat.cast_nonneg _)) _)
        (w.pos_of_forall_rpow_le_norm σ hσ).le)
    hi₀ (by
      simpa only [Fintype.prod_option, Option.elim, Function.comp_apply,
        map_mul, map_pow, map_prod] using linearIndepOn_auxiliary_class hξ t (l₀, d₀))
  exact had₀ hvanish

end TauCeti.Yu
