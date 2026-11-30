/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.NewtonIdentities
public import TauCeti.MeasureTheory.Measure.NewtonMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The remainder of the equation of the Newton coefficients in `Lᵖ`

Let `σ_z - τ_z` be a family of signed measures on the fibres of a complex line over a base, with
moments `M_k(z) = ∫ Wᵏ d(σ_z - τ_z)` and mixed moments `Q_ℓ(z) = ∫ W^ℓ \bar W d(σ_z - τ_z)`, and let
`b_j` be the Newton coefficients of the moments, the coefficients of the monic polynomial `P_z`
whose roots `R_z` have power sums `M_1, …, M_m`. For a real Cauchy–Riemann operator
`\bar∂ + ν W + μ \bar W`, the `b_j` satisfy

`\bar∂ b_j + j ν b_j + μ ∑_{V ∈ R} \bar V e_{j-1}(R ∖ V) = A_j - μ r_j`,

where `A_j = ∑_{k=1}^{j} (-1)^(k-1) b_{j-k} E_k / k` is the Newton combination of the moment
defects `E_k = \bar∂ M_k + k ν M_k + k μ Q_{k-1}` and
`r_j = ∑_{k=1}^{j} (-1)^(k-1) b_{j-k} q_{k-1}` that of the mixed-moment errors
`q_ℓ = Q_ℓ - ∑_{V ∈ R} V^ℓ \bar V` (`TauCeti.conjWirtingerDeriv_add_esymm_erase_eq_of_newton`).
The left side is the remainder of the equation of the elementary symmetric functions of `m`
points moving by solutions of the operator, whose `Lᵖ` bounds on compact sets drive the
compactness of the coefficients (`TauCeti.exists_strictMono_hasWeakConjWirtingerDerivOn_of_esymm`).

This file bounds that remainder in `Lᵖ` by `A_j` and the mixed-moment errors.

* On a measurable set `K` of the base where the `b_{j-k}` are bounded by `B`, `μ` by `Λ` and the
  mixed-moment errors by `η`, the `Lᵖ(K)` norm of the remainder is at most that of `A_j` plus
  `j B η Λ |K|^(1/p)` (`TauCeti.eLpNorm_conjWirtingerDeriv_add_esymm_erase_le_of_newton`).
* When the fibre measures are carried by a fixed disc and have mass `m`, the coefficients are
  bounded in terms of the disc alone, and the compact moment lemma
  (`TauCeti.exists_forall_norm_integral_sub_sum_roots_le`) makes the mixed-moment errors uniformly
  small once the negative parts `τ_z` and the Newton variances `∫ |P_z|² dσ_z` are. So for every
  `ε > 0` there is `δ > 0` such that, when they are at most `δ` on `K`, the `Lᵖ(K)` norm of the
  remainder is at most that of `A_j` plus `ε |K|^(1/p)`
  (`TauCeti.exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_le`).

In Taubes's analysis of Seiberg–Witten solutions concentrating along a pseudoholomorphic curve,
`σ_z - τ_z` is the normalized curvature density on the normal discs, its negative part and Newton
variance tend to zero with the scale, and the coupled estimate bounds `A_j` in `L^{p_m}`; the
second statement then bounds the remainder in `L^{p_m}`. The recursion of the Newton coefficients
used here is `TauCeti.mul_newtonCoeff_eq_sum_Icc`, and their roots are those of
`TauCeti.newtonPolynomial`.

## Main results

* `TauCeti.eLpNorm_conjWirtingerDeriv_add_esymm_erase_le_of_newton`: the `Lᵖ` bound of the
  remainder by `A_j` and the mixed-moment errors.
* `TauCeti.exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_le`: the `Lᵖ` bound of the
  remainder by `A_j` for nearly atomic fibre measures.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Finset Filter Topology ComplexConjugate MeasureTheory Metric
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V]

/-- **The remainder of the equation of the Newton coefficients in `Lᵖ`.** Let `K` be a measurable
set of the base, and suppose that at every point of `K` the hypotheses of
`TauCeti.conjWirtingerDeriv_add_esymm_erase_eq_of_newton` hold, with `(0,1)`-forms `ν`, `μ` and
mixed moments `Q`. If on `K` the coefficients `b_i`, `i < j`, are bounded by `B`, the form `μ` by
`Λ`, and the mixed-moment errors `q_ℓ = Q_ℓ - ∑_{V ∈ R} V^ℓ \bar V`, `ℓ < j`, by `η`, then for
`p ≥ 1` the remainder `\bar∂ b_j + j ν b_j + μ ∑_{V ∈ R} \bar V e_{j-1}(R ∖ V)`, if it is almost
everywhere strongly measurable on `K`, satisfies

`‖remainder‖_{Lᵖ(K)} ≤ ‖A_j‖_{Lᵖ(K)} + j B η Λ |K|^(1/p)`,

where `A_j = ∑_{k=1}^{j} (-1)^(k-1) b_{j-k} E_k / k` and
`E_k = \bar∂ M_k + k ν M_k + k μ Q_{k-1}`. -/
theorem eLpNorm_conjWirtingerDeriv_add_esymm_erase_le_of_newton {b M Q : ℕ → V → ℂ}
    {ν μ : V → V →L⋆[ℂ] ℂ} {R : V → Multiset ℂ} {K : Set V} {j : ℕ} (hK : MeasurableSet K)
    (hb₀ : ∀ x ∈ K, b 0 =ᶠ[𝓝 x] 1)
    (hb : ∀ x ∈ K, ∀ i ≤ j, ∀ᶠ y in 𝓝 x,
      (i : ℂ) * b i y = ∑ k ∈ Icc 1 i, (-1) ^ (k - 1) * b (i - k) y * M k y)
    (hM : ∀ x ∈ K, ∀ k ∈ Icc 1 j, DifferentiableAt ℝ (M k) x)
    (hR : ∀ x ∈ K, ∀ i < j, b i x = (R x).esymm i) (hj : 0 < j) {B Λ η : ℝ}
    (hB : ∀ x ∈ K, ∀ i < j, ‖b i x‖ ≤ B) (hμ : ∀ x ∈ K, ‖μ x‖ ≤ Λ)
    (hq : ∀ x ∈ K, ∀ ℓ < j, ‖Q ℓ x - ((R x).map fun w ↦ w ^ ℓ * conj w).sum‖ ≤ η)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : Measure V)
    (hr : AEStronglyMeasurable (fun x ↦ conjWirtingerDeriv (b j) x + (j * b j x) • ν x +
      ((R x).map fun w ↦ conj w * ((R x).erase w).esymm (j - 1)).sum • μ x) (ρ.restrict K)) :
    eLpNorm (fun x ↦ conjWirtingerDeriv (b j) x + (j * b j x) • ν x +
        ((R x).map fun w ↦ conj w * ((R x).erase w).esymm (j - 1)).sum • μ x) p (ρ.restrict K) ≤
      eLpNorm (fun x ↦ ∑ k ∈ Icc 1 j, ((-1) ^ (k - 1) * b (j - k) x / k) •
          (conjWirtingerDeriv (M k) x + (k * M k x) • ν x + (k * Q (k - 1) x) • μ x)) p
          (ρ.restrict K) +
        ρ K ^ p.toReal⁻¹ * ENNReal.ofReal (j * B * η * Λ) := by
  set A := fun x ↦ ∑ k ∈ Icc 1 j, ((-1) ^ (k - 1) * b (j - k) x / k) •
    (conjWirtingerDeriv (M k) x + (k * M k x) • ν x + (k * Q (k - 1) x) • μ x)
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  -- Without measurability `‖A_j‖_{Lᵖ(K)}` is infinite.
  by_cases! hA : ¬AEStronglyMeasurable A (ρ.restrict K)
  · simp [eLpNorm_of_not_aestronglyMeasurable hA]
  -- The constants are nonnegative, as bounds of norms at a point of `K`.
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB x₀ hx₀ 0 hj)
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans (hq x₀ hx₀ 0 hj)
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans (hμ x₀ hx₀)
  -- At each point of `K` the remainder is `A_j` up to `μ` times the Newton combination of the
  -- mixed-moment errors, of norm at most `j B η Λ`.
  have hpt : ∀ x ∈ K, ‖conjWirtingerDeriv (b j) x + (j * b j x) • ν x +
      ((R x).map fun w ↦ conj w * ((R x).erase w).esymm (j - 1)).sum • μ x‖ ≤
        ‖A x‖ + j * B * η * Λ := by
    intro x hx
    rw [conjWirtingerDeriv_add_esymm_erase_eq_of_newton (hb₀ x hx) (hb x hx) (hM x hx) (ν x)
      (μ x) (fun ℓ ↦ Q ℓ x) (hR x hx) hj]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul]
    have hsum : ‖∑ k ∈ Icc 1 j, (-1) ^ (k - 1) * b (j - k) x *
        (Q (k - 1) x - ((R x).map fun w ↦ w ^ (k - 1) * conj w).sum)‖ ≤ j * (B * η) := by
      refine (norm_sum_le_of_le (n := fun _ ↦ B * η) _ fun k hk ↦ ?_).trans_eq (by simp)
      simp only [mem_Icc] at hk
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul (hB x hx _ (by omega)) (hq x hx _ (by omega)) (norm_nonneg _) hB₀
    rw [show (j : ℝ) * B * η * Λ = j * (B * η) * Λ by ring]
    exact mul_le_mul hsum (hμ x hx) (norm_nonneg _) (by positivity)
  have hc : 0 ≤ (j : ℝ) * B * η * Λ := by positivity
  calc eLpNorm _ p (ρ.restrict K)
      ≤ eLpNorm (fun x ↦ ‖A x‖ + j * B * η * Λ) p (ρ.restrict K) :=
        eLpNorm_mono_ae_real hr ((ae_restrict_mem hK).mono hpt)
    _ ≤ eLpNorm (fun x ↦ ‖A x‖) p (ρ.restrict K) +
          eLpNorm (fun _ ↦ (j : ℝ) * B * η * Λ) p (ρ.restrict K) :=
        eLpNorm_add_le hp
    _ ≤ eLpNorm A p (ρ.restrict K) + ρ K ^ p.toReal⁻¹ * ENNReal.ofReal (j * B * η * Λ) := by
        rw [eLpNorm_norm A hA]
        gcongr
        simpa [Measure.restrict_apply_univ] using eLpNorm_le_of_ae_bound (p := p)
          (μ := ρ.restrict K) (aestronglyMeasurable_const (b := (j : ℝ) * B * η * Λ))
          (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg hc).le)

/-- The Newton coefficients `b_i`, `i ≤ j`, of a signed measure `σ - τ` of mass `m` carried by the
closed disc of radius `R ≥ 0`, with negative part `τ(ℂ) ≤ 1`, are bounded by `((m + 3) R + 1)ʲ`. -/
private theorem norm_newtonCoeff_integral_pow_sub_le_of_le_one {σ τ : Measure ℂ}
    [IsFiniteMeasure σ] [IsFiniteMeasure τ] {R : ℝ} (hR : 0 ≤ R) (hσR : σ (closedBall 0 R)ᶜ = 0)
    (hτR : τ (closedBall 0 R)ᶜ = 0) {m : ℕ} (hmass : σ.real Set.univ - τ.real Set.univ = m)
    (hτ : τ.real Set.univ ≤ 1) {i j : ℕ} (hij : i ≤ j) :
    ‖newtonCoeff (fun k ↦ ∫ w, w ^ k ∂σ - ∫ w, w ^ k ∂τ) i‖ ≤ ((m + 3) * R + 1) ^ j := by
  -- The total variation is `σ(ℂ) + τ(ℂ) = m + 2 τ(ℂ) ≤ m + 2`.
  have hV : (σ.real Set.univ + τ.real Set.univ + 1) * R ≤ (m + 3) * R + 1 := by
    nlinarith [measureReal_nonneg (μ := τ) (s := Set.univ)]
  refine (norm_newtonCoeff_integral_pow_sub_le hR hσR hτR i).trans
    ((pow_le_pow_left₀ (by positivity) hV i).trans (pow_le_pow_right₀ ?_ hij))
  nlinarith

/-- **The remainder of the equation of the Newton coefficients of nearly atomic measures.** Fix a
degree `m`, a radius `R ≥ 0`, a bound `Λ`, an order `0 < j ≤ m` and `ε > 0`. There is `δ > 0` with
the following property. Let `K` be a measurable set of the base, and for `x ∈ K` let `σ_x - τ_x` be
a signed measure on `ℂ` given by finite measures carried by the closed disc of radius `R`, of mass
`m`, whose negative part `τ_x` and Newton variance `∫ |P_x|² dσ_x` are at most `δ`, where `P_x` is
the Newton polynomial of degree `m` of its moments. Let `M_k` and `Q_ℓ` be functions equal on `K`
to the moments `∫ Wᵏ d(σ_x - τ_x)` and the mixed moments `∫ W^ℓ \bar W d(σ_x - τ_x)`, with
`M_1, …, M_j` real differentiable at the points of `K`, let `b_i` be the Newton coefficients of
the `M_k` and `Z_x` the roots of `P_x`, and let `ν`, `μ` be `(0,1)`-forms with `‖μ‖ ≤ Λ` on `K`.
Then for `p ≥ 1` the remainder `\bar∂ b_j + j ν b_j + μ ∑_{V ∈ Z_x} \bar V e_{j-1}(Z_x ∖ V)`, if
it is almost everywhere strongly measurable on `K`, satisfies

`‖remainder‖_{Lᵖ(K)} ≤ ‖A_j‖_{Lᵖ(K)} + ε |K|^(1/p)`,

where `A_j = ∑_{k=1}^{j} (-1)^(k-1) b_{j-k} E_k / k` and
`E_k = \bar∂ M_k + k ν M_k + k μ Q_{k-1}`. -/
theorem exists_forall_eLpNorm_conjWirtingerDeriv_add_esymm_erase_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : 0 < j) (hjm : j ≤ m) :
    ∃ δ > 0, ∀ {M Q : ℕ → V → ℂ} {ν μ : V → V →L⋆[ℂ] ℂ} {K : Set V} (σ τ : V → Measure ℂ),
      MeasurableSet K → (∀ x ∈ K, IsFiniteMeasure (σ x)) → (∀ x ∈ K, IsFiniteMeasure (τ x)) →
      (∀ x ∈ K, σ x (closedBall 0 R)ᶜ = 0) → (∀ x ∈ K, τ x (closedBall 0 R)ᶜ = 0) →
      (∀ x ∈ K, (σ x).real Set.univ - (τ x).real Set.univ = m) →
      (∀ x ∈ K, (τ x).real Set.univ ≤ δ) →
      (∀ x ∈ K, ∀ k, M k x = ∫ w, w ^ k ∂σ x - ∫ w, w ^ k ∂τ x) →
      (∀ x ∈ K, ∀ ℓ, Q ℓ x = ∫ w, w ^ ℓ * conj w ∂σ x - ∫ w, w ^ ℓ * conj w ∂τ x) →
      (∀ x ∈ K, ∫ w, ‖(newtonPolynomial (fun k ↦ M k x) m).eval w‖ ^ 2 ∂σ x ≤ δ) →
      (∀ x ∈ K, ∀ k ∈ Icc 1 j, DifferentiableAt ℝ (M k) x) → (∀ x ∈ K, ‖μ x‖ ≤ Λ) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ ρ : Measure V,
      AEStronglyMeasurable (fun x ↦
        conjWirtingerDeriv (fun y ↦ newtonCoeff (fun k ↦ M k y) j) x +
          (j * newtonCoeff (fun k ↦ M k x) j) • ν x +
          ((newtonPolynomial (fun k ↦ M k x) m).roots.map fun w ↦
            conj w * ((newtonPolynomial (fun k ↦ M k x) m).roots.erase w).esymm (j - 1)).sum •
            μ x) (ρ.restrict K) →
      eLpNorm (fun x ↦
          conjWirtingerDeriv (fun y ↦ newtonCoeff (fun k ↦ M k y) j) x +
            (j * newtonCoeff (fun k ↦ M k x) j) • ν x +
            ((newtonPolynomial (fun k ↦ M k x) m).roots.map fun w ↦
              conj w * ((newtonPolynomial (fun k ↦ M k x) m).roots.erase w).esymm (j - 1)).sum •
              μ x) p (ρ.restrict K) ≤
        eLpNorm (fun x ↦ ∑ k ∈ Icc 1 j,
            ((-1) ^ (k - 1) * newtonCoeff (fun k ↦ M k x) (j - k) / k) •
              (conjWirtingerDeriv (M k) x + (k * M k x) • ν x + (k * Q (k - 1) x) • μ x)) p
            (ρ.restrict K) +
          ρ K ^ p.toReal⁻¹ * ENNReal.ofReal ε := by
  -- The coefficients of a measure of mass `m` on the disc, with negative part at most `1`, are
  -- bounded by `B`; the mixed-moment errors are then made at most `η` by the moment lemma.
  set B : ℝ := ((m + 3) * R + 1) ^ j
  have hB : 0 < B := by positivity
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hΛ : (0 : ℝ) < |Λ| + 1 := by positivity
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, (j : ℝ) * B * η * (|Λ| + 1) = ε :=
    ⟨ε / (j * B * (|Λ| + 1)), div_pos hε (mul_pos (mul_pos hj' hB) hΛ), by
      field_simp [hj'.ne', hB.ne', hΛ.ne']⟩
  choose δf hδf hδ using fun ℓ : ℕ ↦ exists_forall_norm_integral_sub_sum_roots_le m R
    (g := fun w : ℂ ↦ w ^ ℓ * conj w) (by fun_prop) hη
  have hne : (range j).Nonempty := ⟨0, mem_range.2 hj⟩
  refine ⟨min 1 ((range j).inf' hne δf), lt_min one_pos ((lt_inf'_iff _).2 fun ℓ _ ↦ hδf ℓ), ?_⟩
  intro M Q ν μ K σ τ hK hσ hτ hσR hτR hmass hτδ hMdef hQdef hvar hMd hμ p hp ρ hr
  have hδℓ (ℓ : ℕ) (hℓ : ℓ < j) : min 1 ((range j).inf' hne δf) ≤ δf ℓ :=
    (min_le_right _ _).trans (inf'_le _ (mem_range.2 hℓ))
  have hMx (x : V) (hx : x ∈ K) :
      (fun k ↦ M k x) = fun k ↦ ∫ w, w ^ k ∂σ x - ∫ w, w ^ k ∂τ x :=
    funext (hMdef x hx)
  refine (eLpNorm_conjWirtingerDeriv_add_esymm_erase_le_of_newton
    (b := fun i y ↦ newtonCoeff (fun k ↦ M k y) i) (Q := Q)
    (R := fun x ↦ (newtonPolynomial (fun k ↦ M k x) m).roots) (B := B) (η := η) hK
    (fun x _ ↦ .of_forall fun y ↦ by simp)
    (fun x _ i _ ↦ .of_forall fun y ↦ mul_newtonCoeff_eq_sum_Icc _ i) hMd
    (fun x _ i hi ↦ (esymm_roots_newtonPolynomial _ (by omega)).symm) hj (fun x hx i hi ↦ ?_) hμ
    (fun x hx ℓ hℓ ↦ ?_) hp ρ hr).trans ?_
  · have := hσ x hx
    have := hτ x hx
    simp only [hMx x hx]
    exact norm_newtonCoeff_integral_pow_sub_le_of_le_one hR (hσR x hx) (hτR x hx) (hmass x hx)
      ((hτδ x hx).trans (min_le_left _ _)) hi.le
  · -- The mixed-moment errors, from the compact moment lemma.
    have := hσ x hx
    have := hτ x hx
    have hv := hvar x hx
    rw [hMx x hx] at hv
    simp only [hQdef x hx, hMx x hx]
    exact hδ ℓ (σ x) (τ x) (hσR x hx) (hτR x hx) (hmass x hx)
      ((hτδ x hx).trans (hδℓ ℓ hℓ)) (hv.trans (hδℓ ℓ hℓ))
  · gcongr
    calc (j : ℝ) * B * η * Λ ≤ j * B * η * (|Λ| + 1) := by
          gcongr
          linarith [le_abs_self Λ]
      _ = ε := hηε

end TauCeti
