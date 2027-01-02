/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Admissible

import TauCeti.Algebra.BigOperators.Sym
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Finite-volume Gibbs measures of lattice scalar fields

A lattice scalar field on a finite set `V` of sites is a random configuration `φ : V → ℝ`. Its law
is built from a single-site measure `ρ` on `ℝ` and a *coupling* `J : Sym2 V → ℝ`, a real number
`J_{xy}` for each unordered pair `{x, y}` of sites. The Hamiltonian is
`H_{V,J}(φ) = -∑_{{x,y}, x ≠ y} J_{xy} φ_x φ_y`, the sum over unordered pairs of distinct sites, so
the diagonal values `J_{xx}` play no role. The partition function is
`Z_{V,J}(ρ) = ∫ exp (-H_{V,J}) dρ^{⊗V} ∈ [0, ∞]`, positive for a nonzero σ-finite `ρ`, and the
finite-volume Gibbs measure
`μ_{V,J,ρ} = Z⁻¹ exp (-H_{V,J}) · ρ^{⊗V}` is the exponential tilt of the product measure by `-H`.
These are the finite-volume φ⁴ and Ising measures when `ρ` is the φ⁴ or the Ising single-site
measure; correlation inequalities and infinite-volume limits are statements about them.

When `Z` is finite (the triple `(V, J, ρ)` is *stable*) and `ρ` is a nonzero σ-finite measure, the
Gibbs measure is a probability measure; when `Z = ∞` it is the zero measure. Since
`-H_{V,J}(φ) ≤ (K / 2) ∑_x φ_x²` whenever every row sum `∑_{y ≠ x} |J_{xy}|` is at most `K`, an
admissible single-site measure makes every coupling stable, with
`Z ≤ (∫ exp (K φ² / 2) dρ)^{|V|}`.

## Main declarations

* `TauCeti.LatticeFieldTheory.Edge V`: the unordered pairs of distinct sites.
* `TauCeti.LatticeFieldTheory.hamiltonian J φ`: the pair Hamiltonian, a sum over the
  non-diagonal unordered pairs; `hamiltonian_eq_sum_sum` writes it as minus one half of the sum
  over ordered pairs of distinct sites. The Hamiltonian, the partition function and the Gibbs
  measure depend only on the coupling between distinct sites (`hamiltonian_congr`,
  `partitionFunction_congr`, `gibbsMeasure_congr`). The Hamiltonian is a quadratic form in the
  field, so it satisfies the parallelogram law (`hamiltonian_add_add_hamiltonian_sub`), and it is
  linear in the coupling (`hamiltonian_add_left`, `hamiltonian_smul_left`).
* `TauCeti.LatticeFieldTheory.partitionFunction J ρ`: the partition function, in `ℝ≥0∞`.
  It is positive for a nonzero σ-finite `ρ` (`partitionFunction_pos`), finite exactly when
  `exp (-H)` is integrable (`partitionFunction_ne_top_iff`), and its real part is the Bochner
  integral of `exp (-H)` (`toReal_partitionFunction`).
* `TauCeti.LatticeFieldTheory.gibbsMeasure J ρ`: the tilt of `ρ^{⊗V}` by `-H`; it has density
  `exp (-H) / Z` (`gibbsMeasure_eq_withDensity`), so that real expectations are the ratios
  `⟨F⟩ = (∫ F exp (-H) dρ^{⊗V}) / Z` (`integral_gibbsMeasure_eq_div`), and it is a probability
  measure for stable triples (`isProbabilityMeasure_gibbsMeasure`).
* Stability: `neg_hamiltonian_le` bounds `-H` by the row sums of `|J|`, and
  `abs_hamiltonian_le` bounds `|H|` in the same way, `abs_hamiltonian_le_card_mul_norm` bounds it
  by the supremum norm of `J`,
  `partitionFunction_le_ofReal` bounds `Z`, and `IsAdmissible.partitionFunction_ne_top` makes
  every coupling stable for an admissible single-site measure.
* Degenerate cases: for `J = 0`, or at most one site, the Gibbs measure of a probability measure
  is the product measure (`gibbsMeasure_zero_left`, `gibbsMeasure_of_subsingleton`); for one site
  it is `ρ` (`gibbsMeasure_map_eval_of_unique`); for no site it is a Dirac measure
  (`gibbsMeasure_of_isEmpty`); if the product measure is zero, so is the Gibbs measure
  (`gibbsMeasure_of_pi_eq_zero`).
* Relabelling: for a bijection `e : W ≃ V`, the image of `μ_{V,J,ρ}` under `φ ↦ φ ∘ e` is the
  Gibbs measure on `W` of the coupling `J ∘ Sym2.map e` (`gibbsMeasure_map_comp_equiv`), with the
  same partition function (`partitionFunction_comp_equiv`).
* Spin flip: for an even `ρ`, the Gibbs measure is invariant under `φ ↦ -φ`
  (`isNegInvariant_gibbsMeasure`).
* Diagonal terms: for admissible `ρ`, tilting `ρ` by `φ ↦ a φ²` tilts the Gibbs measure by
  `φ ↦ a ∑_x φ_x²` (`IsAdmissible.gibbsMeasure_tilted_mul_sq`).
* Decoupling: if `J` vanishes between `V₁` and `V₂`, the Gibbs measure on `V₁ ⊕ V₂` is the product
  of the Gibbs measures on `V₁` and `V₂` (`gibbsMeasure_map_sumPiEquivProdPi`), and the partition
  function is the product of theirs (`partitionFunction_eq_mul_of_forall_inl_inr`). If `ρ` is
  nonzero and σ-finite, `J` vanishes between `Λ ⊆ V` and its complement, and the partition function
  on the complement is finite, the Gibbs measure on `V`, read on `Λ`, is the Gibbs measure on `Λ`
  (`gibbsMeasure_map_restrict`).

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.11)–(1.12) and (1.16)–(1.17).
* A. D. Sokal, *An alternate constructive approach to the φ⁴₃ quantum field theory, and a possible
  destructive approach to φ⁴₄*, Ann. Inst. H. Poincaré A 37 (1982), Section 2.2, (2.17).
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

/-- The edges of a set of sites: the unordered pairs of distinct sites, over which the Hamiltonian
sums. -/
abbrev Edge (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### The Hamiltonian -/

/-- The Hamiltonian of a pair coupling `J` on the unordered pairs of `V`:
`H(φ) = -∑_{{x,y}, x ≠ y} J_{xy} φ_x φ_y`, the sum over the unordered pairs of distinct sites. The
diagonal values `J s(x, x)` play no role. -/
def hamiltonian (J : Sym2 V → ℝ) (φ : V → ℝ) : ℝ :=
  -∑ e with ¬ e.IsDiag, J e * (e.map φ).mul

/-- The Hamiltonian as a sum over the non-diagonal unordered pairs. -/
theorem hamiltonian_def (J : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian J φ = -∑ e with ¬ e.IsDiag, J e * (e.map φ).mul := by
  rw [hamiltonian]

/-- The Hamiltonian is minus one half of the sum over ordered pairs of distinct sites,
`H(φ) = -½ ∑_{x ≠ y} J_{xy} φ_x φ_y`. -/
theorem hamiltonian_eq_sum_sum (J : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian J φ = -(∑ x, ∑ y, if x = y then 0 else J s(x, y) * (φ x * φ y)) / 2 := by
  have h := sum_sum_ite_eq_two_nsmul_sum_sym2 univ fun e : Sym2 V ↦ J e * (e.map φ).mul
  simp only [Sym2.map_mk, Sym2.mul_mk, sym2_univ, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [hamiltonian_def, h]
  ring

/-- The Hamiltonian depends only on the coupling between distinct sites. -/
theorem hamiltonian_congr {J J' : Sym2 V → ℝ} (h : ∀ x y, x ≠ y → J s(x, y) = J' s(x, y)) :
    hamiltonian J = hamiltonian J' := by
  ext φ
  simp_rw [hamiltonian_eq_sum_sum]
  congr 2
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  split_ifs with hxy
  · rfl
  · rw [h x y hxy]

/-- Without coupling, the Hamiltonian vanishes. -/
@[simp]
theorem hamiltonian_zero_left (φ : V → ℝ) : hamiltonian 0 φ = 0 := by
  simp [hamiltonian_def]

/-- On at most one site there are no pairs of distinct sites, and the Hamiltonian vanishes. -/
@[simp]
theorem hamiltonian_of_subsingleton [Subsingleton V] (J : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian J φ = 0 := by
  simp [hamiltonian_eq_sum_sum, eq_iff_true_of_subsingleton]

/-- The Hamiltonian is even. -/
@[simp]
theorem hamiltonian_neg (J : Sym2 V → ℝ) (φ : V → ℝ) : hamiltonian J (-φ) = hamiltonian J φ := by
  simp [hamiltonian_eq_sum_sum]

/-- Negating the coupling negates the Hamiltonian. -/
@[simp]
theorem hamiltonian_neg_left (J : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian (-J) φ = -hamiltonian J φ := by
  simp [hamiltonian_def]

/-- The Hamiltonian is additive in the coupling. -/
@[simp]
theorem hamiltonian_add_left (J K : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian (J + K) φ = hamiltonian J φ + hamiltonian K φ := by
  simp only [hamiltonian_def, Pi.add_apply, add_mul, sum_add_distrib, neg_add]

/-- The Hamiltonian is homogeneous in the coupling. -/
@[simp]
theorem hamiltonian_smul_left (a : ℝ) (J : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian (a • J) φ = a * hamiltonian J φ := by
  simp only [hamiltonian_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_neg]

/-- The Hamiltonian of the coupling supported on the pair `{x, y}` of distinct sites, where it is
`a`, is `-a φ_x φ_y`. -/
theorem hamiltonian_single_left {x y : V} (hxy : x ≠ y) (a : ℝ) (φ : V → ℝ) :
    hamiltonian (Pi.single s(x, y) a) φ = -(a * (φ x * φ y)) := by
  rw [hamiltonian_def, sum_eq_single_of_mem s(x, y) (by simpa using hxy)
    fun e _ he ↦ by rw [Pi.single_eq_of_ne he, zero_mul]]
  simp

/-- **Parallelogram law.** The Hamiltonian is a quadratic form in the field:
`H(φ + ψ) + H(φ - ψ) = 2 (H(φ) + H(ψ))`. -/
theorem hamiltonian_add_add_hamiltonian_sub (J : Sym2 V → ℝ) (φ ψ : V → ℝ) :
    hamiltonian J (φ + ψ) + hamiltonian J (φ - ψ) = 2 * (hamiltonian J φ + hamiltonian J ψ) := by
  have h := sum_congr rfl fun x (_ : x ∈ univ) ↦ sum_congr rfl fun y (_ : y ∈ univ) ↦
    show ((if x = y then 0 else J s(x, y) * ((φ x + ψ x) * (φ y + ψ y))) +
        if x = y then 0 else J s(x, y) * ((φ x - ψ x) * (φ y - ψ y))) =
      2 * ((if x = y then 0 else J s(x, y) * (φ x * φ y)) +
        if x = y then 0 else J s(x, y) * (ψ x * ψ y)) by split_ifs <;> ring
  simp only [sum_add_distrib, ← mul_sum] at h
  simp only [hamiltonian_eq_sum_sum, Pi.add_apply, Pi.sub_apply]
  linarith

/-- The Hamiltonian is a quadratic polynomial in the field, hence continuous. -/
@[fun_prop]
theorem continuous_hamiltonian (J : Sym2 V → ℝ) : Continuous (hamiltonian J) := by
  simp_rw [funext (hamiltonian_def J)]
  refine (continuous_finsetSum _ fun e _ ↦ continuous_const.mul ?_).neg
  induction e using Sym2.ind with
  | _ x y => simpa using (by fun_prop : Continuous fun φ : V → ℝ ↦ φ x * φ y)

/-- The Hamiltonian is measurable. -/
@[fun_prop]
theorem measurable_hamiltonian (J : Sym2 V → ℝ) : Measurable (hamiltonian J) :=
  (continuous_hamiltonian J).measurable

/-- Relabelling the sites along a bijection `e : W ≃ V` does not change the Hamiltonian. -/
theorem hamiltonian_comp_equiv (e : W ≃ V) (J : Sym2 V → ℝ) (φ : V → ℝ) :
    hamiltonian (J ∘ Sym2.map e) (φ ∘ e) = hamiltonian J φ := by
  simp only [hamiltonian_eq_sum_sum, Function.comp_apply, Sym2.map_mk]
  congr 2
  refine Fintype.sum_equiv e _ _ fun x ↦ Fintype.sum_equiv e _ _ fun y ↦ ?_
  simp [e.injective.eq_iff]

/-- If the coupling vanishes between `V₁` and `V₂`, the Hamiltonian on `V₁ ⊕ V₂` is the sum of the
Hamiltonians on `V₁` and on `V₂`. -/
theorem hamiltonian_eq_add_of_forall_inl_inr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {J : Sym2 (V₁ ⊕ V₂) → ℝ} (hJ : ∀ x y, J s(.inl x, .inr y) = 0)
    (φ : V₁ ⊕ V₂ → ℝ) :
    hamiltonian J φ =
      hamiltonian (J ∘ Sym2.map .inl) (φ ∘ .inl) + hamiltonian (J ∘ Sym2.map .inr) (φ ∘ .inr) := by
  have hJ' (x y) : J s(.inr y, .inl x) = 0 := by rw [Sym2.eq_swap, hJ]
  simp only [hamiltonian_eq_sum_sum, Fintype.sum_sum_type, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, ↓reduceIte, hJ, hJ', zero_mul, sum_const_zero, add_zero, zero_add,
    Function.comp_apply, Sym2.map_mk]
  ring

/-- The bound on the Hamiltonian behind stability: if every row sum `∑_{y ≠ x} |J_{xy}|` is at
most `K`, then `-H(φ) ≤ (K / 2) ∑_x φ_x²`, from `2 |φ_x φ_y| ≤ φ_x² + φ_y²`. -/
theorem neg_hamiltonian_le {J : Sym2 V → ℝ} {K : ℝ}
    (hK : ∀ x, ∑ y ∈ univ.erase x, |J s(x, y)| ≤ K) (φ : V → ℝ) :
    -hamiltonian J φ ≤ K / 2 * ∑ x, φ x ^ 2 := by
  -- Each ordered pair contributes at most `|J_{xy}| (φ_x² + φ_y²) / 2`; the two halves are
  -- exchanged by swapping `x` and `y`, so the double sum is at most `∑_x φ_x² ∑_{y ≠ x} |J_{xy}|`.
  have hterm (x y : V) : J s(x, y) * (φ x * φ y) ≤ |J s(x, y)| * ((φ x ^ 2 + φ y ^ 2) / 2) := by
    have h1 : J s(x, y) * (φ x * φ y) ≤ |J s(x, y)| * |φ x * φ y| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : |φ x * φ y| ≤ (φ x ^ 2 + φ y ^ 2) / 2 := by
      rw [abs_mul, ← sq_abs (φ x), ← sq_abs (φ y)]
      nlinarith [sq_nonneg (|φ x| - |φ y|)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hswap : (∑ x, ∑ y, if x = y then 0 else |J s(x, y)| * φ y ^ 2) =
      ∑ x, ∑ y, if x = y then 0 else |J s(x, y)| * φ x ^ 2 := by
    rw [sum_comm]
    simp_rw [eq_comm (a := (_ : V)), Sym2.eq_swap (a := (_ : V))]
  have hrow : (∑ x, ∑ y, if x = y then 0 else |J s(x, y)| * φ x ^ 2) ≤ K * ∑ x, φ x ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    have : (∑ y, if x = y then 0 else |J s(x, y)| * φ x ^ 2) =
        (∑ y ∈ univ.erase x, |J s(x, y)|) * φ x ^ 2 := by
      rw [sum_mul, ← filter_ne' univ x, sum_filter]
      exact sum_congr rfl fun y _ ↦ by split_ifs <;> grind
    rw [this]
    exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)
  have hsum : (∑ x, ∑ y, if x = y then 0 else J s(x, y) * (φ x * φ y)) ≤
      ((∑ x, ∑ y, if x = y then 0 else |J s(x, y)| * φ x ^ 2) +
        ∑ x, ∑ y, if x = y then 0 else |J s(x, y)| * φ y ^ 2) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun y _ ↦ ?_
    split_ifs
    · simp
    · linarith [hterm x y]
  rw [hswap] at hsum
  rw [hamiltonian_eq_sum_sum]
  linarith

/-- The two-sided form of `neg_hamiltonian_le`: if every row sum `∑_{y ≠ x} |J_{xy}|` is at most
`K`, then `|H(φ)| ≤ (K / 2) ∑_x φ_x²`. -/
theorem abs_hamiltonian_le {J : Sym2 V → ℝ} {K : ℝ}
    (hK : ∀ x, ∑ y ∈ univ.erase x, |J s(x, y)| ≤ K) (φ : V → ℝ) :
    |hamiltonian J φ| ≤ K / 2 * ∑ x, φ x ^ 2 := by
  have hK' (x : V) : ∑ y ∈ univ.erase x, |(-J) s(x, y)| ≤ K := by simpa using hK x
  have h := neg_hamiltonian_le hK' φ
  rw [hamiltonian_neg_left, neg_neg] at h
  exact abs_le.mpr ⟨by linarith [neg_hamiltonian_le hK φ], h⟩

/-- Every row sum of a coupling is at most `|V|` times its supremum norm. -/
private theorem sum_erase_abs_le (J : Sym2 V → ℝ) (x : V) :
    ∑ y ∈ univ.erase x, |J s(x, y)| ≤ Fintype.card V * ‖J‖ :=
  calc ∑ y ∈ univ.erase x, |J s(x, y)|
      ≤ ∑ y, |J s(x, y)| := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ _y : V, ‖J‖ := sum_le_sum fun y _ ↦ norm_le_pi_norm J s(x, y)
    _ = Fintype.card V * ‖J‖ := by simp

/-- The Hamiltonian is bounded by the supremum norm of the coupling:
`|H_J(φ)| ≤ (|V| ‖J‖ / 2) ∑_x φ_x²`. -/
theorem abs_hamiltonian_le_card_mul_norm (J : Sym2 V → ℝ) (φ : V → ℝ) :
    |hamiltonian J φ| ≤ Fintype.card V * ‖J‖ / 2 * ∑ x, φ x ^ 2 :=
  abs_hamiltonian_le (sum_erase_abs_le J) φ

/-! ### The partition function -/

/-- The partition function `Z_{V,J}(ρ) = ∫ exp (-H_{V,J}) dρ^{⊗V}`, with values in `[0, ∞]`. The
triple `(V, J, ρ)` is stable when it is finite. -/
def partitionFunction (J : Sym2 V → ℝ) (ρ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ φ, ENNReal.ofReal (Real.exp (-hamiltonian J φ)) ∂Measure.pi fun _ : V ↦ ρ

/-- The partition function as a lower Lebesgue integral of the Boltzmann weight. -/
theorem partitionFunction_def (J : Sym2 V → ℝ) (ρ : Measure ℝ) :
    partitionFunction J ρ =
      ∫⁻ φ, ENNReal.ofReal (Real.exp (-hamiltonian J φ)) ∂Measure.pi fun _ : V ↦ ρ := by
  rw [partitionFunction]

variable {J : Sym2 V → ℝ} {ρ : Measure ℝ}

/-- The partition function vanishes exactly when the product measure does, since the Boltzmann
weight `exp (-H)` is positive. -/
theorem partitionFunction_eq_zero_iff :
    partitionFunction J ρ = 0 ↔ Measure.pi (fun _ : V ↦ ρ) = 0 := by
  rw [partitionFunction_def, lintegral_eq_zero_iff (by fun_prop), ← Measure.measure_univ_eq_zero,
    Filter.EventuallyEq, ae_iff]
  simp [(Real.exp_pos _)]

/-- The partition function of a nonzero σ-finite single-site measure is positive. -/
theorem partitionFunction_pos [SigmaFinite ρ] [NeZero ρ] : 0 < partitionFunction J ρ := by
  refine pos_iff_ne_zero.mpr fun h ↦ NeZero.ne ρ ?_
  have h' : Measure.pi (fun _ : V ↦ ρ) Set.univ = 0 := by
    simp [partitionFunction_eq_zero_iff.mp h]
  obtain ⟨x, -, hx⟩ := prod_eq_zero_iff.mp (Measure.pi_univ (fun _ : V ↦ ρ) ▸ h')
  exact Measure.measure_univ_eq_zero.mp hx

/-- The triple `(V, J, ρ)` is stable exactly when the Boltzmann weight `exp (-H)` is integrable
for the product measure. -/
theorem partitionFunction_ne_top_iff : partitionFunction J ρ ≠ ∞ ↔
    Integrable (fun φ ↦ Real.exp (-hamiltonian J φ)) (Measure.pi fun _ : V ↦ ρ) := by
  rw [← lt_top_iff_ne_top, partitionFunction_def, Integrable,
    hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact (and_iff_right (by fun_prop)).symm

/-- As a real number, the partition function is the Bochner integral of the Boltzmann weight;
both vanish for an unstable triple. -/
theorem toReal_partitionFunction :
    (partitionFunction J ρ).toReal =
      ∫ φ, Real.exp (-hamiltonian J φ) ∂Measure.pi fun _ : V ↦ ρ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (by fun_prop),
    partitionFunction_def]

/-- **Stability bound.** If every row sum `∑_{y ≠ x} |J_{xy}|` is at most `K` and `exp (K φ² / 2)`
is `ρ`-integrable, then `Z_{V,J}(ρ) ≤ (∫ exp (K φ² / 2) dρ)^{|V|}`. -/
theorem partitionFunction_le_ofReal [SigmaFinite ρ] {K : ℝ}
    (hK : ∀ x, ∑ y ∈ univ.erase x, |J s(x, y)| ≤ K)
    (hρ : Integrable (fun φ : ℝ ↦ Real.exp (K / 2 * φ ^ 2)) ρ) :
    partitionFunction J ρ ≤
      ENNReal.ofReal ((∫ φ, Real.exp (K / 2 * φ ^ 2) ∂ρ) ^ Fintype.card V) := by
  have hint : Integrable (fun φ : V → ℝ ↦ Real.exp (K / 2 * ∑ x, φ x ^ 2))
      (Measure.pi fun _ : V ↦ ρ) := by
    simp_rw [mul_sum, Real.exp_sum]
    exact Integrable.fintype_prod fun _ ↦ hρ
  rw [← integral_exp_mul_sum_sq, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), partitionFunction_def]
  exact lintegral_mono fun φ ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (neg_hamiltonian_le hK φ))

/-- **Stability.** For an admissible single-site measure every coupling has a finite partition
function. -/
theorem IsAdmissible.partitionFunction_ne_top (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ) :
    partitionFunction J ρ ≠ ∞ := by
  have := hρ.isFiniteMeasure
  obtain ⟨K, hK⟩ := Finite.exists_le fun x ↦ ∑ y ∈ univ.erase x, |J s(x, y)|
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (partitionFunction_le_ofReal hK (hρ.integrable_exp_mul_sq _))

/-- For a stable triple, the partition function is positive as a real number exactly when the
product measure is nonzero. -/
theorem toReal_partitionFunction_pos_iff (hZ : partitionFunction J ρ ≠ ∞) :
    0 < (partitionFunction J ρ).toReal ↔ Measure.pi (fun _ : V ↦ ρ) ≠ 0 := by
  rw [ENNReal.toReal_pos_iff, and_iff_left hZ.lt_top, pos_iff_ne_zero, ne_eq,
    partitionFunction_eq_zero_iff]

/-- Without coupling, the partition function is the total mass of the product measure. -/
@[simp]
theorem partitionFunction_zero_left [SigmaFinite ρ] :
    partitionFunction (0 : Sym2 V → ℝ) ρ = ρ Set.univ ^ Fintype.card V := by
  simp [partitionFunction_def, Measure.pi_univ]

/-- On at most one site, the partition function is the total mass of the product measure. -/
theorem partitionFunction_of_subsingleton [Subsingleton V] [SigmaFinite ρ] (J : Sym2 V → ℝ) :
    partitionFunction J ρ = ρ Set.univ ^ Fintype.card V := by
  simp [partitionFunction_def, Measure.pi_univ]

/-- On no site, the partition function is `1`. -/
@[simp]
theorem partitionFunction_of_isEmpty [IsEmpty V] (J : Sym2 V → ℝ) (ρ : Measure ℝ) :
    partitionFunction J ρ = 1 := by
  simp [partitionFunction_def]

/-- The partition function depends only on the coupling between distinct sites. -/
theorem partitionFunction_congr {J J' : Sym2 V → ℝ} (h : ∀ x y, x ≠ y → J s(x, y) = J' s(x, y)) :
    partitionFunction J ρ = partitionFunction J' ρ := by
  rw [partitionFunction_def, partitionFunction_def, hamiltonian_congr h]

/-- Relabelling the sites along a bijection `e : W ≃ V` does not change the partition function. -/
theorem partitionFunction_comp_equiv (e : W ≃ V) (J : Sym2 V → ℝ) :
    partitionFunction (J ∘ Sym2.map e) ρ = partitionFunction J ρ := by
  have hmp : MeasurePreserving (· ∘ e) (Measure.pi fun _ : V ↦ ρ) (Measure.pi fun _ : W ↦ ρ) :=
    measurePreserving_pi_comp_equiv _ e
  rw [partitionFunction_def, partitionFunction_def, ← hmp.lintegral_comp (by fun_prop)]
  simp_rw [hamiltonian_comp_equiv]

/-! ### The Gibbs measure -/

/-- The finite-volume Gibbs measure `μ_{V,J,ρ} = Z⁻¹ exp (-H_{V,J}) · ρ^{⊗V}` on `V → ℝ`: the
exponential tilt of the product measure `ρ^{⊗V}` by `-H_{V,J}`. It is a probability measure for a
stable triple and a nonzero σ-finite `ρ`, and the zero measure when `Z = ∞`. -/
def gibbsMeasure (J : Sym2 V → ℝ) (ρ : Measure ℝ) : Measure (V → ℝ) :=
  (Measure.pi fun _ : V ↦ ρ).tilted fun φ ↦ -hamiltonian J φ

/-- The Gibbs measure as the tilt of the product measure by minus the Hamiltonian. -/
theorem gibbsMeasure_def (J : Sym2 V → ℝ) (ρ : Measure ℝ) :
    gibbsMeasure J ρ = (Measure.pi fun _ : V ↦ ρ).tilted fun φ ↦ -hamiltonian J φ := by
  rw [gibbsMeasure]

/-- Every Gibbs measure is a probability measure or the zero measure, with no hypothesis on the
single-site measure. -/
instance isZeroOrProbabilityMeasure_gibbsMeasure (J : Sym2 V → ℝ) (ρ : Measure ℝ) :
    IsZeroOrProbabilityMeasure (gibbsMeasure J ρ) := by
  rw [gibbsMeasure_def]
  infer_instance

/-- The Gibbs measure has density `exp (-H) / Z` with respect to the product measure. This holds
for every triple: for `Z = ∞` both sides are the zero measure. -/
theorem gibbsMeasure_eq_withDensity (J : Sym2 V → ℝ) (ρ : Measure ℝ) :
    gibbsMeasure J ρ = (Measure.pi fun _ : V ↦ ρ).withDensity
      fun φ ↦ ENNReal.ofReal (Real.exp (-hamiltonian J φ)) / partitionFunction J ρ := by
  rcases eq_or_ne (partitionFunction J ρ) ∞ with hZ | hZ
  · rw [gibbsMeasure_def, tilted_of_not_integrable fun h ↦ partitionFunction_ne_top_iff.mpr h hZ,
      hZ]
    simp
  rcases eq_or_ne (partitionFunction J ρ) 0 with hZ0 | hZ0
  · rw [gibbsMeasure_def, partitionFunction_eq_zero_iff.mp hZ0]
    simp
  rw [gibbsMeasure_def, Measure.tilted, ← toReal_partitionFunction]
  congr with φ
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ0 hZ), ENNReal.ofReal_toReal hZ]

/-- The Gibbs measure depends only on the coupling between distinct sites. -/
theorem gibbsMeasure_congr {J J' : Sym2 V → ℝ} (h : ∀ x y, x ≠ y → J s(x, y) = J' s(x, y)) :
    gibbsMeasure J ρ = gibbsMeasure J' ρ := by
  rw [gibbsMeasure_def, gibbsMeasure_def, hamiltonian_congr h]

/-- The mass of a measurable set under the Gibbs measure. -/
theorem gibbsMeasure_apply (J : Sym2 V → ℝ) (ρ : Measure ℝ) {s : Set (V → ℝ)}
    (hs : MeasurableSet s) :
    gibbsMeasure J ρ s =
      (∫⁻ φ in s, ENNReal.ofReal (Real.exp (-hamiltonian J φ)) ∂Measure.pi fun _ : V ↦ ρ) /
        partitionFunction J ρ := by
  rw [gibbsMeasure_eq_withDensity, withDensity_apply _ hs]
  simp_rw [div_eq_mul_inv]
  exact lintegral_mul_const _ (by fun_prop)

/-- Expectations under the Gibbs measure: `⟨g⟩ = Z⁻¹ ∫ exp (-H) g dρ^{⊗V}`. -/
theorem integral_gibbsMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Sym2 V → ℝ) (ρ : Measure ℝ) (g : (V → ℝ) → E) :
    ∫ φ, g φ ∂gibbsMeasure J ρ =
      ∫ φ, (Real.exp (-hamiltonian J φ) / (partitionFunction J ρ).toReal) • g φ
        ∂Measure.pi fun _ : V ↦ ρ := by
  rw [gibbsMeasure_def, integral_tilted, toReal_partitionFunction]

/-- Expectations under the Gibbs measure as quotients of unnormalized expectations by the partition
function: `⟨F⟩ = Z⁻¹ ∫ exp (-H) F dρ^{⊗V}`, with the scalar `Z⁻¹` outside the integral. -/
theorem integral_gibbsMeasure_eq_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Sym2 V → ℝ) (ρ : Measure ℝ) (F : (V → ℝ) → E) :
    ∫ φ, F φ ∂gibbsMeasure J ρ = (partitionFunction J ρ).toReal⁻¹ •
      ∫ φ, Real.exp (-hamiltonian J φ) • F φ ∂Measure.pi fun _ ↦ ρ := by
  rw [integral_gibbsMeasure, ← integral_smul]
  simp_rw [smul_smul, inv_mul_eq_div]

/-- Real expectations under the Gibbs measure as ratios of integrals against `ρ^{⊗V}`:
`⟨F⟩ = (∫ F exp (-H) dρ^{⊗V}) / Z`. -/
theorem integral_gibbsMeasure_eq_div (J : Sym2 V → ℝ) (ρ : Measure ℝ) (F : (V → ℝ) → ℝ) :
    ∫ φ, F φ ∂gibbsMeasure J ρ =
      (∫ φ, F φ * Real.exp (-hamiltonian J φ) ∂Measure.pi fun _ ↦ ρ) /
        (partitionFunction J ρ).toReal := by
  rw [integral_gibbsMeasure, ← integral_div]
  congr 1 with φ
  rw [smul_eq_mul]
  ring

/-- The Gibbs measure of an unstable triple is the zero measure. -/
theorem gibbsMeasure_of_partitionFunction_eq_top (hZ : partitionFunction J ρ = ∞) :
    gibbsMeasure J ρ = 0 :=
  tilted_of_not_integrable fun h ↦ partitionFunction_ne_top_iff.mpr h hZ

/-- If the product measure is zero, so is every Gibbs measure. -/
theorem gibbsMeasure_of_pi_eq_zero (h : Measure.pi (fun _ : V ↦ ρ) = 0) (J : Sym2 V → ℝ) :
    gibbsMeasure J ρ = 0 := by
  rw [gibbsMeasure_def, h, tilted_zero_measure]

/-- For a stable triple and a nonzero σ-finite single-site measure, the Gibbs measure is a
probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure [SigmaFinite ρ] [NeZero ρ]
    (hZ : partitionFunction J ρ ≠ ∞) : IsProbabilityMeasure (gibbsMeasure J ρ) := by
  have : NeZero (Measure.pi fun _ : V ↦ ρ) :=
    ⟨fun h ↦ (partitionFunction_pos (J := J)).ne' (partitionFunction_eq_zero_iff.mpr h)⟩
  exact isProbabilityMeasure_tilted (partitionFunction_ne_top_iff.mp hZ)

/-- For an admissible nonzero single-site measure, every Gibbs measure is a probability
measure. -/
theorem IsAdmissible.isProbabilityMeasure_gibbsMeasure (hρ : IsAdmissible ρ) [NeZero ρ]
    (J : Sym2 V → ℝ) : IsProbabilityMeasure (gibbsMeasure J ρ) := by
  have := hρ.isFiniteMeasure
  exact LatticeFieldTheory.isProbabilityMeasure_gibbsMeasure (hρ.partitionFunction_ne_top J)

/-- **A diagonal term is a tilt of the single-site measure.** For an admissible `ρ` and real `a`,
the Gibbs measure with single-site measure `ρ.tilted (φ ↦ a φ²)` is the tilt of `μ_{V,J,ρ}` by
`φ ↦ a ∑_x φ_x²`; both are the tilt of `ρ^{⊗V}` by `-H_{V,J} + a ∑_x φ_x²`. -/
theorem IsAdmissible.gibbsMeasure_tilted_mul_sq (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ) (a : ℝ) :
    gibbsMeasure J (ρ.tilted fun φ ↦ a * φ ^ 2) =
      (gibbsMeasure J ρ).tilted fun φ ↦ a * ∑ x, φ x ^ 2 := by
  have := hρ.isFiniteMeasure
  rw [gibbsMeasure_def, gibbsMeasure_def, Measure.pi_tilted,
    tilted_tilted (by simpa [mul_sum] using hρ.integrable_exp_mul_sum_sq a),
    tilted_tilted (partitionFunction_ne_top_iff.mp (hρ.partitionFunction_ne_top J))]
  congr 1
  ext φ
  simp only [Pi.add_apply, mul_sum, add_comm]

/-- Without coupling, the Gibbs measure of a probability measure is the product measure. -/
@[simp]
theorem gibbsMeasure_zero_left [IsProbabilityMeasure ρ] :
    gibbsMeasure (0 : Sym2 V → ℝ) ρ = Measure.pi fun _ : V ↦ ρ := by
  simp [gibbsMeasure_def]

/-- On at most one site, the Gibbs measure of a probability measure is the product measure. -/
theorem gibbsMeasure_of_subsingleton [Subsingleton V] [IsProbabilityMeasure ρ] (J : Sym2 V → ℝ) :
    gibbsMeasure J ρ = Measure.pi fun _ : V ↦ ρ := by
  simp [gibbsMeasure_def]

/-- On a single site, the Gibbs measure of a probability measure is the single-site measure. -/
theorem gibbsMeasure_map_eval_of_unique [Unique V] [IsProbabilityMeasure ρ] (J : Sym2 V → ℝ) :
    (gibbsMeasure J ρ).map (fun φ ↦ φ default) = ρ := by
  rw [gibbsMeasure_of_subsingleton]
  exact (measurePreserving_eval (fun _ : V ↦ ρ) default).map_eq

/-- On no site, the Gibbs measure is the Dirac measure at the empty configuration. -/
@[simp]
theorem gibbsMeasure_of_isEmpty [IsEmpty V] (J : Sym2 V → ℝ) (ρ : Measure ℝ) :
    gibbsMeasure J ρ = Measure.dirac isEmptyElim := by
  rw [gibbsMeasure_def, Measure.pi_of_empty, TauCeti.tilted_dirac]

/-- **Relabelling.** For a bijection `e : W ≃ V`, the image of the Gibbs measure on `V` under
`φ ↦ φ ∘ e` is the Gibbs measure on `W` of the coupling `J ∘ Sym2.map e`. -/
theorem gibbsMeasure_map_comp_equiv (e : W ≃ V) (J : Sym2 V → ℝ) :
    (gibbsMeasure J ρ).map (fun φ ↦ φ ∘ e) = gibbsMeasure (J ∘ Sym2.map e) ρ := by
  have hmp : MeasurePreserving (· ∘ e) (Measure.pi fun _ : V ↦ ρ) (Measure.pi fun _ : W ↦ ρ) :=
    measurePreserving_pi_comp_equiv _ e
  rw [gibbsMeasure_def, gibbsMeasure_def, ← hmp.map_eq,
    ← Measure.map_tilted _ (by fun_prop) (by fun_prop)]
  congr 2
  funext φ
  simp [hamiltonian_comp_equiv]

/-- **Spin flip.** For an even single-site measure, every Gibbs measure is invariant under
`φ ↦ -φ`. -/
instance isNegInvariant_gibbsMeasure [SigmaFinite ρ] [ρ.IsNegInvariant] (J : Sym2 V → ℝ) :
    (gibbsMeasure J ρ).IsNegInvariant := by
  rw [gibbsMeasure_eq_withDensity]
  exact Measure.isNegInvariant_withDensity fun φ ↦ by rw [hamiltonian_neg]

/-! ### Decoupling -/

section Decoupling

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {J : Sym2 (V₁ ⊕ V₂) → ℝ}

/-- The Hamiltonian of a coupling that vanishes between `V₁` and `V₂`, read on a pair of
configurations on `V₁` and on `V₂`. -/
private theorem hamiltonian_sumPiEquivProdPi_symm (hJ : ∀ x y, J s(.inl x, .inr y) = 0)
    (p : (V₁ → ℝ) × (V₂ → ℝ)) :
    hamiltonian J ((MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ ℝ).symm p) =
      hamiltonian (J ∘ Sym2.map .inl) p.1 + hamiltonian (J ∘ Sym2.map .inr) p.2 := by
  rw [hamiltonian_eq_add_of_forall_inl_inr hJ, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  simp [Function.comp_def]

/-- **Decoupling of the partition function.** If the coupling vanishes between `V₁` and `V₂`, the
partition function on `V₁ ⊕ V₂` is the product of the partition functions on `V₁` and on `V₂`. -/
theorem partitionFunction_eq_mul_of_forall_inl_inr [SigmaFinite ρ]
    (hJ : ∀ x y, J s(.inl x, .inr y) = 0) :
    partitionFunction J ρ =
      partitionFunction (J ∘ Sym2.map .inl) ρ * partitionFunction (J ∘ Sym2.map .inr) ρ := by
  have hmp := measurePreserving_sumPiEquivProdPi_symm (fun _ : V₁ ⊕ V₂ ↦ ρ)
  rw [partitionFunction_def, ← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    partitionFunction_def, partitionFunction_def, ← lintegral_prod_mul (by fun_prop)
      (by fun_prop)]
  refine lintegral_congr fun p ↦ ?_
  rw [hamiltonian_sumPiEquivProdPi_symm hJ, neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Decoupling of the Gibbs measure.** If the coupling vanishes between `V₁` and `V₂`, the
Gibbs measure on `V₁ ⊕ V₂`, read on `(V₁ → ℝ) × (V₂ → ℝ)`, is the product of the Gibbs measures on
`V₁` and on `V₂`. -/
theorem gibbsMeasure_map_sumPiEquivProdPi [SigmaFinite ρ] [NeZero ρ]
    (hJ : ∀ x y, J s(.inl x, .inr y) = 0) :
    (gibbsMeasure J ρ).map (MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ ℝ) =
      (gibbsMeasure (J ∘ Sym2.map .inl) ρ).prod (gibbsMeasure (J ∘ Sym2.map .inr) ρ) := by
  rw [gibbsMeasure_eq_withDensity, MeasurableEquiv.map_withDensity,
    (measurePreserving_sumPiEquivProdPi (fun _ : V₁ ⊕ V₂ ↦ ρ)).map_eq, gibbsMeasure_eq_withDensity,
    gibbsMeasure_eq_withDensity, prod_withDensity (by fun_prop) (by fun_prop),
    partitionFunction_eq_mul_of_forall_inl_inr hJ]
  congr with p
  rw [hamiltonian_sumPiEquivProdPi_symm hJ, neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.mul_div_mul_comm
      (.inl partitionFunction_pos.ne') (.inr partitionFunction_pos.ne')]

/-- **Restriction to a decoupled set of sites.** Let the single-site measure be nonzero and
σ-finite. If the coupling vanishes between `Λ` and its complement, and the partition function on the
complement is finite, then the Gibbs measure on `V`, read on `Λ`, is the Gibbs measure on `Λ` of the
restricted coupling. -/
theorem gibbsMeasure_map_restrict [SigmaFinite ρ] [NeZero ρ] {J : Sym2 V → ℝ} {Λ : Finset V}
    (hJ : ∀ x ∈ Λ, ∀ y ∉ Λ, J s(x, y) = 0)
    (hZ : partitionFunction (J ∘ Sym2.map ((↑) : {x // x ∉ Λ} → V)) ρ ≠ ∞) :
    (gibbsMeasure J ρ).map Λ.restrict = gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) ρ := by
  set e : Λ ⊕ {x // x ∉ Λ} ≃ V := Equiv.sumCompl (· ∈ Λ) with he
  have hinter (x : Λ) (y : {x // x ∉ Λ}) : (J ∘ Sym2.map e) s(.inl x, .inr y) = 0 := by
    simpa only [Function.comp_apply, Sym2.map_mk, he, Equiv.sumCompl_apply_inl,
      Equiv.sumCompl_apply_inr] using hJ x x.property y y.property
  have hinl : (J ∘ Sym2.map e) ∘ Sym2.map .inl = J ∘ Sym2.map ((↑) : Λ → V) := by
    ext p
    induction p with
    | _ x y => simp only [Function.comp_apply, Sym2.map_mk, he, Equiv.sumCompl_apply_inl]
  have hinr : (J ∘ Sym2.map e) ∘ Sym2.map .inr = J ∘ Sym2.map ((↑) : {x // x ∉ Λ} → V) := by
    ext p
    induction p with
    | _ x y => simp only [Function.comp_apply, Sym2.map_mk, he, Equiv.sumCompl_apply_inr]
  have hrestrict : (Λ.restrict : (V → ℝ) → Λ → ℝ) =
      (Prod.fst ∘ MeasurableEquiv.sumPiEquivProdPi fun _ : Λ ⊕ {x // x ∉ Λ} ↦ ℝ) ∘ (· ∘ e) := by
    ext φ x
    simp only [Finset.restrict_def, Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi_apply, he, Equiv.sumCompl_apply_inl]
  have := isProbabilityMeasure_gibbsMeasure hZ
  calc (gibbsMeasure J ρ).map Λ.restrict
      = (((gibbsMeasure J ρ).map (· ∘ e)).map
          (MeasurableEquiv.sumPiEquivProdPi fun _ : Λ ⊕ {x // x ∉ Λ} ↦ ℝ)).map Prod.fst := by
        rw [Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop), hrestrict]
    _ = ((gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) ρ).prod
          (gibbsMeasure (J ∘ Sym2.map ((↑) : {x // x ∉ Λ} → V)) ρ)).map Prod.fst := by
        rw [gibbsMeasure_map_comp_equiv, gibbsMeasure_map_sumPiEquivProdPi hinter, hinl, hinr]
    _ = gibbsMeasure (J ∘ Sym2.map ((↑) : Λ → V)) ρ := measurePreserving_fst.map_eq

end Decoupling

end TauCeti.LatticeFieldTheory
