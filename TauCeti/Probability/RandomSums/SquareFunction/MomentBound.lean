/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.SquareFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.RandomSums.Realization
import TauCeti.Probability.StrongLaw

/-!
# Square function estimates with scalar moment multipliers

Let `ν` be a centred probability law on `𝕜 = ℝ` or `ℂ` with second absolute moment one, for
instance independent real signs or Haar phases (unit laws) or standard real or circular complex
Gaussians. For `1 ≤ s < ∞`, finitely many `xᵢ` in the Bochner space `Lˢ(μ; H)` with values in an
inner product space `H` (for instance `H = 𝕜`) and an exponent `p`, put `u = min p s` and
`v = max p s`. The random sum `∑ᵢ zᵢ xᵢ` with independent coefficients of law `ν` is measured by
its random norm `ν.lawNorm p x` in `Lᵖ(Lˢ(μ; H))`, and the square function
`Q = ‖(∑ᵢ ‖xᵢ‖²)^{1/2}‖_{Lˢ(μ)}` by `TauCeti.squareFunctionNorm`.

For an admissible moment multiplier `a` from `u` to `2` and `b` from `2` to `v` on `H`, in the
sense of `TauCeti.MomentBound`,

`Q ≤ a ‖∑ᵢ zᵢ xᵢ‖_{Lᵖ(Lˢ(μ; H))}` and `‖∑ᵢ zᵢ xᵢ‖_{Lᵖ(Lˢ(μ; H))} ≤ b Q`

(`TauCeti.squareFunctionNorm_le_mul_lawNorm` and `TauCeti.lawNorm_le_mul_squareFunctionNorm`),
because the second moment of a random sum in `H` is the Euclidean norm of its coefficients.

Conversely, for scalar functions each scalar condition is necessary for the corresponding estimate
to hold uniformly over all measure spaces (`TauCeti.forall_squareFunctionNorm_le_mul_lawNorm_iff`
and `TauCeti.forall_lawNorm_le_mul_squareFunctionNorm_iff`), for finite `p`, provided `ν` has a
finite moment of order `p` for the lower estimate, and `p > 0` and `ν` has a finite moment of order
`s` for the upper one. One atom recovers the scalar comparison at exponent `p`. For the comparison
at exponent `s`, independent copies of a scalar random sum `∑ᵢ zᵢ cᵢ` on `m` atoms of mass `1/m`
leave the square function unchanged, while the random `Lˢ` norm becomes the `s`-th root of the
average of `m` independent copies of `|∑ᵢ zᵢ cᵢ|ˢ`; by the strong law of large numbers
(`TauCeti.tendsto_eLpNorm_inv_smul_sum_range`) its moments converge to the `Lˢ` norm of
`∑ᵢ zᵢ cᵢ` as `m → ∞`.

Unit laws have every moment, standard Gaussian laws every finite moment, and both are centred with
second absolute moment one (`MeasureTheory.Measure.IsUnitLaw.integral_id`,
`MeasureTheory.Measure.IsUnitLaw.integral_norm_sq`,
`MeasureTheory.Measure.IsStandardGaussianLaw.integral_id`,
`MeasureTheory.Measure.IsStandardGaussianLaw.integral_norm_sq`), so all results apply to them.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.3, pp. 28–29.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

universe u

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν] {p s : ℝ≥0∞}

/-- For a centred law with second absolute moment one, the random norm at moment two of a family
in an inner product space is its Euclidean norm. -/
private theorem lawNorm_two_eq_ofReal_sqrt (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {ι : Type*} [Fintype ι]
    (c : ι → H) :
    ν.lawNorm 2 c = ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) := by
  -- The orthogonality identity is stated for the Borel σ-algebra `RCLike.measurableSpace`.
  obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace :=
    BorelSpace.measurable_eq.trans (@BorelSpace.measurable_eq 𝕜 _ RCLike.measurableSpace _).symm
  have hmem : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (by simpa using Integrable.of_integral_ne_zero (h2 ▸ one_ne_zero))
  rw [Measure.lawNorm_two_eq hmem h0, hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [PiLp.norm_eq_of_L2, id_eq, h2, Real.sqrt_one, ENNReal.ofReal_one, one_mul]

section Bounds

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [Fact (1 ≤ s)] {ι : Type*} [Fintype ι]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Lower square function estimate.** Let `ν` be centred with second absolute moment one, and
let `a` be an admissible moment multiplier for `ν` on the inner product space `H` from `min p s`
to `2`. Then the square function of finitely many `xᵢ ∈ Lˢ(μ; H)`, `1 ≤ s < ∞`, is at most `a`
times the random norm of `∑ᵢ zᵢ xᵢ` in `Lᵖ(Lˢ(μ; H))`. -/
theorem squareFunctionNorm_le_mul_lawNorm (hs : s ≠ ∞) (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) {a : ℝ≥0} (ha : MomentBound ν H 2 (min p s) a)
    (x : ι → Lp H s μ) :
    squareFunctionNorm μ s (fun i ↦ x i) ≤ a * ν.lawNorm p x := by
  rw [Measure.lawNorm_def]
  refine squareFunctionNorm_le_mul_eLpNorm_sum_smul (ξ := fun i (z : ι → 𝕜) ↦ z i) (E := H) hs
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) (fun c ↦ ?_) x
  rw [← lawNorm_two_eq_ofReal_sqrt h0 h2, Measure.lawNorm_def]
  exact ha.eLpNorm_sum_smul_le c

/-- **Upper square function estimate.** Let `ν` be centred with second absolute moment one, and
let `b` be an admissible moment multiplier for `ν` on the inner product space `H` from `2` to
`max p s`. Then the random norm of `∑ᵢ zᵢ xᵢ` in `Lᵖ(Lˢ(μ; H))` is at most `b` times the square
function of the `xᵢ ∈ Lˢ(μ; H)`, `1 ≤ s < ∞`. -/
theorem lawNorm_le_mul_squareFunctionNorm (hs : s ≠ ∞) (h0 : ∫ z, z ∂ν = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) {b : ℝ≥0} (hb : MomentBound ν H (max p s) 2 b)
    (x : ι → Lp H s μ) :
    ν.lawNorm p x ≤ b * squareFunctionNorm μ s (fun i ↦ x i) := by
  rw [Measure.lawNorm_def]
  refine eLpNorm_sum_smul_le_mul_squareFunctionNorm (ξ := fun i (z : ι → 𝕜) ↦ z i) (E := H) hs
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) (fun c ↦ ?_) x
  rw [← lawNorm_two_eq_ofReal_sqrt h0 h2, Measure.lawNorm_def]
  exact hb.eLpNorm_sum_smul_le c

end Bounds

/-! ### Independent copies on finitely many atoms -/

section Atoms

variable {ι : Type*} [Fintype ι]

/-- The canonical model of an i.i.d. sequence of coefficient blocks `ω j : ι → 𝕜` with law
`Measure.pi (fun _ ↦ ν)`. -/
private noncomputable abbrev blockLaw (ν : Measure 𝕜) (ι : Type*) [Fintype ι] :
    Measure (ℕ → ι → 𝕜) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : ι ↦ ν

/-- The random `Lˢ` norm of `m` independent copies `∑ᵢ ω j i cᵢ`, `j < m`, of a scalar random sum,
each on an atom of mass `1/m`. -/
private noncomputable def atomNorm (c : ι → 𝕜) (s : ℝ≥0∞) (m : ℕ) (ω : ℕ → ι → 𝕜) : ℝ :=
  ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ‖∑ i, ω j i • c i‖ ^ s.toReal) ^ s.toReal⁻¹

omit [RCLike 𝕜] [BorelSpace 𝕜] in
private theorem iid_blockLaw :
    IsIndependentIdenticallyDistributed (blockLaw ν ι) (fun j ω ↦ ω j)
      (Measure.pi fun _ : ι ↦ ν) :=
  (Measure.pi fun _ : ι ↦ ν).isIndependentIdenticallyDistributed_eval_infinitePi

omit [RCLike 𝕜] [BorelSpace 𝕜] in
/-- All coordinates of the block model are independent. -/
private theorem iIndepFun_blockLaw :
    iIndepFun (fun (k : ℕ × ι) (ω : ℕ → ι → 𝕜) ↦ ω k.1 k.2) (blockLaw ν ι) := by
  have h := iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (_ : ι) ↦ ν)
    (X := fun _ _ ↦ id) fun _ _ ↦ measurable_id
  simpa only [blockLaw, Measure.infinitePi_eq_pi, id] using h

omit [RCLike 𝕜] [BorelSpace 𝕜] in
/-- The first block `ω 0` has law `Measure.pi (fun _ ↦ ν)`. -/
private theorem measurePreserving_blockLaw_eval_zero :
    MeasurePreserving (fun ω : ℕ → ι → 𝕜 ↦ ω 0) (blockLaw ν ι) (Measure.pi fun _ : ι ↦ ν) := by
  have h := iid_blockLaw (ν := ν) (ι := ι)
  exact (h.hasLaw 0).measurePreserving (h.measurable 0)

/-- With one atom, the random norm is the norm of one scalar random sum. -/
private theorem eLpNorm_atomNorm_one (hs0 : s ≠ 0) (hs : s ≠ ∞) (c : ι → 𝕜) :
    eLpNorm (atomNorm c s 1) p (blockLaw ν ι) = ν.lawNorm p c := by
  have hr : s.toReal ≠ 0 := (ENNReal.toReal_pos hs0 hs).ne'
  have h1 : atomNorm c s 1 = fun ω ↦ ‖∑ i, ω 0 i • c i‖ := by
    ext ω
    simp [atomNorm, Real.rpow_rpow_inv (norm_nonneg _) hr]
  rw [h1, eLpNorm_norm _ (by fun_prop : Measurable fun ω : ℕ → ι → 𝕜 ↦
    ∑ i, ω 0 i • c i).aestronglyMeasurable, Measure.lawNorm_def, ← eLpNorm_comp_measurePreserving
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • c i).aestronglyMeasurable
    (measurePreserving_blockLaw_eval_zero (ν := ν)), Function.comp_def]

/-- As the number of atoms grows, the moments of the random `Lˢ` norm of the independent copies
converge to the `Lˢ` norm of one scalar random sum, by the strong law of large numbers. -/
private theorem tendsto_eLpNorm_atomNorm (hs1 : 1 ≤ s) (hs : s ≠ ∞) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hν : MemLp id (max p s) ν) (c : ι → 𝕜) :
    Tendsto (fun m ↦ eLpNorm (atomNorm c s m) p (blockLaw ν ι)) atTop (𝓝 (ν.lawNorm s c)) := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
  set r := s.toReal with hr_def
  have hr : 0 < r := ENNReal.toReal_pos hs0 hs
  set g : (ι → 𝕜) → ℝ := fun z ↦ ‖∑ i, z i • c i‖ ^ r with hg_def
  have hg : Measurable g := by fun_prop
  -- The `r`-th powers of the block sums are i.i.d. with finite moment of order `max (p / s) 1`.
  have hiid := (iid_blockLaw (ν := ν) (ι := ι)).comp hg
  have hmem : MemLp (g ∘ fun ω : ℕ → ι → 𝕜 ↦ ω 0) (max (p / s) 1) (blockLaw ν ι) := by
    refine (((hν.sum_smul_pi c).comp_measurePreserving
      (measurePreserving_blockLaw_eval_zero (ν := ν))).norm_rpow_div (Or.inr hs0) hs).mono_exponent
      (max_le (ENNReal.div_le_div_right (le_max_left _ _) _) ?_)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hs), one_mul]
    exact le_max_right _ _
  have hlln := tendsto_eLpNorm_inv_smul_sum_range (fun j ↦ g ∘ fun ω : ℕ → ι → 𝕜 ↦ ω j)
    (ENNReal.div_pos_iff.2 ⟨hp0, hs⟩).ne' (ENNReal.div_ne_top hp hs0) hmem
    (fun _ _ hjk ↦ hiid.indepFun hjk) fun j ↦ hiid.identDistrib j 0
  -- The moment of order `p` of the random norm is the `r`-th root of the moment of order `p / s`
  -- of the average.
  have heq (m : ℕ) : eLpNorm (atomNorm c s m) p (blockLaw ν ι) =
      eLpNorm (fun ω ↦ (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, (g ∘ fun ω ↦ ω j) ω) (p / s)
        (blockLaw ν ι) ^ r⁻¹ := by
    have hmeas : Measurable (atomNorm c s m) := by
      unfold atomNorm
      fun_prop
    have h := eLpNorm_norm_rpow (p := p / s) (μ := blockLaw ν ι) (atomNorm c s m)
      hmeas.aestronglyMeasurable hr
    rw [hr_def, ENNReal.ofReal_toReal hs, ENNReal.div_mul_cancel hs0 hs] at h
    conv_lhs => rw [← ENNReal.rpow_rpow_inv hr.ne' (eLpNorm (atomNorm c s m) p _), ← h]
    refine congrArg (· ^ r⁻¹) (eLpNorm_congr_ae (ae_of_all _ fun ω ↦ ?_))
    simp only [atomNorm, Function.comp_apply, hg_def, smul_eq_mul, ← hr_def]
    have hnn : 0 ≤ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ‖∑ i, ω j i * c i‖ ^ r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.rpow_inv_rpow hnn hr.ne']
  -- The limit is the `r`-th root of `∫ g`, which is the `Lˢ` norm of the scalar random sum.
  have hlim : ‖(blockLaw ν ι)[g ∘ fun ω : ℕ → ι → 𝕜 ↦ ω 0]‖ₑ ^ r⁻¹ = ν.lawNorm s c := by
    have hint : 0 ≤ ∫ z, g z ∂(Measure.pi fun _ : ι ↦ ν) :=
      integral_nonneg fun _ ↦ by positivity
    rw [(iid_blockLaw.hasLaw 0).integral_comp hg.aestronglyMeasurable,
      Real.eNorm_of_nonneg hint, Measure.lawNorm_def,
      ((hν.mono_exponent (le_max_right _ _)).sum_smul_pi c).eLpNorm_eq_integral_rpow_norm hs0 hs,
      ENNReal.ofReal_rpow_of_nonneg hint (inv_nonneg.2 hr.le)]
  simp_rw [heq, ← hlim]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hlln

/-- The coordinates `ω j i`, `j < m`, of the block model realize the product law on
`ULift (Fin m) × ι`. -/
private theorem eLpNorm_sum_smul_blockLaw_eq_lawNorm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {m : ℕ} (x : ULift.{u} (Fin m) × ι → E) :
    eLpNorm (fun ω : ℕ → ι → 𝕜 ↦ ∑ k, ω (k.1.down : ℕ) k.2 • x k) p (blockLaw ν ι) =
      ν.lawNorm p x := by
  have hi : iIndepFun (fun (k : ULift.{u} (Fin m) × ι) (ω : ℕ → ι → 𝕜) ↦
      ω (k.1.down : ℕ) k.2) (blockLaw ν ι) :=
    iIndepFun_blockLaw.precomp (g := Prod.map (fun a : ULift.{u} (Fin m) ↦ (a.down : ℕ)) id)
      ((Fin.val_injective.comp ULift.down_injective).prodMap Function.injective_id)
  have hlaw (k : ULift.{u} (Fin m) × ι) :
      HasLaw (fun ω : ℕ → ι → 𝕜 ↦ ω (k.1.down : ℕ) k.2) ν (blockLaw ν ι) :=
    (measurePreserving_eval (fun _ : ι ↦ ν) k.2).comp_hasLaw (iid_blockLaw.hasLaw _)
  exact hi.eLpNorm_sum_smul_eq_lawNorm hlaw p x

/-- For every number `m ≥ 1` of atoms, there are a probability measure on `m` atoms and a finite
family in `Lˢ` whose square function is the Euclidean norm of `c` and whose random norm is the
moment of `TauCeti.atomNorm`. -/
private theorem exists_atoms [Fact (1 ≤ s)] (hs : s ≠ ∞) (c : ι → 𝕜) {m : ℕ} (hm : m ≠ 0) :
    ∃ (μ : Measure (ULift.{u} (Fin m))) (x : ULift.{u} (Fin m) × ι → Lp 𝕜 s μ),
      squareFunctionNorm μ s (fun k ↦ x k) = ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) ∧
        ν.lawNorm p x = eLpNorm (atomNorm c s m) p (blockLaw ν ι) := by
  classical
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  have : DiscreteMeasurableSpace (ULift.{u} (Fin m)) :=
    ⟨fun t ↦ measurableSet_preimage_up.1 .of_discrete⟩
  have : Nonempty (ULift.{u} (Fin m)) := ⟨⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩⟩
  let μ : Measure (ULift.{u} (Fin m)) := uniformOn Set.univ
  -- The `Lˢ(μ)` norm of a function on the atoms is the `s`-th root of the average of the `s`-th
  -- powers of its values.
  have hnorm (f : ULift.{u} (Fin m) → 𝕜) : eLpNorm f s μ = ENNReal.ofReal
      (((m : ℝ)⁻¹ * ∑ a, ‖f a‖ ^ s.toReal) ^ s.toReal⁻¹) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm hs0 hs MemLp.of_discrete,
      Probability.integral_uniformOn_univ, Fintype.card_ulift, Fintype.card_fin, smul_eq_mul]
  -- The family puts the coefficient `c i` on the atom `a`.
  let x : ULift.{u} (Fin m) × ι → Lp 𝕜 s μ := fun k ↦
    indicatorConstLp s (measurableSet_singleton k.1) (measure_ne_top μ _) (c k.2)
  have hx : ∀ᵐ t ∂μ, ∀ k, x k t = ({k.1} : Set _).indicator (fun _ ↦ c k.2) t :=
    ae_all_iff.2 fun _ ↦ indicatorConstLp_coeFn
  refine ⟨μ, x, ?_, ?_⟩
  · rw [squareFunctionNorm_def, eLpNorm_congr_ae (g := fun _ ↦ √(∑ i, ‖c i‖ ^ 2)) ?_,
      eLpNorm_const _ hs0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
    filter_upwards [hx] with t ht
    simp only [ht, Set.indicator_apply, Set.mem_singleton_iff, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
  · rw [← eLpNorm_sum_smul_blockLaw_eq_lawNorm]
    have hmeas : Measurable (atomNorm c s m) := by
      unfold atomNorm
      fun_prop
    refine eLpNorm_congr_eNorm_ae (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((measurable_pi_apply _).comp (measurable_pi_apply _)).aestronglyMeasurable.smul_const
        (x k)) hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ atomNorm c s m ω :=
      Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) _
    rw [Lp.eNorm_sum_smul_eq_eLpNorm,
      eLpNorm_congr_ae (g := fun t ↦ ∑ i, ω (t.down : ℕ) i • c i) ?_, hnorm,
      Real.eNorm_of_nonneg hnn, atomNorm, ← Fin.sum_univ_eq_sum_range
        (fun j ↦ ‖∑ i, ω j i • c i‖ ^ s.toReal)]
    · congr 3
      exact Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl
    filter_upwards [hx] with t ht
    simp [ht, Set.indicator_apply, Fintype.sum_prod_type]

/-- Each `m ≥ 1` atoms give an `Lˢ` family, indexed by `Fin n`, whose square function is the
Euclidean norm of `c` and whose random norm is the moment of `TauCeti.atomNorm`. -/
private theorem exists_fin_atoms [Fact (1 ≤ s)] (hs : s ≠ ∞) (c : ι → 𝕜) {m : ℕ} (hm : m ≠ 0) :
    ∃ (μ : Measure (ULift.{u} (Fin m))) (n : ℕ) (x : Fin n → Lp 𝕜 s μ),
      squareFunctionNorm μ s (fun k ↦ x k) = ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) ∧
        ν.lawNorm p x = eLpNorm (atomNorm c s m) p (blockLaw ν ι) := by
  obtain ⟨μ, x, hsq, hlaw⟩ := exists_atoms (ν := ν) (p := p) hs c hm
  let e := Fintype.equivFin (ULift.{u} (Fin m) × ι)
  refine ⟨μ, _, x ∘ e.symm, ?_, ?_⟩
  · rw [← hsq]
    exact squareFunctionNorm_comp_equiv (f := fun k ↦ (x k : ULift.{u} (Fin m) → 𝕜)) e.symm
  · rw [Measure.lawNorm_comp_equiv, hlaw]

end Atoms

/-! ### Necessity of the scalar conditions -/

section Necessity

/-- **The lower square function estimate characterizes the scalar multipliers.** Let `ν` be
centred with second absolute moment one and a finite moment of order `p < ∞`, and let
`1 ≤ s < ∞`. The square function of every finite family in every scalar `Lˢ(μ)` is at most `a`
times the random norm in `Lᵖ(Lˢ(μ))` exactly when `a` is an admissible scalar moment multiplier
for `ν` from `min p s` to `2`. -/
theorem forall_squareFunctionNorm_le_mul_lawNorm_iff [Fact (1 ≤ s)] (hpf : p ≠ ∞) (hs : s ≠ ∞)
    (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hν : MemLp id p ν) (a : ℝ≥0) :
    (∀ (A : Type u) [MeasurableSpace A] (μ : Measure A) (n : ℕ) (x : Fin n → Lp 𝕜 s μ),
        squareFunctionNorm μ s (fun i ↦ x i) ≤ a * ν.lawNorm p x) ↔
      MomentBound ν 𝕜 2 (min p s) a := by
  refine ⟨fun h ↦ momentBound_iff.2 fun n c ↦ ?_,
    fun ha _ _ _ _ x ↦ squareFunctionNorm_le_mul_lawNorm hs h0 h2 ha x⟩
  have hs1 : 1 ≤ s := Fact.out
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
  rw [← Measure.lawNorm_def, ← Measure.lawNorm_def, lawNorm_two_eq_ofReal_sqrt h0 h2]
  -- The estimate on `m` atoms bounds the Euclidean norm of `c` by the moment of `atomNorm`.
  have key (m : ℕ) (hm : m ≠ 0) : ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) ≤
      a * eLpNorm (atomNorm c s m) p (blockLaw ν (Fin n)) := by
    obtain ⟨μ, N, x, hsq, hlaw⟩ := exists_fin_atoms (ν := ν) (p := p) hs c hm
    simpa only [hsq, hlaw] using h (ULift.{u} (Fin m)) μ N x
  rcases le_or_gt p s with hps | hsp
  · -- One atom: the comparison at exponent `p`.
    rw [min_eq_left hps, ← eLpNorm_atomNorm_one hs0 hs c]
    exact key 1 one_ne_zero
  · -- Many atoms: the comparison at exponent `s`, by the law of large numbers.
    rw [min_eq_right hsp.le]
    refine ge_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_eLpNorm_atomNorm hs1 hs
      (zero_lt_one.trans_le hs1 |>.trans hsp).ne' hpf (by rwa [max_eq_left hsp.le]) c)
      (Or.inr ENNReal.coe_ne_top)) ?_
    filter_upwards [eventually_ne_atTop 0] with m hm using key m hm

/-- **The upper square function estimate characterizes the scalar multipliers.** Let `ν` be
centred with second absolute moment one and a finite moment of order `s`, let `0 < p < ∞` and
`1 ≤ s < ∞`. The random norm in `Lᵖ(Lˢ(μ))` of every finite family in every scalar `Lˢ(μ)` is at
most `b` times its square function exactly when `b` is an admissible scalar moment multiplier for
`ν` from `2` to `max p s`. -/
theorem forall_lawNorm_le_mul_squareFunctionNorm_iff [Fact (1 ≤ s)] (hp : p ≠ 0) (hpf : p ≠ ∞)
    (hs : s ≠ ∞) (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hν : MemLp id s ν)
    (b : ℝ≥0) :
    (∀ (A : Type u) [MeasurableSpace A] (μ : Measure A) (n : ℕ) (x : Fin n → Lp 𝕜 s μ),
        ν.lawNorm p x ≤ b * squareFunctionNorm μ s (fun i ↦ x i)) ↔
      MomentBound ν 𝕜 (max p s) 2 b := by
  refine ⟨fun h ↦ momentBound_iff.2 fun n c ↦ ?_,
    fun hb _ _ _ _ x ↦ lawNorm_le_mul_squareFunctionNorm hs h0 h2 hb x⟩
  have hs1 : 1 ≤ s := Fact.out
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs1).ne'
  rw [← Measure.lawNorm_def, ← Measure.lawNorm_def, lawNorm_two_eq_ofReal_sqrt h0 h2]
  -- The estimate on `m` atoms bounds the moment of `atomNorm` by the Euclidean norm of `c`.
  have key (m : ℕ) (hm : m ≠ 0) : eLpNorm (atomNorm c s m) p (blockLaw ν (Fin n)) ≤
      b * ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) := by
    obtain ⟨μ, N, x, hsq, hlaw⟩ := exists_fin_atoms (ν := ν) (p := p) hs c hm
    simpa only [hsq, hlaw] using h (ULift.{u} (Fin m)) μ N x
  rcases le_or_gt s p with hsp | hps
  · -- One atom: the comparison at exponent `p`.
    rw [max_eq_left hsp, ← eLpNorm_atomNorm_one hs0 hs c]
    exact key 1 one_ne_zero
  · -- Many atoms: the comparison at exponent `s`, by the law of large numbers.
    rw [max_eq_right hps.le]
    refine le_of_tendsto (tendsto_eLpNorm_atomNorm hs1 hs hp hpf
      (by rwa [max_eq_right hps.le]) c) ?_
    filter_upwards [eventually_ne_atTop 0] with m hm using key m hm

end Necessity

end TauCeti
