/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Quasilinear.GlobalHolder
import TauCeti.Analysis.Holder.LipschitzDomain
import TauCeti.Analysis.Holder.Superposition
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Quasilinear.Regularity
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LipschitzRepresentative
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Holder

/-!
# The global `C^{1,β}` estimate for quasilinear divergence-form equations

Let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{1,α}` boundary: near each of its frontier points, in
rigid coordinates, `Ω` is the region above the graph of a `C¹` function whose derivative is
`α`-Hölder. Consider the quasilinear Dirichlet problem with zero boundary values

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

for `u ∈ H¹₀(Ω)`, whose coefficient matrix depends on the solution. This file proves the
quantitative form of the global `C^{1,β}` regularity of its weak solutions
(`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_norm_le_quasilinear`). Fix a range
`[-M, M]`, ellipticity constants `λ, Λ`, constants `K_x` and `L`, and a bound `D` on the data. Let
`A(x, s)`, for `s ∈ [-M, M]` only, be uniformly elliptic with constants `λ, Λ` on `closure Ω`,
`α`-Hölder in `x` with constant `K_x` and Lipschitz in `s` with constant `L`. Let the Hölder
constant of `G` on `closure Ω`, the norm of `f` in `L^q(Ω)` and the norm of `u` in `H¹(Ω)` be at
most `D`. If `|u| ≤ M` almost everywhere, then `∇u` agrees almost everywhere on `Ω` with a function
that is `β`-Hölder on `closure Ω` with constant `C`, and bounded there by `C`, for every
`0 < β < 1` with `β ≤ α` and `β ≤ 1 - (n + 1) / q`. The constant `C` depends only on `Ω`, its
boundary charts, `n`, `α`, `β`, `q`, `λ`, `Λ`, `M`, `K_x`, `L` and `D`, and not on `A`, `G`, `f` or
`u` otherwise.

So only the constants of `A` on the range of the solution enter, as in the qualitative theorem
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_forall_energyFormH1_quasilinear_eq`, which
this makes quantitative for zero boundary values. No bound on `G` itself is needed, only on its
Hölder constant: adding a constant to `G` does not change the equation, since the gradient of an
`H¹₀(Ω)` function has integral zero (`TauCeti.W1p0.setIntegral_inner_gradient_eq_zero`). The
bound `M` on `u` is an input of the estimate, as in Gilbarg–Trudinger's Theorem 13.7, where it is
supplied separately by the maximum principle.

## The argument

Outside `[-M, M]` the coefficient is replaced by `A(x, max (-M) (min M s))`, which is uniformly
elliptic, `α`-Hölder in `x` and Lipschitz in `s` for every `s`, and gives the same equation since
`|u| ≤ M`. Every constant below is chosen before the coefficient, which is what makes the estimate
uniform.

* **De Giorgi up to the boundary.** The global Hölder estimate for quasilinear equations
  (`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`), whose exponent `γ₀` and
  constant depend only on `Ω`, `λ`, `Λ` and the exponents, makes `u` agree almost everywhere with
  a `γ₀`-Hölder function `v`, with constant bounded by the norms of `f` in `Lʳ(Ω)`, `n + 1 < r < q`,
  and of `G - G(x₀)` in `L^{n+3}(Ω)`, both bounded in terms of `D`.
* **Schauder.** The coefficient frozen at the extension of `v` to `closure Ω` is
  `min α γ₀`-Hölder on `closure Ω` with a constant bounded in terms of `K_x`, `L` and the constant
  of `v` (`HolderOnWith.superposition`). The global Schauder estimate for linear equations
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_forall_graph`), uniform over coefficients
  with bounded Hölder constants, bounds the Hölder constant and the supremum of a representative
  `h₁` of `∇u` on `closure Ω`.
* **Lipschitz.** The function `v` is differentiable on `Ω` with derivative `h₁`
  (`TauCeti.W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq`) and bounded by
  `M`, so on the Lipschitz domain `Ω` it is `min α 1`-Hölder with constant a multiple of
  `sup ‖h₁‖ + M` (`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`).
* **Schauder again.** The coefficient frozen at `v` is now `min α 1`-Hölder with a constant
  bounded in terms of the data, and a second application of the linear estimate gives the
  exponent `β`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.29 and 8.33, and Theorem 13.7 (the global gradient Hölder estimate for quasilinear
  equations, given a bound on the solution).
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968, Chapter 4, Section 6.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-! ### Truncating the coefficient outside the range of the solution -/

/-- **Truncation.** If `A(x, s)` is uniformly elliptic, `α`-Hölder in `x ∈ S` with constant `K_x`
for `s ∈ [-M, M]` and Lipschitz in `s ∈ [-M, M]` with constant `L`, then
`A(x, max (-M) (min M s))` has these properties for every `s`, and is `L`-Lipschitz in `s` on the
whole line. -/
private theorem truncation {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam M : ℝ} {α Kx L : ℝ≥0} (hM : 0 ≤ M)
    (hA : ∀ s ∈ Icc (-M) M, UniformlyEllipticOn S (fun x => A x s) lam Lam)
    (hAx : ∀ s ∈ Icc (-M) M, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s)) S)
    (hAs : ∀ x ∈ S, LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) :
    (∀ s, UniformlyEllipticOn S (fun x => A x (max (-M) (min M s))) lam Lam) ∧
      (∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x (max (-M) (min M s)))) S) ∧
      ∀ x ∈ S, LipschitzWith L fun s => matrixBilinearForm (A x (max (-M) (min M s))) := by
  have hc : ∀ s, max (-M) (min M s) ∈ Icc (-M) M := fun s =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left M s)⟩
  have hcL : LipschitzWith 1 fun s => max (-M) (min M s) :=
    (LipschitzWith.id.const_min M).const_max (-M)
  refine ⟨fun s => hA _ (hc s), fun s => hAx _ (hc s), fun x hx => ?_⟩
  simpa [Function.comp_def] using
    lipschitzOnWith_univ.1 ((hAs x hx).comp hcL.lipschitzOnWith fun s _ => hc s)

/-- If `|u| ≤ M` almost everywhere on `Ω`, then a weak solution of the quasilinear equation with
coefficient `A(x, u)` is also one with the truncated coefficient `A(x, max (-M) (min M u))`. -/
private theorem energyFormH1_truncation_eq {u : W1p volume Ω 2}
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M : ℝ}
    (huM : ∀ᵐ x ∂volume.restrict Ω, |W1p.value u x| ≤ M)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * φ x)
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun x => A x (max (-M) (min M (W1p.value u x)))) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * φ x := by
  rw [← hu φ]
  refine energyFormH1_congr_ae (huM.mono fun x hx => ?_) .rfl .rfl _ _
  rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]

/-! ### De Giorgi up to the boundary, with constants -/

/-- On a finite measure, the `Lʳ` norm of a function is bounded by its `L^q` norm for `r ≤ q`:
`‖f‖_r ≤ D μ(X)^(1/r - 1/q)` when `‖f‖_q ≤ D`. -/
private theorem toReal_eLpNorm_le_of_toReal_eLpNorm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {r : ℝ≥0} {q : ℝ≥0∞} (hr : 0 < r)
    (hrq : (r : ℝ≥0∞) ≤ q) (hf : MemLp f q μ) {D : ℝ≥0} (hfD : (eLpNorm f q μ).toReal ≤ D) :
    (eLpNorm f r μ).toReal ≤
      (ENNReal.ofReal D * μ univ ^ (1 / (r : ℝ) - 1 / q.toReal)).toReal := by
  have he : 0 ≤ 1 / (r : ℝ) - 1 / q.toReal := by
    rcases eq_or_ne q ⊤ with rfl | hq
    · simp
    have hrq' : (r : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq hrq
    exact sub_nonneg.2 (one_div_le_one_div_of_le (NNReal.coe_pos.2 hr) hrq')
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top μ univ))) ?_
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by simpa using hrq)
    hf.aestronglyMeasurable).trans (mul_le_mul_left ?_ _)
  exact (ENNReal.le_ofReal_iff_toReal_le hf.eLpNorm_ne_top D.coe_nonneg).2 hfD

/-- **Shifting the divergence datum by a constant.** On a bounded open set, the weak equation
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` tested against test functions holds against all of `H¹₀(Ω)` with `G`
replaced by `G - c` for any constant vector `c`: the gradient of an `H¹₀(Ω)` function has integral
zero. -/
private theorem energyFormH1_eq_setIntegral_sub_setIntegral_inner_sub_const
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    {u : W1p volume Ω 2} {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hG : MemLp G ⊤ (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) + ∫ x in Ω, f x * φ x)
    (c : EuclideanSpace ℝ (Fin (n + 1))) (φ : W1p0 volume Ω 2) :
    energyFormH1 a 0 0 u (φ : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (φ : W1p volume Ω 2) x ∂volume -
        ∫ x in Ω, ⟪-(G x - c), W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ ∂volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have h := forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner le_rfl ha hu
    (hG.mono_exponent le_top) hf φ
  rw [W1p.restrictL_self] at h
  rw [h]
  congr 1
  have hG2 : MemLp (fun x => -G x) 2 (volume.restrict Ω) := (hG.mono_exponent le_top).neg
  have h1 : Integrable (fun x => ⟪-G x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict Ω) :=
    (L2.integrable_inner hG2.toLp (W1p.gradient (φ : W1p volume Ω 2))).congr
      (hG2.coeFn_toLp.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
  have h2 : Integrable (fun x => ⟪c, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict Ω) :=
    ((Lp.memLp (W1p.gradient (φ : W1p volume Ω 2))).integrable one_le_two).const_inner c
  have h0 : ∫ x in Ω, ⟪c, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ = 0 := by
    simpa only [real_inner_comm] using W1p0.setIntegral_inner_gradient_eq_zero hΩ φ c
  rw [← add_zero (∫ x in Ω, ⟪-G x, _⟫_ℝ), ← h0, ← integral_add h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← inner_add_left, neg_add_eq_sub, neg_sub]

/-- A function that is `α`-Hölder on `closure Ω` with constant `K` stays within `K d^α` of one of
its values on `Ω`, where `d` is the diameter of `closure Ω`. -/
private theorem exists_norm_neg_sub_le
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) {α K : ℝ≥0}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : HolderOnWith K α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ c : EuclideanSpace ℝ (Fin (n + 1)), ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖-(G x - c)‖ ≤ K * diam (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ^ (α : ℝ) := by
  rcases (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp [h]⟩
  refine ⟨G x₀, fun x hx => ?_⟩
  rw [norm_neg, ← dist_eq_norm]
  refine (hG.dist_le (subset_closure hx) (subset_closure hx₀)).trans ?_
  gcongr
  exact dist_le_diam_of_mem hΩ.closure (subset_closure hx) (subset_closure hx₀)

/-- **De Giorgi up to the boundary, with constants.** On a bounded Lipschitz domain `Ω ⊆ ℝⁿ⁺¹`,
for `n + 1 < q`, `λ, Λ` and a bound `D` on the data, there are an exponent `γ₀ ∈ (0, 1]` and a
constant `K` such that every weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` agrees
almost everywhere with a `γ₀`-Hölder function on `Ω` with constant `K`, whenever `A(x, s)` is, for
every `s`, uniformly elliptic with constants `λ, Λ`, Hölder in `x` and Lipschitz in `s` on
`closure Ω`, the Hölder constant of `G` is at most `D` and `‖f‖_{L^q(Ω)} ≤ D`. -/
private theorem exists_holderOnWith_value_of_quasilinear_eq
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩL : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E) {α : ℝ≥0}
    (hα : 0 < α) {q : ℝ≥0∞} (hq : 2 ≤ q) (hqn : (n : ℝ≥0∞) + 1 < q) (lam Lam : ℝ) (D : ℝ≥0) :
    ∃ γ₀ K : ℝ≥0, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ ∀ {u : W1p0 volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kx L KG : ℝ≥0},
      (∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        (fun x => A x s) lam Lam) →
      (∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzWith L fun s => matrixBilinearForm (A x s)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v ∧ HolderOnWith K γ₀ v Ω := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨r, hnr, hrq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hqn
  have hnr' : (n : ℝ) + 1 < r := by exact_mod_cast hnr
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨γ₀, C₀, hγ₀, hγ₀1, hC₀, hDG⟩ := hΩL.exists_ae_eq_and_holderOnWith_quasilinear
    (mu := volume) hΩ (lam := lam) (Lam := Lam) (r := r) (q := n + 3)
    (by exact_mod_cast (show (1 : ℝ) < r by linarith)) (by rw [hcard]; linarith)
    (by push_cast; linarith) (by rw [hcard]; push_cast; linarith)
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  set d := diam (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  set Bf := (ENNReal.ofReal D * μ univ ^ (1 / (r : ℝ) - 1 / q.toReal)).toReal
  set BG := (μ univ ^ (((n + 3 : ℝ≥0) : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal (D * d ^ (α : ℝ))).toReal
  refine ⟨γ₀, (C₀ * (Bf / lam + BG / lam)).toNNReal, hγ₀, by exact_mod_cast hγ₀1,
    fun {u A G f Kx L KG} hA hAx hAs hG hKG hf hfD hu => ?_⟩
  have hlam : 0 < lam := (hA 0).pos
  obtain ⟨hAΩ, hAm, hAc⟩ := caratheodory_of_holderOnWith hα hA (fun _ => ⟨Kx, fun s _ => hAx s⟩)
    fun _ => ⟨L, fun x hx => (hAs x hx).lipschitzOnWith.mono (subset_univ _)⟩
  -- Shift `G` by its value at a point of `Ω`, so that it is bounded by `D d^α`.
  obtain ⟨c, hGc⟩ := exists_norm_neg_sub_le hΩ (hG.mono_const hKG)
  have hGtop : MemLp G ⊤ μ := hG.memLp_top hα hΩ.closure Ω.isOpen.measurableSet subset_closure
  have hFtop : MemLp (fun x => -(G x - c)) ⊤ μ := (hGtop.sub (memLp_const c)).neg
  have hell := UniformlyEllipticOn.apply_of_forall hAΩ (W1p.value (u : W1p volume Ω 2))
  have hint : MemLp (fun x => energyIntegrand (A x (W1p.value (u : W1p volume Ω 2) x)) 0 0) ⊤ μ :=
    memLp_energyIntegrand_of_bounds hell.upper_nonneg
      ((Lp.aestronglyMeasurable _).apply_of_forall_of_continuousAt hAm
        (hAc.mono fun _ hx => hx.continuousAt)) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ hx η ξ => hell.upper_bound hx η ξ) (beta := 0)
      (fun _ _ => by simp) (gamma := 0) (fun _ _ => by simp)
  obtain ⟨v, huv, hv⟩ := hDG (u := u) (g := 0) (G := fun _ => 0) (K₀ := 0) (K₁ := 0)
    (F := fun x => -(G x - c)) hAΩ hAm hAc (hf.mono_exponent hrq.le) (hFtop.mono_exponent le_top)
    (by rw [sub_zero]; exact u.property)
    (energyFormH1_eq_setIntegral_sub_setIntegral_inner_sub_const hΩ hint hGtop
      (hf.mono_exponent hq) hu c)
    (by rw [W1p.value_zero]; exact Lp.coeFn_zero _ _ _) (LipschitzWith.const 0).lipschitzOnWith
    (fun _ _ => by simp)
  refine ⟨v, huv, hv.mono_const (Real.toNNReal_le_toNNReal ?_)⟩
  -- The data norms are bounded in terms of `D`.
  have hfr := toReal_eLpNorm_le_of_toReal_eLpNorm_le (by exact_mod_cast
    (show (0 : ℝ) < r by linarith)) hrq.le hf hfD
  have hFr : (eLpNorm (fun x => -(G x - c)) ((n + 3 : ℝ≥0) : ℝ≥0∞) μ).toReal ≤ BG :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (measure_ne_top μ univ)) ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound
        hFtop.aestronglyMeasurable (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hGc))
  simp only [NNReal.coe_zero, add_zero]
  gcongr

/-! ### The Schauder step -/

/-- **One Schauder step with constants.** Let `Ω ⊆ ℝⁿ⁺¹` be bounded with `C^{1,α}` boundary, let
`α' ≤ α`, `α' ≤ γ`, `α' ≤ 1`, and let `0 < β < 1` with `β ≤ α'` and `β ≤ 1 - (n + 1) / q`. Given
`λ, Λ`, constants `K_x, L, K_w` and a bound `D` on the data, there is a constant `C` with the
following property. Let `A(x, s)` be, for every `s`, uniformly elliptic with constants `λ, Λ` and
`α`-Hölder in `x` with constant `K_x` on `closure Ω`, and `L`-Lipschitz in `s`. Let `G` have Hölder
constant at most `D` on `closure Ω`, let `‖f‖_{L^q(Ω)} ≤ D`, and let `u ∈ H¹₀(Ω)` with `‖u‖ ≤ D`
agree almost everywhere with a function `w` that is `γ`-Hölder on `closure Ω` with constant `K_w`.
If `u` is a weak solution of `-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G`, then `∇u` agrees almost everywhere
with a function that is `β`-Hölder on `closure Ω` with constant `C` and bounded there by `C`. -/
private theorem exists_holderOnWith_gradient_of_holderOnWith_value
    {α α' γ β : ℝ≥0} (hα'α : α' ≤ α) (hα'γ : α' ≤ γ) (hα'1 : α' ≤ 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hβα' : β ≤ α') {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
          HolderWith Kψ α (fderiv ℝ ψ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (lam Lam : ℝ) (Kx L Kw D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : W1p0 volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {KG : ℝ≥0},
      (∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        (fun x => A x s) lam Lam) →
      (∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzWith L fun s => matrixBilinearForm (A x s)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D → ‖u‖ ≤ D →
      HolderOnWith Kw γ w (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] w →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient (u : W1p volume Ω 2)) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith C.toNNReal β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), edist x y ≤ d :=
    ⟨_, fun _ hx _ hy => Metric.edist_le_diam_of_mem hΩ.closure hx hy⟩
  obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_forall_graph hβ hβ1 hβα' hq hβq hΩ
    (forall_frontier_chart_of_le hα'α hα'1 hbdry) lam Lam
    (Kx * d ^ ((α : ℝ) - α') + L * (Kw * d ^ ((γ : ℝ) - α')) : ℝ≥0)
  set Q : ℝ := D * d ^ ((α : ℝ) - α') + D + D with hQ_def
  refine ⟨C * Q, by positivity, fun {u A G f w KG} hA hAx hAs hG hKG hf hfD huD hw huw hu => ?_⟩
  -- The coefficient frozen at `w` is `α'`-Hölder on `closure Ω`.
  have haK := (hw.of_le hd hα'γ).superposition (mapsTo_univ _ _)
    (fun s _ => (hAx s).of_le hd hα'α) fun x hx => (hAs x hx).lipschitzOnWith
  have hu' : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (w x)) 0 0 (u : W1p volume Ω 2)
      (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Ω, f x * φ x := fun φ => by
    rw [← hu φ]
    exact energyFormH1_congr_ae (huw.mono fun x hx => by rw [hx]) .rfl .rfl _ _
  obtain ⟨h, hae, hK, hsup⟩ := H (UniformlyEllipticOn.apply_of_forall hA w) haK le_rfl
    (hG.of_le hd hα'α) hf hu'
  -- The right-hand side of the linear estimate is at most `C Q`.
  have hQ : C * ((KG * d ^ ((α : ℝ) - α') : ℝ≥0) + (eLpNorm f q (volume.restrict Ω)).toReal +
      ‖u‖) ≤ C * Q := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [hQ_def]
    push_cast
    gcongr
  exact ⟨h, hae, hK.mono_const (Real.toNNReal_le_toNNReal hQ), fun y hy => (hsup y hy).trans hQ⟩

/-! ### The global estimate -/

/-- **The global `C^{1,β}` estimate for quasilinear equations.** Let `Ω ⊆ ℝⁿ⁺¹` be a bounded open
set with `C^{1,α}` boundary: for every frontier point `x` there are rigid coordinates `e` with
`e x = 0` and a `C¹` function `ψ` with `ψ 0 = 0` and `α`-Hölder derivative such that, inside a
normal cylinder, `Ω` is the region above the graph of `ψ`. Let `0 < β < 1` with `β ≤ α`, let
`2 ≤ q ≤ ∞` with `β ≤ 1 - (n + 1) / q`, where `(n + 1) / ∞ = 0`, and fix `λ, Λ`, a range bound
`M ≥ 0`, constants `K_x, L` and a bound `D` on the data. There is a constant `C ≥ 0` such that the
following holds.

Let `A(x, s)` be, for `s ∈ [-M, M]`, uniformly elliptic with constants `λ, Λ` on `closure Ω`,
`α`-Hölder in `x ∈ closure Ω` with constant `K_x` and Lipschitz in `s ∈ [-M, M]` with constant `L`.
Let `G` be `α`-Hölder on `closure Ω` with constant at most `D`, let `f ∈ L^q(Ω)` with
`‖f‖_{L^q(Ω)} ≤ D`, and let `u ∈ H¹₀(Ω)` with `‖u‖_{H¹(Ω)} ≤ D` and `|u| ≤ M` almost everywhere on
`Ω` be a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`,

that is `∫_Ω ⟨A(x, u) ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`. Then `∇u`
agrees almost everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω` with constant `C`
and bounded there by `C`.

The constant depends only on `Ω`, its boundary charts, `n`, `α`, `β`, `q`, `λ`, `Λ`, `M`, `K_x`,
`L` and `D`: only the constants of `A` on the range `[-M, M]` of the solution enter. -/
theorem exists_holderOnWith_gradient_closure_and_norm_le_quasilinear
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
          HolderWith Kψ α (fderiv ℝ ψ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (lam Lam : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : W1p0 volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {KG : ℝ≥0},
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D → ‖u‖ ≤ D →
      (∀ᵐ x ∂volume.restrict Ω, |W1p.value (u : W1p volume Ω 2) x| ≤ M) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient (u : W1p volume Ω 2)) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith C.toNNReal β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C := by
  have hα : 0 < α := hβ.trans_le hβα
  have hΩL : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E :=
    isLipschitzDomain_of_contDiffAt fun x hx => by
      obtain ⟨e, ψ, h₀, r₀, -, hex, hh₀, hr₀, hψ0, hψ, -, hgraph⟩ := hbdry x hx
      exact ⟨e, ψ, h₀, r₀, hex, hh₀, hr₀, hψ0, hψ.contDiffAt, hgraph⟩
  obtain ⟨γ₀, Kv, hγ₀, hγ₀1, hDG⟩ := exists_holderOnWith_value_of_quasilinear_eq hΩ hΩL hα hq
    (natCast_add_one_lt_of_le_one_sub_div (NNReal.coe_pos.2 hβ) (zero_lt_two.trans_le hq).ne' hβq)
    lam Lam D
  -- The first Schauder step, at the exponent `β₁ = min β (min α γ₀)`.
  have hβ₁ : 0 < min β (min α γ₀) := lt_min hβ (lt_min hα hγ₀)
  obtain ⟨C₁, -, H₁⟩ := exists_holderOnWith_gradient_of_holderOnWith_value (min_le_left _ _)
    (min_le_right _ _) ((min_le_right _ _).trans hγ₀1) hβ₁ ((min_le_left _ _).trans_lt hβ1)
    (min_le_right _ _) hq (le_trans (by exact_mod_cast min_le_left _ _) hβq) hΩ hbdry lam Lam
    Kx L Kv D
  -- The second Schauder step, at the exponent `β`, for a solution which is `min α 1`-Hölder.
  obtain ⟨CL, hCL⟩ := hΩL.exists_holderOnWith_of_norm_fderiv_le hΩ (α := min α 1) (min_le_right _ _)
  obtain ⟨C₂, hC₂, H₂⟩ := exists_holderOnWith_gradient_of_holderOnWith_value (min_le_left _ _)
    le_rfl (min_le_right _ _) hβ hβ1 (le_min hβα hβ1.le) hq hβq hΩ hbdry lam Lam Kx L
    (CL * (C₁.toNNReal + M.toNNReal)) D
  refine ⟨C₂, hC₂, fun {u A G f KG} hA hAx hAs hG hKG hf hfD huD huM hu => ?_⟩
  obtain ⟨hA', hAx', hAs'⟩ := truncation hM hA hAx hAs
  -- `u` solves the equation with the coefficient truncated outside `[-M, M]`.
  have hu' := energyFormH1_truncation_eq huM hu
  -- De Giorgi, then the first Schauder step.
  obtain ⟨v, huv, hv⟩ := hDG hA' hAx' hAs' hG hKG hf hfD hu'
  obtain ⟨w₁, hw₁v, hw₁⟩ := hv.exists_eqOn_holderOnWith_closure hγ₀
  have huw : ∀ {w}, EqOn w v Ω → W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] w :=
    fun hw => huv.trans (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => (hw hx).symm)
  obtain ⟨h₁, hae₁, hK₁, hsup₁⟩ := H₁ hA' hAx' hAs' hG hKG hf hfD huD hw₁ (huw hw₁v) hu'
  -- `v` is differentiable on `Ω` with derivative `h₁`, and bounded by `M`.
  obtain ⟨-, hder, -⟩ := W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq hΩ
    hΩL hγ₀ hβ₁ huv hv hae₁ (hK₁.mono subset_closure)
  have hvc : ContinuousOn v Ω := hv.continuousOn hγ₀
  have hvae : v =ᵐ[volume.restrict Ω] fun x => max (-M) (min M (v x)) := by
    filter_upwards [huv, huM] with x h1 h2
    rw [← h1, min_eq_right (abs_le.1 h2).2, max_eq_right (abs_le.1 h2).1]
  have hvM : EqOn v (fun x => max (-M) (min M (v x))) Ω := Measure.eqOn_open_of_ae_eq hvae
    Ω.isOpen hvc ((continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hvc)
  -- `v` is `min α 1`-Hölder on `Ω`, by its derivative bound on the Lipschitz domain `Ω`.
  have hvα := hCL (g := v) (M := M.toNNReal) (L := C₁.toNNReal)
    (fun x hx => (hder x hx).differentiableAt)
    (fun x hx => by
      rw [hvM hx, Real.norm_eq_abs, Real.coe_toNNReal _ hM]
      exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    (fun x hx => by
      rw [(hder x hx).fderiv, innerSL_apply_norm]
      exact (hsup₁ x (subset_closure hx)).trans (Real.le_coe_toNNReal _))
  obtain ⟨w₂, hw₂v, hw₂⟩ := hvα.exists_eqOn_holderOnWith_closure (lt_min hα one_pos)
  exact H₂ hA' hAx' hAs' hG hKG hf hfD huD hw₂ (huw hw₂v) hu'

end PDE

end TauCeti
