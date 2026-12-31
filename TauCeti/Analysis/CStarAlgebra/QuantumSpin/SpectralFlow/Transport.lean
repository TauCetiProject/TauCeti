/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.SpectralFlow.Filter
public import TauCeti.Analysis.Matrix.Eigenvalues.IsolatedBand
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.OperatorMonotone.DaleckiiKrein
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.CStarAlgebra.Action.Inner
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.MeasureTheory.Integral.Bochner.Star

/-!
# Exact finite-volume spectral flow and band transport

For a path `s ↦ H s` of finite-dimensional complex Hermitian matrices on a set `S ⊆ ℝ` with a
uniform spectral margin `γ > 0` separating `spectrum ℝ (H s)` from the entire continuously moving
window `[a s, b s]` (`Matrix.IsIsolatedBand`: every eigenvalue lies in `[a s, b s]`, is
`≤ a s - γ`, or is `≥ b s + γ`), this file constructs:

* the Bochner-integral generator
  `generator γ H H' = ∫ t, filter γ t • (exp (i t H) * H' * exp (-i t H))`
  (anti-Hermitian when `H` and `H'` are Hermitian, by `star_generator`) and its counterpart
  `hermitianGenerator γ H H' = -i • generator γ H H'` (Hermitian when `H` and `H'` are Hermitian,
  with `generator = i • hermitianGenerator`), proves linearity in `H'`, unitary equivariance
  (without requiring `0 < γ` or Hermiticity), the exact eigenbasis matrix-element formula, and the
  commutator identity `P' = [A, P]` (`hasDerivWithinAt_bandProjector_eq_commutator`, assuming
  continuity of `a` and `b` within `S` at `s₀`, Hermiticity and window separation `γ > 0` on `S`,
  and `HasDerivWithinAt H H' S s₀`);
* the ordered flow `unitaryFlow γ H H'` solving `U' = A U`, `U 0 = 1` on `[0, 1]` via
  `TauCeti.dysonSeriesLeft`, assuming `0 < γ`, Hermiticity of `H` on `[0, 1]`, and continuity of
  both `H` and `H'` on `[0, 1]` for the ODE and uniqueness; assuming additionally that `H'` is
  Hermitian on `[0, 1]` yields unitarity (`unitaryFlow_mem_unitary`) and propagator composition
  (`propagator_mul_propagator`); assuming `H'` is continuous on `[0, 1]`, `H` is Hermitian and
  differentiable within `[0, 1]` with derivative `H'`, and `a`, `b` are continuous on `[0, 1]` with
  uniform window separation `γ > 0` yields exact band transport
  `U s * P 0 * U sᴴ = P s` (`unitaryFlow_mul_bandProjector_zero_mul_star`).

The underlying isolated-band predicate, band projector, local stability, Daleckii–Krein
differentiability, and continuity-only invariance results (eigenvalue count, trace, rank, and
window-endpoint independence) live in `TauCeti/Analysis/Matrix/Eigenvalues/IsolatedBand.lean`.

No differentiable choice of individual eigenvectors is used, and no inverse of a zero-energy
Hamiltonian is taken. For the two-level model `twoLevelH s = !![0, s; s, 1]` at `s = 0` with
window `[-(1 / 4), 1 / 4]` and gap `γ = 1 / 2`, we compute the generator
(`generator_twoLevel_zero`), the band projector
`P₀ = (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)` (`bandProjector_twoLevelH_zero`), and compute
`P'(0)` independently from the explicit closed-form `2 × 2` band projector
(`hasDerivAt_bandProjector_twoLevelH_zero`), confirming without using the commutator identity that
`[A, P₀] = !![0, -1; -1, 0]` matches `P'(0)` while the opposite-sign Hermitian convention
`D = i • A`, `U' = i • D * U` yields its negative `!![0, 1; 1, 0]`
(`commutator_generator_bandProjector_twoLevel_zero`,
`commutator_I_smul_D_bandProjector_twoLevel_zero`).

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, Lemma 7.1 and (7.2)–(7.8), pp. 34–35. The generator sign
  convention follows the corrected anti-Hermitian form
  `A_s = ∫ F(t) exp(i H_s t) H'_s exp(-i H_s t) dt`
  with `U' = A_s U` and `P' = [A_s, P]` (equivalently `G_s = -i A_s` Hermitian and `U' = i G_s U`).
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace TauCeti.QuantumSpin.SpectralFlow

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The anti-Hermitian generator and its Hermitian counterpart -/

/-- The Bochner-integral spectral-flow generator
`A = ∫ t, filter γ t • (exp (i t H) * H' * exp (-i t H))`. When `H` and `H'` are Hermitian, `A` is
anti-Hermitian (`star_generator`). -/
def generator (γ : ℝ) (H H' : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, filter γ t •
    (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H))

/-- The counterpart `G = -i • A` of `generator γ H H'`, satisfying `A = i • G` and
`U' = i • G * U`. When `H` and `H'` are Hermitian, `G` is Hermitian
(`isHermitian_hermitianGenerator`). -/
def hermitianGenerator (γ : ℝ) (H H' : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • generator γ H H'

theorem generator_def (γ : ℝ) (H H' : Matrix n n ℂ) :
    generator γ H H' =
      ∫ t : ℝ, filter γ t •
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) :=
  (rfl)

theorem hermitianGenerator_def (γ : ℝ) (H H' : Matrix n n ℂ) :
    hermitianGenerator γ H H' = -Complex.I • generator γ H H' :=
  (rfl)

@[simp]
theorem I_smul_hermitianGenerator (γ : ℝ) (H H' : Matrix n n ℂ) :
    Complex.I • hermitianGenerator γ H H' = generator γ H H' := by
  simp [hermitianGenerator, smul_smul]

/-- Integrability of the Bochner integrand defining `generator γ H H'` for `0 < γ` and Hermitian
`H`. -/
theorem integrable_generator_integrand {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (H' : Matrix n n ℂ) :
    Integrable fun t : ℝ ↦ filter γ t •
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) := by
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) :=
    (TauCeti.differentiable_exp_smul_mul_mul_exp_neg_smul H H').continuous.comp
      Complex.continuous_ofReal
  refine ((integrable_filter hγ).norm.mul_const ‖H'‖).mono'
    ((aestronglyMeasurable_filter γ).smul hcont.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, hH.isSelfAdjoint.norm_exp_mul_mul_exp_neg t H']

/-- The generator vanishes on the zero perturbation `H' = 0`. -/
@[simp]
theorem generator_zero (γ : ℝ) (H : Matrix n n ℂ) : generator γ H 0 = 0 := by
  simp [generator_def]

/-- The generator is complex-homogeneous in the perturbation `H'`. -/
theorem generator_smul (γ : ℝ) (H : Matrix n n ℂ) (c : ℂ) (H' : Matrix n n ℂ) :
    generator γ H (c • H') = c • generator γ H H' := by
  rw [generator_def, generator_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [smul_comm c (filter γ t)]

/-- For `0 < γ` and Hermitian `H`, the generator is additive in the perturbation `H'`. -/
theorem generator_add {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (H₁' H₂' : Matrix n n ℂ) :
    generator γ H (H₁' + H₂') = generator γ H H₁' + generator γ H H₂' := by
  rw [generator_def, generator_def, generator_def,
    ← integral_add (integrable_generator_integrand hγ hH H₁')
      (integrable_generator_integrand hγ hH H₂')]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [mul_add, add_mul, smul_add]

/-- For `0 < γ` and Hermitian `H`, the generator commutes with finite sums in the perturbation. -/
theorem generator_sum {ι : Type*} {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    generator γ H (∑ i ∈ s, f i) = ∑ i ∈ s, generator γ H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, generator_add hγ hH, ih]

/-- Operator-norm bound on `generator γ H H'` in terms of the `L¹` norm of `filter γ` and `‖H'‖`,
assuming `H` is Hermitian. -/
theorem norm_generator_le (γ : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ) :
    ‖generator γ H H'‖ ≤ (∫ t : ℝ, ‖filter γ t‖) * ‖H'‖ := by
  rw [generator_def, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [norm_smul, hH.isSelfAdjoint.norm_exp_mul_mul_exp_neg t H']

/-- General adjoint identity for `generator`: `star (generator γ H K) = -generator γ (star H)
(star K)`. In particular, for Hermitian `H` and `K`, `generator γ H K` is anti-Hermitian. -/
@[simp]
theorem star_generator (γ : ℝ) (H K : Matrix n n ℂ) :
    star (generator γ H K) = -generator γ (star H) (star K) := by
  have hst (c : ℂ) : star (NormedSpace.exp (c • H)) = NormedSpace.exp (star c • star H) := by
    rw [NormedSpace.star_exp, star_smul]
  rw [generator_def, generator_def, ← MeasureTheory.integral_star, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_smul, star_filter, star_mul, star_mul, hst, hst]
  have hneg : star (-(Complex.I * (t : ℂ))) = Complex.I * (t : ℂ) := by
    simp [mul_comm]
  have hpos : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [mul_comm]
  rw [hneg, hpos, neg_smul, mul_assoc]

/-- For Hermitian `H` and `H'`, `hermitianGenerator γ H H' = -i • generator γ H H'` is
Hermitian. -/
theorem isHermitian_hermitianGenerator (γ : ℝ) {H H' : Matrix n n ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) :
    (hermitianGenerator γ H H').IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, hermitianGenerator_def, star_smul,
    star_generator, hH.isSelfAdjoint.star_eq, hH'.isSelfAdjoint.star_eq, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, smul_neg, neg_smul]

/-- Continuity of `(H, H') ↦ generator γ H H'` on the pairs with Hermitian first component for
`0 < γ`. -/
private theorem continuousOn_generator_pair {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ generator γ p.1 p.2)
      {p : Matrix n n ℂ × Matrix n n ℂ | p.1.IsHermitian} := by
  let S : Set (Matrix n n ℂ × Matrix n n ℂ) := {p | p.1.IsHermitian}
  intro p₀ _
  have hfst : ContinuousWithinAt (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ p.1) S p₀ :=
    continuousWithinAt_fst
  have hsnd : ContinuousWithinAt (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ p.2) S p₀ :=
    continuousWithinAt_snd
  have hH'_ev : ∀ᶠ p : Matrix n n ℂ × Matrix n n ℂ in 𝓝[S] p₀, ‖p.2‖ ≤ ‖p₀.2‖ + 1 :=
    hsnd.norm.tendsto.eventually (Iic_mem_nhds (lt_add_one ‖p₀.2‖))
  have htend : Tendsto (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ generator γ p.1 p.2)
      (𝓝[S] p₀) (𝓝 (generator γ p₀.1 p₀.2)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ ‖filter γ t‖ * (‖p₀.2‖ + 1)) ?_ ?_
      ((integrable_filter hγ).norm.mul_const (‖p₀.2‖ + 1)) (.of_forall fun t ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (integrable_generator_integrand hγ hp p.2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, hH'_ev] with p hp hbd
      exact .of_forall fun t ↦ by
        rw [norm_smul, hp.isSelfAdjoint.norm_exp_mul_mul_exp_neg t p.2]
        exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    · let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
      have hexp : Tendsto
          (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • p.1))
          (𝓝[S] p₀) (𝓝 (NormedSpace.exp ((Complex.I * (t : ℂ)) • p₀.1))) :=
        NormedSpace.exp_continuous.continuousAt.tendsto.comp
          (hfst.tendsto.const_smul (Complex.I * (t : ℂ)))
      have hexp' : Tendsto
          (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)) • p.1))
          (𝓝[S] p₀) (𝓝 (NormedSpace.exp (-(Complex.I * (t : ℂ)) • p₀.1))) :=
        NormedSpace.exp_continuous.continuousAt.tendsto.comp
          (hfst.tendsto.const_smul (-(Complex.I * (t : ℂ))))
      exact ((hexp.mul hsnd.tendsto).mul hexp').const_smul (filter γ t)
  exact htend

/-- Continuity of `s ↦ generator γ (H s) (H' s)` on any subset `K` of a topological space `X`
where `0 < γ`, `H` and `H'` are continuous on `K`, and `H` is Hermitian on `K`. -/
theorem continuousOn_generator {X : Type*} [TopologicalSpace X] {γ : ℝ} (hγ : 0 < γ)
    {H H' : X → Matrix n n ℂ} {K : Set X} (hH : ∀ s ∈ K, (H s).IsHermitian)
    (hHcont : ContinuousOn H K) (hH'cont : ContinuousOn H' K) :
    ContinuousOn (fun s ↦ generator γ (H s) (H' s)) K :=
  ContinuousOn.comp
    (g := fun p : Matrix n n ℂ × Matrix n n ℂ ↦ generator γ p.1 p.2)
    (f := fun s ↦ (H s, H' s))
    (continuousOn_generator_pair hγ) (hHcont.prodMk hH'cont) fun s hs ↦ hH s hs

/-- Unitary equivariance of `generator`, valid for arbitrary `γ`, `H`, and `H'`. -/
theorem star_mul_generator_mul_of_mem_unitary (γ : ℝ)
    {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (H H' : Matrix n n ℂ) :
    star U * generator γ H H' * U = generator γ (star U * H * U) (star U * H' * U) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let u : unitary (Matrix n n ℂ) := ⟨U, hU⟩
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u
  let L : Matrix n n ℂ →ₗᵢ[ℝ] Matrix n n ℂ :=
    ⟨(e.symm : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ).restrictScalars ℝ, StarAlgEquiv.norm_map e.symm⟩
  have hL (X : Matrix n n ℂ) : L X = star U * X * U :=
    Unitary.conjStarAlgAut_symm_apply (S := ℂ) u X
  have hcont_e : Continuous e.symm := (StarAlgEquiv.isometry e.symm).continuous
  rw [generator_def, generator_def, ← hL, ← L.integral_comp_comm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  change e.symm (filter γ t •
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H))) = _
  rw [map_smul, map_mul, map_mul, NormedSpace.map_exp e.symm hcont_e,
    NormedSpace.map_exp e.symm hcont_e, map_smul, map_smul]
  simp only [e, u, Unitary.conjStarAlgAut_symm_apply]

/-- For `0 < γ` and a real diagonal matrix `diagonal (ofReal ∘ d)`, entry `(j, k)` of
`generator γ (diagonal (ofReal ∘ d)) H'` is `physFourier (filter γ) (d j - d k) * H' j k`. -/
theorem generator_diagonal_apply {γ : ℝ} (hγ : 0 < γ) (d : n → ℝ) (H' : Matrix n n ℂ)
    (j k : n) :
    generator γ (diagonal (Complex.ofReal ∘ d)) H' j k =
      TauCeti.physFourier (filter γ) (d j - d k) * H' j k := by
  let D : Matrix n n ℂ := diagonal (Complex.ofReal ∘ d)
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  have hint := integrable_generator_integrand hγ hD H'
  rw [generator_def, MeasureTheory.integral_matrix_apply hint j k,
    TauCeti.physFourier_def, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h1 : (Complex.I * (t : ℂ)) • D =
      diagonal fun i ↦ Complex.I * (t : ℂ) * (d i : ℂ) := by
    ext p q; by_cases h : p = q <;> simp [D, h]
  have h2 : (-(Complex.I * (t : ℂ))) • D =
      diagonal fun i ↦ -(Complex.I * (t : ℂ)) * (d i : ℂ) := by
    ext p q; by_cases h : p = q <;> simp [D, h]
  simp only [Matrix.smul_apply, smul_eq_mul, neg_smul]
  rw [show -((Complex.I * (t : ℂ)) • D) = (-(Complex.I * (t : ℂ))) • D by rw [neg_smul],
    h1, h2, Matrix.exp_diagonal, Matrix.exp_diagonal, mul_assoc, diagonal_mul, mul_diagonal]
  simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  have he : Complex.exp (Complex.I * (t : ℂ) * (d j : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ)) * (d k : ℂ)) =
      Complex.exp (Complex.I * (((d j - d k) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← he]
  ring

/-- **Exact eigenbasis matrix-element formula for the generator.** For `0 < γ` and a Hermitian
matrix `H` with eigenbasis `U` and eigenvalues `λ`, entry `(j, k)` of `Uᴴ * generator γ H H' * U`
is `physFourier (filter γ) (λ j - λ k) * (Uᴴ * H' * U) j k`. -/
theorem star_eigenvectorUnitary_mul_generator_mul_eigenvectorUnitary_apply
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ)
    (j k : n) :
    (star (hH.eigenvectorUnitary : Matrix n n ℂ) * generator γ H H' *
      (hH.eigenvectorUnitary : Matrix n n ℂ)) j k =
      TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) j k := by
  rw [star_mul_generator_mul_of_mem_unitary γ hH.eigenvectorUnitary.property H H',
    hH.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary,
    show (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix n n ℂ) =
      diagonal (Complex.ofReal ∘ hH.eigenvalues) from rfl,
    generator_diagonal_apply hγ]

/-- Off-diagonal and diagonal entries of the Loewner matrix of the widened band indicator match
the commutator of `physFourier (filter γ)` with the band indicator. -/
private theorem loewnerMatrix_indicator_apply_eq_of_isIsolatedBand
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) {a b : ℝ}
    (hgap : H.IsIsolatedBand a b γ) (j k : n) :
    TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
        (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ) -
      (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues j) : ℝ) : ℂ) *
        TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) =
      TauCeti.loewnerMatrix
        ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
        hH.eigenvalues j k := by
  set f : ℝ → ℝ := (Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ)
  have hf_eq (i : n) : f (hH.eigenvalues i) =
      (Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues i) := by
    have hiff := hgap.mem_Icc_iff_widened (a₀ := a) (b₀ := b)
      (by simpa using half_pos hγ) (by simpa using half_pos hγ)
      (hH.eigenvalues_mem_spectrum_real i)
    by_cases hm : hH.eigenvalues i ∈ Set.Icc a b
    · simp [f, hm, hiff.1 hm]
    · simp [f, hm, hiff.not.1 hm]
  have hder (i : n) : deriv f (hH.eigenvalues i) = 0 :=
    (hgap.hasDerivAt_indicator hγ (hH.eigenvalues_mem_spectrum_real i)).deriv
  have hsame (hj : hH.eigenvalues j ∈ Set.Icc a b ↔ hH.eigenvalues k ∈ Set.Icc a b) :
      dslope f (hH.eigenvalues j) (hH.eigenvalues k) = 0 := by
    rcases eq_or_ne (hH.eigenvalues k) (hH.eigenvalues j) with h | h
    · rw [h, dslope_same, hder j]
    · rw [dslope_of_ne _ h, slope_def_field, hf_eq j, hf_eq k]
      by_cases hm : hH.eigenvalues j ∈ Set.Icc a b
      · simp [hm, hj.1 hm]
      · simp [hm, hj.not.1 hm]
  have hdiff (hsep : γ ≤ |hH.eigenvalues j - hH.eigenvalues k|)
      (hne : hH.eigenvalues k ≠ hH.eigenvalues j) :
      TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
          (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ) -
        (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues j) : ℝ) : ℂ) *
          TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) =
        ((dslope f (hH.eigenvalues j) (hH.eigenvalues k) : ℝ) : ℂ) := by
    have h1 : (hH.eigenvalues j - hH.eigenvalues k : ℂ) ≠ 0 :=
      sub_ne_zero.2 (Complex.ofReal_injective.ne hne.symm)
    have h2 : (hH.eigenvalues k - hH.eigenvalues j : ℂ) ≠ 0 :=
      sub_ne_zero.2 (Complex.ofReal_injective.ne hne)
    rw [physFourier_filter hγ hsep, dslope_of_ne _ hne, slope_def_field, hf_eq j, hf_eq k]
    push_cast; field_simp [h1, h2]; ring
  rw [TauCeti.loewnerMatrix_apply]
  by_cases hj : hH.eigenvalues j ∈ Set.Icc a b <;> by_cases hk : hH.eigenvalues k ∈ Set.Icc a b
  · simp [hj, hk, hsame (iff_of_true hj hk)]
  · exact hdiff
      (Matrix.abs_sub_ge_of_isIsolatedBand hgap (hH.eigenvalues_mem_spectrum_real k) hj hk)
      (fun h ↦ hk (h ▸ hj))
  · have hsep : γ ≤ |hH.eigenvalues j - hH.eigenvalues k| := by
      rw [abs_sub_comm]
      exact Matrix.abs_sub_ge_of_isIsolatedBand hgap (hH.eigenvalues_mem_spectrum_real j) hk hj
    exact hdiff hsep (fun h ↦ hj (h ▸ hk))
  · simp [hj, hk, hsame (iff_of_false hj hk)]

/-- **Commutator identity.** For `0 < γ`, Hermitian `H`, and an isolated band in `[a, b]` with
window separation `γ`, `[generator γ H H', P]` equals the Daleckii–Krein derivative matrix
`U (L ⊙ (Uᴴ H' U)) Uᴴ` of `P`. -/
theorem generator_mul_bandProjector_sub_bandProjector_mul_generator
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ)
    {a b : ℝ} (hgap : H.IsIsolatedBand a b γ) :
    generator γ H H' * H.bandProjector a b - H.bandProjector a b * generator γ H H' =
      (hH.eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
          hH.eigenvalues ⊙
          (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
            (hH.eigenvectorUnitary : Matrix n n ℂ))) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hH.eigenvectorUnitary
  apply e.symm.injective
  have hrhs : e.symm ((hH.eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
          hH.eigenvalues ⊙
          (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
            (hH.eigenvectorUnitary : Matrix n n ℂ))) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ)) =
      TauCeti.loewnerMatrix
        ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
        hH.eigenvalues ⊙
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) := by
    rw [← Unitary.conjStarAlgAut_apply (S := ℂ) hH.eigenvectorUnitary]
    exact e.symm_apply_apply _
  simp only [StarAlgEquiv.coe_toAlgEquiv] at *
  rw [hrhs, map_sub, map_mul, map_mul]
  simp only [e, Unitary.conjStarAlgAut_symm_apply,
    hH.star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary a b]
  ext j k
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, hadamard_apply,
    star_eigenvectorUnitary_mul_generator_mul_eigenvectorUnitary_apply hγ hH H' j k,
    ← loewnerMatrix_indicator_apply_eq_of_isIsolatedBand hγ hH hgap j k]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  ring

/-- **Exact projector derivative identity (`P' = [A, P]`).** Along a Hermitian path on `S ⊆ ℝ`
with uniform window separation `γ > 0`, `s₀ ∈ S`, moving window endpoints `a` and `b` continuous
within `S` at `s₀`, and `HasDerivWithinAt H H' S s₀`, the derivative of the band projector within
`S` at `s₀` equals `[generator γ (H s₀) H', (H s₀).bandProjector (a s₀) (b s₀)]`. -/
theorem hasDerivWithinAt_bandProjector_eq_commutator
    {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ} {a b : ℝ → ℝ} {S : Set ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hacont : ContinuousWithinAt a S s₀) (hbcont : ContinuousWithinAt b S s₀)
    (hH' : HasDerivWithinAt H H' S s₀) :
    HasDerivWithinAt (fun s ↦ (H s).bandProjector (a s) (b s))
      (generator γ (H s₀) H' * (H s₀).bandProjector (a s₀) (b s₀) -
        (H s₀).bandProjector (a s₀) (b s₀) * generator γ (H s₀) H')
      S s₀ := by
  rw [generator_mul_bandProjector_sub_bandProjector_mul_generator hγ (hH s₀ hs₀) H' (hgap s₀ hs₀)]
  exact Matrix.hasDerivWithinAt_bandProjector hγ hH hgap hs₀ hacont hbcont hH'

/-! ### The ordered-unitary spectral flow and exact band transport -/

/-- The spectral-flow generator clamped continuously to `[0, 1]`, allowing direct application of
`TauCeti.dysonSeriesLeft`. -/
def clampedGenerator (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  generator γ (H (Set.projIcc 0 1 zero_le_one s)) (H' (Set.projIcc 0 1 zero_le_one s))

theorem clampedGenerator_def (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) :
    clampedGenerator γ H H' s =
      generator γ (H (Set.projIcc 0 1 zero_le_one s)) (H' (Set.projIcc 0 1 zero_le_one s)) :=
  (rfl)

/-- The exact finite-volume spectral-flow operator `U_s` solving `U' = A_s U`, `U_0 = 1` on
`[0, 1]`, constructed via `TauCeti.dysonSeriesLeft`. When `0 < γ`, `H` is Hermitian on `[0, 1]`,
and `H`, `H'` are continuous on `[0, 1]`, `U_s` satisfies the ODE on `[0, 1]`
(`hasDerivAt_unitaryFlow`); if `H'` is also Hermitian on `[0, 1]`, then `U_s` is unitary
(`unitaryFlow_mem_unitary`). -/
def unitaryFlow (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  TauCeti.dysonSeriesLeft (clampedGenerator γ H H') s

theorem unitaryFlow_def (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) :
    unitaryFlow γ H H' s = TauCeti.dysonSeriesLeft (clampedGenerator γ H H') s :=
  (rfl)

/-- The two-parameter spectral-flow propagator `U(s, t) = U_s * U_tᴴ` transporting the band from
parameter `t` to parameter `s`. When `0 < γ`, `H` and `H'` are Hermitian and continuous on `[0, 1]`,
it is unitary (`propagator_mem_unitary`) and satisfies the composition law
(`propagator_mul_propagator`). -/
def propagator (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s t : ℝ) : Matrix n n ℂ :=
  unitaryFlow γ H H' s * star (unitaryFlow γ H H' t)

theorem propagator_def (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s t : ℝ) :
    propagator γ H H' s t = unitaryFlow γ H H' s * star (unitaryFlow γ H H' t) :=
  (rfl)

theorem clampedGenerator_of_mem {γ : ℝ} {H H' : ℝ → Matrix n n ℂ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    clampedGenerator γ H H' s = generator γ (H s) (H' s) := by
  simp [clampedGenerator_def, Set.projIcc_of_mem zero_le_one hs]

theorem continuous_clampedGenerator {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) :
    Continuous (clampedGenerator γ H H') := by
  have hc := continuousOn_generator hγ hH hHcont hH'cont
  exact (continuousOn_iff_continuous_domRestrict.1 hc).comp continuous_projIcc

theorem star_clampedGenerator (γ : ℝ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian) (s : ℝ) :
    star (clampedGenerator γ H H' s) = -clampedGenerator γ H H' s := by
  rw [clampedGenerator_def, star_generator,
    (hH _ (Set.projIcc 0 1 zero_le_one s).property).isSelfAdjoint.star_eq,
    (hH' _ (Set.projIcc 0 1 zero_le_one s).property).isSelfAdjoint.star_eq]

@[simp]
theorem unitaryFlow_zero (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) :
    unitaryFlow γ H H' 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- The spectral-flow operator is unitary at every parameter `s` when `0 < γ` and both `H` and
`H'` are Hermitian and continuous on `[0, 1]`. -/
theorem unitaryFlow_mem_unitary {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) (s : ℝ) :
    unitaryFlow γ H H' s ∈ unitary (Matrix n n ℂ) :=
  TauCeti.dysonSeriesLeft_mem_unitary (continuous_clampedGenerator hγ hH hHcont hH'cont)
    (star_clampedGenerator γ hH hH') s

/-- The spectral-flow operator satisfies the ODE `U' s = generator γ (H s) (H' s) * U s` for
`s ∈ [0, 1]`, assuming `0 < γ`, `H` is Hermitian on `[0, 1]`, and both `H` and `H'` are continuous
on `[0, 1]`. (No Hermiticity of `H'` is required here.) -/
theorem hasDerivAt_unitaryFlow {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (unitaryFlow γ H H') (generator γ (H s) (H' s) * unitaryFlow γ H H' s) s := by
  have h := TauCeti.hasDerivAt_dysonSeriesLeft
    (continuous_clampedGenerator hγ hH hHcont hH'cont) s
  rwa [clampedGenerator_of_mem hs] at h

/-- Equivalent ODE form: `U' s = i • hermitianGenerator γ (H s) (H' s) * U s` for `s ∈ [0, 1]`,
assuming `0 < γ`, `H` is Hermitian on `[0, 1]`, and both `H` and `H'` are continuous on `[0, 1]`.
(No Hermiticity of `H'` is required here.) -/
theorem hasDerivAt_unitaryFlow_hermitian {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (unitaryFlow γ H H')
      (Complex.I • hermitianGenerator γ (H s) (H' s) * unitaryFlow γ H H' s) s := by
  rw [I_smul_hermitianGenerator]
  exact hasDerivAt_unitaryFlow hγ hH hHcont hH'cont hs

/-- Uniqueness of the solution to `V' = A V`, `V 0 = 1` on `[0, 1]`, assuming `0 < γ`, `H` is
Hermitian on `[0, 1]`, and both `H` and `H'` are continuous on `[0, 1]`. -/
theorem eq_unitaryFlow_of_hasDerivWithinAt {γ : ℝ} (hγ : 0 < γ) {H H' V : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hV0 : V 0 = 1)
    (hVd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt V (generator γ (H s) (H' s) * V s) (Set.Icc 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    V s = unitaryFlow γ H H' s := by
  let A : ℝ → Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    fun t ↦ ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (generator γ (H t) (H' t))
  have hAcont : ContinuousOn A (Set.Icc 0 1) :=
    (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).continuous.comp_continuousOn
      (continuousOn_generator hγ hH hHcont hH'cont)
  exact (convex_Icc (0 : ℝ) 1).eqOn_of_hasDerivWithinAt_clm_apply hAcont hVd
    (fun t ht ↦ (hasDerivAt_unitaryFlow hγ hH hHcont hH'cont ht).hasDerivWithinAt)
    (Set.left_mem_Icc.2 zero_le_one) (by simp [hV0]) hs

/-- **Exact finite-volume band transport.** Along a path `H` on `[0, 1]` that is Hermitian and
differentiable within `[0, 1]` with continuous derivative `H'`, with continuous window endpoints
`a`, `b` on `[0, 1]` and uniform window separation `γ > 0`, the unitary `unitaryFlow γ H H' s`
conjugates the initial band projector `P 0` exactly onto `P s` for every `s ∈ [0, 1]`. -/
theorem unitaryFlow_mul_bandProjector_zero_mul_star {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsIsolatedBand (a s) (b s) γ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unitaryFlow γ H H' s * (H 0).bandProjector (a 0) (b 0) * star (unitaryFlow γ H H' s) =
      (H s).bandProjector (a s) (b s) := by
  have hHcont : ContinuousOn H (Set.Icc 0 1) := fun t ht ↦ (hHd t ht).continuousWithinAt
  have hH' : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H' t).IsHermitian := fun t ht ↦
    Matrix.isHermitian_of_hasDerivWithinAt (uniqueDiffOn_Icc zero_lt_one t ht) hH (hHd t ht)
  let U := unitaryFlow γ H H'
  let P := fun t ↦ (H t).bandProjector (a t) (b t)
  have hUmem := unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont
  let F := fun t ↦ star (U t) * P t * U t
  have hFd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt F 0 (Set.Icc 0 1) t := by
    have hUd := (hasDerivAt_unitaryFlow hγ hH hHcont hH'cont ht).hasDerivWithinAt
      (s := Set.Icc 0 1)
    have hUstard : HasDerivWithinAt (fun u ↦ star (U u))
        (-(star (U t) * generator γ (H t) (H' t))) (Set.Icc 0 1) t := by
      refine hUd.star.congr_deriv ?_
      rw [star_mul, star_generator, (hH t ht).isSelfAdjoint.star_eq,
        (hH' t ht).isSelfAdjoint.star_eq, mul_neg]
    have hPd := hasDerivWithinAt_bandProjector_eq_commutator hγ hH hgap ht
      (hacont t ht) (hbcont t ht) (hHd t ht)
    exact ((hUstard.mul hPd).mul hUd).congr_deriv (by
      simp only [Pi.mul_apply, U, mul_assoc]
      noncomm_ring)
  have hconst : F s = F 0 :=
    isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hFd hs (Set.left_mem_Icc.2 zero_le_one)
  simp only [F, U, unitaryFlow_zero, star_one, one_mul, mul_one] at hconst
  have hUU : U s * star (U s) = 1 := Unitary.mul_star_self_of_mem (hUmem s)
  calc U s * P 0 * star (U s)
      = U s * (star (U s) * P s * U s) * star (U s) := by rw [hconst]
    _ = (U s * star (U s)) * P s * (U s * star (U s)) := by simp only [mul_assoc]
    _ = P s := by rw [hUU, one_mul, mul_one]

/-! ### Two-parameter propagator and path composition -/

/-- The diagonal propagator `U(s, s)` equals `1` when `0 < γ` and both `H` and `H'` are Hermitian
and continuous on `[0, 1]`. -/
@[simp]
theorem propagator_self {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) (s : ℝ) :
    propagator γ H H' s s = 1 :=
  Unitary.mul_star_self_of_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s)

@[simp]
theorem propagator_zero (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) :
    propagator γ H H' s 0 = unitaryFlow γ H H' s := by
  simp [propagator_def]

@[simp]
theorem propagator_zero_left (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (t : ℝ) :
    propagator γ H H' 0 t = star (unitaryFlow γ H H' t) := by
  simp [propagator_def]

@[simp]
theorem star_propagator (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s t : ℝ) :
    star (propagator γ H H' s t) = propagator γ H H' t s := by
  simp [propagator_def, star_mul]

/-- The two-parameter propagator `U(s, t)` is unitary for all `s, t : ℝ` when `0 < γ` and both `H`
and `H'` are Hermitian and continuous on `[0, 1]`. -/
theorem propagator_mem_unitary {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) (s t : ℝ) :
    propagator γ H H' s t ∈ unitary (Matrix n n ℂ) :=
  mul_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s)
    (Unitary.star_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont t))

/-- Path composition for the two-parameter spectral-flow propagator:
`U(s₂, s₁) * U(s₁, s₀) = U(s₂, s₀)`, when `0 < γ` and both `H` and `H'` are Hermitian and continuous
on `[0, 1]`. -/
theorem propagator_mul_propagator {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (s₂ s₁ s₀ : ℝ) :
    propagator γ H H' s₂ s₁ * propagator γ H H' s₁ s₀ = propagator γ H H' s₂ s₀ := by
  have hU1 := Unitary.star_mul_self_of_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s₁)
  simp only [propagator_def]
  calc unitaryFlow γ H H' s₂ * star (unitaryFlow γ H H' s₁) *
        (unitaryFlow γ H H' s₁ * star (unitaryFlow γ H H' s₀))
      = unitaryFlow γ H H' s₂ * (star (unitaryFlow γ H H' s₁) * unitaryFlow γ H H' s₁) *
          star (unitaryFlow γ H H' s₀) := by simp only [mul_assoc]
    _ = unitaryFlow γ H H' s₂ * star (unitaryFlow γ H H' s₀) := by rw [hU1, mul_one]

/-- The two-parameter propagator transports the band projector from `s₀` to `s₁` for
`s₀, s₁ ∈ [0, 1]`, assuming `0 < γ`, `H` is Hermitian and differentiable within `[0, 1]` with
continuous derivative `H'`, and `a`, `b` are continuous on `[0, 1]` with uniform window separation
`γ`. -/
theorem propagator_mul_bandProjector_mul_star {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) :
    propagator γ H H' s₁ s₀ * (H s₀).bandProjector (a s₀) (b s₀) *
      star (propagator γ H H' s₁ s₀) = (H s₁).bandProjector (a s₁) (b s₁) := by
  have hHcont : ContinuousOn H (Set.Icc 0 1) := fun t ht ↦ (hHd t ht).continuousWithinAt
  have hH' : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H' t).IsHermitian := fun t ht ↦
    Matrix.isHermitian_of_hasDerivWithinAt (uniqueDiffOn_Icc zero_lt_one t ht) hH (hHd t ht)
  have h0 := unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH'cont hHd hacont hbcont hgap hs₀
  have h1 := unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH'cont hHd hacont hbcont hgap hs₁
  have hstar : star (unitaryFlow γ H H' s₀) * unitaryFlow γ H H' s₀ = 1 :=
    Unitary.star_mul_self_of_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s₀)
  rw [← h0, ← h1, propagator_def, star_mul, star_star]
  simp only [mul_assoc, ← mul_assoc (star (unitaryFlow γ H H' s₀)) (unitaryFlow γ H H' s₀),
    hstar, one_mul]

/-- The propagator from `s₀` to `s₀ + t` equals the left Dyson series of the shifted clamped
generator when `0 < γ` and both `H` and `H'` are Hermitian and continuous on `[0, 1]`. -/
theorem propagator_add_eq_dysonSeriesLeft {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (s₀ t : ℝ) :
    propagator γ H H' (s₀ + t) s₀ =
      TauCeti.dysonSeriesLeft (fun u ↦ clampedGenerator γ H H' (s₀ + u)) t := by
  have hcA := continuous_clampedGenerator hγ hH hHcont hH'cont
  rw [propagator_def, unitaryFlow_def, unitaryFlow_def, TauCeti.star_dysonSeriesLeft hcA,
    show (fun s ↦ star (clampedGenerator γ H H' s)) = -clampedGenerator γ H H' from
      funext (star_clampedGenerator γ hH hH'),
    TauCeti.dysonSeriesLeft_comp_const_add hcA s₀ t]

/-! ### Explicit two-level sign check -/

section TwoLevelCheck

/-- The two-level test Hamiltonian `H₂ s = [[0, s], [s, 1]]`. -/
def twoLevelH (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (s : ℂ); (s : ℂ), 1]

/-- The derivative `H₂' = [[0, 1], [1, 0]]` of `twoLevelH`. -/
def twoLevelH' : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

theorem twoLevelH_def (s : ℝ) : twoLevelH s = !![0, (s : ℂ); (s : ℂ), 1] := (rfl)

theorem twoLevelH'_def : twoLevelH' = !![0, 1; 1, 0] := (rfl)

theorem isHermitian_twoLevelH (s : ℝ) : (twoLevelH s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH, Matrix.conjTranspose_apply]

theorem isHermitian_twoLevelH' : twoLevelH'.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH', Matrix.conjTranspose_apply]

theorem hasDerivAt_twoLevelH (s : ℝ) : HasDerivAt twoLevelH twoLevelH' s := by
  refine Matrix.hasDerivAt_iff_entries.2 fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [twoLevelH, twoLevelH'] using hasDerivAt_const s (0 : ℂ)
  · simpa [twoLevelH, twoLevelH'] using (hasDerivAt_id s).ofReal_comp
  · simpa [twoLevelH, twoLevelH'] using (hasDerivAt_id s).ofReal_comp
  · simpa [twoLevelH, twoLevelH'] using hasDerivAt_const s (1 : ℂ)

/-- General two-level diagonal generator formula for `diag(0, g)` and `0 < γ ≤ g`. -/
theorem generator_diagonal_twoLevel {γ g : ℝ} (hγ : 0 < γ) (hg : γ ≤ g) :
    generator γ (diagonal (Complex.ofReal ∘ ![0, g])) twoLevelH' =
      !![0, (g : ℂ)⁻¹; -(g : ℂ)⁻¹, 0] := by
  have hg_pos : 0 < g := lt_of_lt_of_le hγ hg
  have hpos : TauCeti.physFourier (filter γ) g = -(g : ℂ)⁻¹ :=
    physFourier_filter hγ (by rwa [abs_of_pos hg_pos])
  have hneg : TauCeti.physFourier (filter γ) (-g) = (g : ℂ)⁻¹ := by
    have h := physFourier_filter hγ (ω := -g) (by rwa [abs_neg, abs_of_pos hg_pos])
    simpa using h
  ext i j
  rw [generator_diagonal_apply hγ ![0, g] twoLevelH' i j]
  fin_cases i <;> fin_cases j <;> simp [twoLevelH', hpos, hneg]

/-- At `s = 0` with gap parameter `γ = 1 / 2`, the anti-Hermitian generator for `twoLevelH` is
`!![0, 1; -1, 0]`. -/
theorem generator_twoLevel_zero :
    generator (1 / 2) (twoLevelH 0) twoLevelH' = !![0, 1; -1, 0] := by
  have hdiag : twoLevelH 0 = diagonal (Complex.ofReal ∘ ![0, (1 : ℝ)]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoLevelH]
  rw [hdiag]
  simpa using generator_diagonal_twoLevel (γ := 1 / 2) (g := 1) (by norm_num) (by norm_num)

/-- At `s = 0`, the low-band projector of `twoLevelH 0` for the window `[-(1 / 4), 1 / 4]` is
`!![1, 0; 0, 0]`. -/
theorem bandProjector_twoLevelH_zero :
    (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4) = !![1, 0; 0, 0] := by
  have hdiag : twoLevelH 0 = diagonal fun i : Fin 2 ↦ ((![0, (1 : ℝ)] i : ℝ) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoLevelH]
  have hcfc := Matrix.cfc_diagonal_ofReal (𝕜 := ℂ)
    ((Set.Icc (-(1 / 4) : ℝ) (1 / 4)).indicator (1 : ℝ → ℝ)) ![0, (1 : ℝ)]
  rw [Matrix.bandProjector_def, hdiag]
  refine hcfc.trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Set.indicator_apply]

/-- Spectral characteristic equation `lam * (lam - 1) = s ^ 2` for `twoLevelH s`. -/
private theorem mul_sub_one_eq_sq_of_mem_spectrum_twoLevelH {s lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (twoLevelH s)) : lam * (lam - 1) = s ^ 2 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at hlam
  have hval :
      ((lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - twoLevelH s) 0 0 *
          (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - twoLevelH s) 1 1 -
        (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - twoLevelH s) 0 1 *
          (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - twoLevelH s) 1 0) =
      (lam : ℂ) * ((lam : ℂ) - 1) - (s : ℂ) ^ 2 := by
    simp [twoLevelH, Complex.real_smul, sq]
  have hdet := hval.symm.trans hlam
  have hre := congrArg Complex.re hdet
  norm_cast at hre
  linarith

/-- For `|s| ≤ 1 / 4`, the low band of `twoLevelH s` is isolated inside `[-(1 / 4), 1 / 4]` with
spectral gap `1 / 2`. -/
theorem isIsolatedBand_twoLevelH {s : ℝ} (hs : s ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4)) :
    (twoLevelH s).IsIsolatedBand (-(1 / 4)) (1 / 4) (1 / 2) := by
  rw [Matrix.isIsolatedBand_def]
  intro lam hlam
  have hquad := mul_sub_one_eq_sq_of_mem_spectrum_twoLevelH hlam
  have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith [hs.1, hs.2]
  by_cases h1 : lam < -(1 / 4)
  · exfalso; nlinarith
  · by_cases h2 : lam ≤ 1 / 4
    · exact Or.inl ⟨le_of_not_gt h1, h2⟩
    · refine Or.inr (Or.inr ?_)
      by_contra h3
      push Not at h3
      nlinarith

/-- Explicit closed form of the low-band projector of `twoLevelH s` for `s ∈ [-(1 / 4), 1 / 4]`. -/
private theorem bandProjector_twoLevelH_eq {s : ℝ} (hs : s ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4)) :
    let r := Real.sqrt (1 + 4 * s ^ 2)
    (twoLevelH s).bandProjector (-(1 / 4)) (1 / 4) =
      r⁻¹ • (((1 + r) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - twoLevelH s) := by
  dsimp only
  set r := Real.sqrt (1 + 4 * s ^ 2)
  have hpos : 0 < 1 + 4 * s ^ 2 := by positivity
  have hr_sq : r ^ 2 = 1 + 4 * s ^ 2 := Real.sq_sqrt hpos.le
  have hr_ge : 1 ≤ r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hr_lt : r < 3 / 2 := by
    have : 1 + 4 * s ^ 2 < (3 / 2 : ℝ) ^ 2 := by nlinarith [hs.1, hs.2]
    exact (Real.sqrt_lt' (by norm_num)).2 this
  have hr_ne : r ≠ 0 := by linarith
  have hSA : IsSelfAdjoint (twoLevelH s) := (isHermitian_twoLevelH s).isSelfAdjoint
  have hcongr : (twoLevelH s).bandProjector (-(1 / 4)) (1 / 4) =
      cfc (fun x : ℝ ↦ r⁻¹ * ((1 + r) / 2 - x)) (twoLevelH s) := by
    rw [Matrix.bandProjector_def]
    refine cfc_congr (R := ℝ) fun lam hlam ↦ ?_
    have hquad := mul_sub_one_eq_sq_of_mem_spectrum_twoLevelH hlam
    have hfac : (lam - (1 - r) / 2) * (lam - (1 + r) / 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 hfac with hlow | hhigh
    · have hlam_eq : lam = (1 - r) / 2 := by linarith
      have hmem : lam ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, hlam_eq]
      field_simp [hr_ne]; ring
    · have hlam_eq : lam = (1 + r) / 2 := by linarith
      have hnot : lam ∉ Set.Icc (-(1 / 4) : ℝ) (1 / 4) := fun h ↦ by linarith [h.2]
      rw [Set.indicator_of_notMem hnot, hlam_eq]
      ring
  rw [hcongr, cfc_const_mul r⁻¹ (fun x : ℝ ↦ (1 + r) / 2 - x) (twoLevelH s)
      ((twoLevelH s).finite_real_spectrum.continuousOn _),
    cfc_sub (fun _ : ℝ ↦ (1 + r) / 2) (fun x : ℝ ↦ x) (twoLevelH s)
      ((twoLevelH s).finite_real_spectrum.continuousOn _)
      ((twoLevelH s).finite_real_spectrum.continuousOn _),
    cfc_const ((1 + r) / 2) (twoLevelH s) hSA,
    cfc_id' ℝ (twoLevelH s) hSA,
    Algebra.algebraMap_eq_smul_one]

/-- At `s = 0`, the commutator `[A, P₀]` for `P₀ = (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)`
equals `!![0, -1; -1, 0]`. -/
theorem commutator_generator_bandProjector_twoLevel_zero :
    let P₀ := (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)
    let A := generator (1 / 2) (twoLevelH 0) twoLevelH'
    A * P₀ - P₀ * A = !![0, -1; -1, 0] := by
  dsimp only
  rw [bandProjector_twoLevelH_zero, generator_twoLevel_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- At `s = 0`, the low-band projector `s ↦ (twoLevelH s).bandProjector (-(1 / 4)) (1 / 4)` has
derivative `!![0, -1; -1, 0]`, computed directly from the closed-form `2 × 2` projector without
invoking the general commutator identity, and confirming agreement with `[A, P₀]`. -/
theorem hasDerivAt_bandProjector_twoLevelH_zero :
    HasDerivAt (fun s ↦ (twoLevelH s).bandProjector (-(1 / 4)) (1 / 4)) !![0, -1; -1, 0] 0 := by
  let r : ℝ → ℝ := fun s ↦ Real.sqrt (1 + 4 * s ^ 2)
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + 4 * s ^ 2) 0 0 := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using (hsq.const_mul (4 : ℝ)).const_add (1 : ℝ)
  have hr : HasDerivAt r 0 0 := by
    simpa using hinner.sqrt (by norm_num : (1 + 4 * (0 : ℝ) ^ 2) ≠ 0)
  have hr0 : r 0 = 1 := by simp [r]
  have hrinv : HasDerivAt (fun s : ℝ ↦ (r s)⁻¹) 0 0 :=
    (hr.inv (by rw [hr0]; norm_num)).congr_deriv (by simp)
  have hcoef : HasDerivAt (fun s : ℝ ↦ (1 + r s) / 2) 0 0 := by
    simpa using (hr.const_add (1 : ℝ)).div_const (2 : ℝ)
  have hclosed : HasDerivAt
      (fun s ↦ (r s)⁻¹ • (((1 + r s) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - twoLevelH s))
      !![0, -1; -1, 0] 0 := by
    refine Matrix.hasDerivAt_iff_entries.2 fun i j ↦ ?_
    have hentry := (Matrix.hasDerivAt_iff_entries.1 (hasDerivAt_twoLevelH 0)) i j
    have hdiag := (hcoef.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).sub hentry
    have hprod := hrinv.smul hdiag
    have hgoal : (fun s : ℝ ↦
        ((r s)⁻¹ • (((1 + r s) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - twoLevelH s)) i j) =
        fun s : ℝ ↦ (r s)⁻¹ • (((1 + r s) / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) -
          twoLevelH s i j) := by
      ext s; simp [Matrix.smul_apply, Matrix.sub_apply]
    rw [hgoal]
    refine hprod.congr_deriv ?_
    rw [hr0]
    fin_cases i <;> fin_cases j <;> simp [twoLevelH']
  refine hclosed.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)]
    with s hs
  exact bandProjector_twoLevelH_eq hs

/-- For the two-level test model at `s = 0`, `D = i • A` is Hermitian, and `[i • D, P₀]` for
`P₀ = (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)` has the opposite sign `!![0, 1; 1, 0]`. -/
theorem commutator_I_smul_D_bandProjector_twoLevel_zero :
    let P₀ := (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)
    let D := Complex.I • generator (1 / 2) (twoLevelH 0) twoLevelH'
    D.IsHermitian ∧ (Complex.I • D) * P₀ - P₀ * (Complex.I • D) = !![0, 1; 1, 0] := by
  dsimp only
  rw [bandProjector_twoLevelH_zero, generator_twoLevel_zero]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

end TwoLevelCheck

end TauCeti.QuantumSpin.SpectralFlow
