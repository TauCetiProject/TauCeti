/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.SpectralFlow.Filter
public import TauCeti.Analysis.Matrix.Eigenvalues.IsolatedBand
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.CStarAlgebra.Action.Inner
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.MeasureTheory.Integral.Bochner.Star

/-!
# Exact finite-volume spectral flow and band transport

In any unital C⋆-algebra `A`, this file constructs:

* the Bochner-integral generator
  `generator γ h h' = ∫ t, filter γ t • (exp (i t h) * h' * exp (-i t h))`,
  proved skew-adjoint when `h` and `h'` are self-adjoint (`generator_mem_skewAdjoint`, from the
  general adjoint identity `star_generator`), together with its self-adjoint counterpart
  `hermitianGenerator γ h h' = -i • generator γ h h'` (`isSelfAdjoint_hermitianGenerator`, with
  `generator = i • hermitianGenerator`), linearity in `h'`, norm bound, continuity, and unitary
  equivariance (without requiring `0 < γ` or self-adjointness);
* the clamped generator `clampedGenerator γ h h'`, the ordered flow `unitaryFlow γ h h'` solving
  `U' = A U`, `U 0 = 1` on `[0, 1]` via `TauCeti.dysonSeriesLeft`, and the two-parameter
  propagator `propagator γ h h' s t = U s * star (U t)`, with ODE and uniqueness theorems for both
  `unitaryFlow` and `propagator` (`hasDerivAt_unitaryFlow`, `eq_unitaryFlow_of_hasDerivWithinAt`,
  `hasDerivAt_propagator`, `eq_propagator_of_hasDerivWithinAt`), unitarity
  (`unitaryFlow_mem_unitary`, `propagator_mem_unitary`), composition (`propagator_mul_propagator`),
  and Dyson-shift representation (`propagator_add_eq_dysonSeriesLeft`).

Specializing to finite-dimensional complex matrices `Matrix n n ℂ` (equipped with the scoped `ℓ²`
operator-norm `CStarAlgebra` structure), for a path `s ↦ H s` of Hermitian matrices on a set
`S ⊆ ℝ` with a uniform spectral margin `γ > 0` separating the out-of-band points of
`spectrum ℝ (H s)` from the continuously moving window `[a s, b s]` (`Matrix.IsIsolatedBand`: every
eigenvalue lies in `[a s, b s]`, is `≤ a s - γ`, or is `≥ b s + γ`), this file proves:

* the exact eigenbasis matrix-element formula (for arbitrary `γ : ℝ`) and the commutator identity
  `P' = [A, P]` (`hasDerivWithinAt_bandProjector_eq_commutator`, assuming continuity of `a` and `b`
  within `S` at `s₀`, Hermiticity and window separation `γ > 0` on `S`, and
  `HasDerivWithinAt H H' S s₀`);
* exact band transport `U(s₁, s₀) * P s₀ * U(s₁, s₀)ᴴ = P s₁`
  (`propagator_mul_bandProjector_mul_star` and its `s₀ = 0` case
  `unitaryFlow_mul_bandProjector_zero_mul_star`), via the general skew-adjoint conjugation
  transport lemma `TauCeti.mul_star_mul_mul_star_eq_of_hasDerivWithinAt`.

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
open scoped Topology

namespace TauCeti.QuantumSpin.SpectralFlow

/-! ### The skew-adjoint generator and its self-adjoint counterpart in a C⋆-algebra -/

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- The Bochner-integral spectral-flow generator
`∫ t, filter γ t • (exp (i t h) * h' * exp (-i t h))` in a unital C⋆-algebra `A`. When `h` and `h'`
are self-adjoint, this element is skew-adjoint (`generator_mem_skewAdjoint`). -/
def generator (γ : ℝ) (h h' : A) : A :=
  ∫ t : ℝ, filter γ t •
    (NormedSpace.exp ((Complex.I * (t : ℂ)) • h) * h' *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • h))

/-- The counterpart `G = -i • A` of `generator γ h h'`, satisfying `A = i • G` and
`U' = i • G * U`. When `h` and `h'` are self-adjoint, `G` is self-adjoint
(`isSelfAdjoint_hermitianGenerator`). -/
def hermitianGenerator (γ : ℝ) (h h' : A) : A :=
  -Complex.I • generator γ h h'

theorem generator_def (γ : ℝ) (h h' : A) :
    generator γ h h' =
      ∫ t : ℝ, filter γ t •
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • h) * h' *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • h)) :=
  (rfl)

theorem hermitianGenerator_def (γ : ℝ) (h h' : A) :
    hermitianGenerator γ h h' = -Complex.I • generator γ h h' :=
  (rfl)

@[simp]
theorem I_smul_hermitianGenerator (γ : ℝ) (h h' : A) :
    Complex.I • hermitianGenerator γ h h' = generator γ h h' := by
  simp [hermitianGenerator, smul_smul]

/-- Integrability of the Bochner integrand defining `generator γ h h'` for arbitrary `γ : ℝ` and
self-adjoint `h`. -/
theorem integrable_generator_integrand (γ : ℝ) {h : A}
    (hh : IsSelfAdjoint h) (h' : A) :
    Integrable fun t : ℝ ↦ filter γ t •
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • h) * h' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • h)) := by
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp ((Complex.I * (t : ℂ)) • h) * h' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • h) :=
    (TauCeti.differentiable_exp_smul_mul_mul_exp_neg_smul h h').continuous.comp
      Complex.continuous_ofReal
  refine ((integrable_filter γ).norm.mul_const ‖h'‖).mono'
    ((aestronglyMeasurable_filter γ).smul hcont.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, hh.norm_exp_mul_mul_exp_neg t h']

/-- The generator vanishes on the zero perturbation `h' = 0`. -/
@[simp]
theorem generator_zero (γ : ℝ) (h : A) : generator γ h 0 = 0 := by
  simp [generator_def]

/-- The generator is complex-homogeneous in the perturbation `h'`. -/
theorem generator_smul (γ : ℝ) (h : A) (c : ℂ) (h' : A) :
    generator γ h (c • h') = c • generator γ h h' := by
  rw [generator_def, generator_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [smul_comm c (filter γ t)]

/-- For arbitrary `γ : ℝ` and self-adjoint `h`, the generator is additive in the perturbation
`h'`. -/
theorem generator_add (γ : ℝ) {h : A} (hh : IsSelfAdjoint h) (h₁' h₂' : A) :
    generator γ h (h₁' + h₂') = generator γ h h₁' + generator γ h h₂' := by
  rw [generator_def, generator_def, generator_def,
    ← integral_add (integrable_generator_integrand γ hh h₁')
      (integrable_generator_integrand γ hh h₂')]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [mul_add, add_mul, smul_add]

/-- For arbitrary `γ : ℝ` and self-adjoint `h`, the generator commutes with finite sums in the
perturbation. -/
theorem generator_sum {ι : Type*} (γ : ℝ) {h : A} (hh : IsSelfAdjoint h)
    (s : Finset ι) (f : ι → A) :
    generator γ h (∑ i ∈ s, f i) = ∑ i ∈ s, generator γ h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, generator_add γ hh, ih]

/-- Norm bound on `generator γ h h'` in terms of the `L¹` norm of `filter γ` and `‖h'‖`, assuming
`h` is self-adjoint. -/
theorem norm_generator_le (γ : ℝ) {h : A} (hh : IsSelfAdjoint h) (h' : A) :
    ‖generator γ h h'‖ ≤ (∫ t : ℝ, ‖filter γ t‖) * ‖h'‖ := by
  rw [generator_def, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [norm_smul, hh.norm_exp_mul_mul_exp_neg t h']

/-- General adjoint identity for `generator`: `star (generator γ h k) = -generator γ (star h)
(star k)`. -/
@[simp]
theorem star_generator (γ : ℝ) (h k : A) :
    star (generator γ h k) = -generator γ (star h) (star k) := by
  rw [generator_def, generator_def, ← MeasureTheory.integral_star, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [NormedSpace.star_exp, mul_assoc, mul_comm]

/-- For self-adjoint `h` and `h'`, `generator γ h h'` is skew-adjoint. -/
theorem generator_mem_skewAdjoint (γ : ℝ) {h h' : A}
    (hh : IsSelfAdjoint h) (hh' : IsSelfAdjoint h') :
    generator γ h h' ∈ skewAdjoint A := by
  rw [skewAdjoint.mem_iff, star_generator, hh.star_eq, hh'.star_eq]

/-- For self-adjoint `h` and `h'`, `hermitianGenerator γ h h' = -i • generator γ h h'` is
self-adjoint. -/
theorem isSelfAdjoint_hermitianGenerator (γ : ℝ) {h h' : A}
    (hh : IsSelfAdjoint h) (hh' : IsSelfAdjoint h') :
    IsSelfAdjoint (hermitianGenerator γ h h') := by
  rw [IsSelfAdjoint, hermitianGenerator_def, star_smul,
    skewAdjoint.mem_iff.1 (generator_mem_skewAdjoint γ hh hh')]
  simp

/-- Continuity of `(h, h') ↦ generator γ h h'` on pairs with self-adjoint first component for
arbitrary `γ : ℝ`. -/
private theorem continuousOn_generator_pair (γ : ℝ) :
    ContinuousOn (fun p : A × A ↦ generator γ p.1 p.2)
      {p : A × A | IsSelfAdjoint p.1} := by
  let S : Set (A × A) := {p | IsSelfAdjoint p.1}
  intro p₀ _
  have hfst : ContinuousWithinAt (fun p : A × A ↦ p.1) S p₀ := continuousWithinAt_fst
  have hsnd : ContinuousWithinAt (fun p : A × A ↦ p.2) S p₀ := continuousWithinAt_snd
  have hh'_ev : ∀ᶠ p : A × A in 𝓝[S] p₀, ‖p.2‖ ≤ ‖p₀.2‖ + 1 :=
    hsnd.norm.tendsto.eventually (Iic_mem_nhds (lt_add_one ‖p₀.2‖))
  have htend : Tendsto (fun p : A × A ↦ generator γ p.1 p.2)
      (𝓝[S] p₀) (𝓝 (generator γ p₀.1 p₀.2)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ ‖filter γ t‖ * (‖p₀.2‖ + 1)) ?_ ?_
      ((integrable_filter γ).norm.mul_const (‖p₀.2‖ + 1)) (.of_forall fun t ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (integrable_generator_integrand γ hp p.2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, hh'_ev] with p hp hbd
      exact .of_forall fun t ↦ by
        rw [norm_smul, hp.norm_exp_mul_mul_exp_neg t p.2]
        exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    · let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      have hexp : Tendsto
          (fun p : A × A ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • p.1))
          (𝓝[S] p₀) (𝓝 (NormedSpace.exp ((Complex.I * (t : ℂ)) • p₀.1))) :=
        NormedSpace.exp_continuous.continuousAt.tendsto.comp
          (hfst.tendsto.const_smul (Complex.I * (t : ℂ)))
      have hexp' : Tendsto
          (fun p : A × A ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)) • p.1))
          (𝓝[S] p₀) (𝓝 (NormedSpace.exp (-(Complex.I * (t : ℂ)) • p₀.1))) :=
        NormedSpace.exp_continuous.continuousAt.tendsto.comp
          (hfst.tendsto.const_smul (-(Complex.I * (t : ℂ))))
      exact ((hexp.mul hsnd.tendsto).mul hexp').const_smul (filter γ t)
  exact htend

/-- Continuity of `s ↦ generator γ (h s) (h' s)` on any subset `K` of a topological space `X`
where `h` and `h'` are continuous on `K` and `h` is self-adjoint on `K`, for arbitrary `γ : ℝ`. -/
theorem continuousOn_generator {X : Type*} [TopologicalSpace X] (γ : ℝ)
    {h h' : X → A} {K : Set X} (hh : ∀ s ∈ K, IsSelfAdjoint (h s))
    (hhcont : ContinuousOn h K) (hh'cont : ContinuousOn h' K) :
    ContinuousOn (fun s ↦ generator γ (h s) (h' s)) K :=
  ContinuousOn.comp
    (g := fun p : A × A ↦ generator γ p.1 p.2)
    (f := fun s ↦ (h s, h' s))
    (continuousOn_generator_pair γ) (hhcont.prodMk hh'cont) fun s hs ↦ hh s hs

/-- Unitary equivariance of `generator`, valid for arbitrary `γ`, `h`, and `h'`. -/
theorem star_mul_generator_mul_of_mem_unitary (γ : ℝ)
    {u : A} (hu : u ∈ unitary A) (h h' : A) :
    star u * generator γ h h' * u = generator γ (star u * h * u) (star u * h' * u) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let u' : unitary A := ⟨u, hu⟩
  let e := Unitary.conjStarAlgAut ℂ A u'
  let L : A →ₗᵢ[ℂ] A :=
    ⟨e.symm.toLinearMap, StarAlgEquiv.norm_map e.symm⟩
  have hLe (x : A) : L x = e.symm x := by
    rw [← LinearIsometry.coe_toLinearMap]
    simp only [L, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv]
  have hL (x : A) : L x = star u * x * u :=
    (hLe x).trans (Unitary.conjStarAlgAut_symm_apply (S := ℂ) u' x)
  have hcont_e : Continuous e.symm := (StarAlgEquiv.isometry e.symm).continuous
  rw [generator_def, generator_def, ← hL, ← L.integral_comp_comm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [hLe, map_smul, map_mul, NormedSpace.map_exp e.symm hcont_e,
    e, u', Unitary.conjStarAlgAut_symm_apply]

/-! ### The ordered-unitary spectral flow and two-parameter propagator in a C⋆-algebra -/

/-- The spectral-flow generator clamped continuously to `[0, 1]`, allowing direct application of
`TauCeti.dysonSeriesLeft`. -/
def clampedGenerator (γ : ℝ) (h h' : ℝ → A) (s : ℝ) : A :=
  generator γ (h (Set.projIcc 0 1 zero_le_one s)) (h' (Set.projIcc 0 1 zero_le_one s))

theorem clampedGenerator_def (γ : ℝ) (h h' : ℝ → A) (s : ℝ) :
    clampedGenerator γ h h' s =
      generator γ (h (Set.projIcc 0 1 zero_le_one s)) (h' (Set.projIcc 0 1 zero_le_one s)) :=
  (rfl)

/-- The exact spectral-flow operator `U_s` solving `U' = A_s U`, `U_0 = 1` on `[0, 1]`, constructed
via `TauCeti.dysonSeriesLeft`. When `h` is self-adjoint on `[0, 1]` and `h`, `h'` are continuous on
`[0, 1]`, `U_s` satisfies the ODE on `[0, 1]` (`hasDerivAt_unitaryFlow`); if `h'` is also
self-adjoint on `[0, 1]`, then `U_s` is unitary (`unitaryFlow_mem_unitary`). -/
def unitaryFlow (γ : ℝ) (h h' : ℝ → A) (s : ℝ) : A :=
  TauCeti.dysonSeriesLeft (clampedGenerator γ h h') s

theorem unitaryFlow_def (γ : ℝ) (h h' : ℝ → A) (s : ℝ) :
    unitaryFlow γ h h' s = TauCeti.dysonSeriesLeft (clampedGenerator γ h h') s :=
  (rfl)

/-- The two-parameter spectral-flow propagator `U(s, t) = U_s * star (U_t)`. For arbitrary `γ : ℝ`,
when `h` and `h'` are self-adjoint and continuous on `[0, 1]`, it is unitary
(`propagator_mem_unitary`), satisfies the ODE (`hasDerivAt_propagator`) with uniqueness
(`eq_propagator_of_hasDerivWithinAt`), and satisfies the composition law
(`propagator_mul_propagator`). -/
def propagator (γ : ℝ) (h h' : ℝ → A) (s t : ℝ) : A :=
  unitaryFlow γ h h' s * star (unitaryFlow γ h h' t)

theorem propagator_def (γ : ℝ) (h h' : ℝ → A) (s t : ℝ) :
    propagator γ h h' s t = unitaryFlow γ h h' s * star (unitaryFlow γ h h' t) :=
  (rfl)

theorem clampedGenerator_of_mem {γ : ℝ} {h h' : ℝ → A} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    clampedGenerator γ h h' s = generator γ (h s) (h' s) := by
  simp [clampedGenerator_def, Set.projIcc_of_mem zero_le_one hs]

theorem continuous_clampedGenerator (γ : ℝ) {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1)) :
    Continuous (clampedGenerator γ h h') := by
  have hc := continuousOn_generator γ hh hhcont hh'cont
  rw [show clampedGenerator γ h h' = (Set.Icc (0 : ℝ) 1).domRestrict
      (fun s ↦ generator γ (h s) (h' s)) ∘ Set.projIcc 0 1 zero_le_one from
    funext (clampedGenerator_def γ h h')]
  exact (continuousOn_iff_continuous_domRestrict.1 hc).comp continuous_projIcc

theorem star_clampedGenerator (γ : ℝ) {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hh' : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h' s)) (s : ℝ) :
    star (clampedGenerator γ h h' s) = -clampedGenerator γ h h' s := by
  rw [clampedGenerator_def]
  exact skewAdjoint.mem_iff.1 (generator_mem_skewAdjoint γ
    (hh _ (Set.projIcc 0 1 zero_le_one s).property)
    (hh' _ (Set.projIcc 0 1 zero_le_one s).property))

@[simp]
theorem unitaryFlow_zero (γ : ℝ) (h h' : ℝ → A) :
    unitaryFlow γ h h' 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- The spectral-flow operator is unitary at every parameter `s` when both `h` and `h'` are
self-adjoint and continuous on `[0, 1]`, for arbitrary `γ : ℝ`. -/
theorem unitaryFlow_mem_unitary (γ : ℝ) {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hh' : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h' s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1)) (s : ℝ) :
    unitaryFlow γ h h' s ∈ unitary A :=
  TauCeti.dysonSeriesLeft_mem_unitary (continuous_clampedGenerator γ hh hhcont hh'cont)
    (star_clampedGenerator γ hh hh') s

/-- The spectral-flow operator satisfies the ODE `U' s = generator γ (h s) (h' s) * U s` for
`s ∈ [0, 1]`, assuming `h` is self-adjoint on `[0, 1]` and both `h` and `h'` are continuous on
`[0, 1]`, for arbitrary `γ : ℝ`. (No self-adjointness of `h'` is required here.) -/
theorem hasDerivAt_unitaryFlow (γ : ℝ) {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (unitaryFlow γ h h') (generator γ (h s) (h' s) * unitaryFlow γ h h' s) s := by
  have hd := TauCeti.hasDerivAt_dysonSeriesLeft
    (continuous_clampedGenerator γ hh hhcont hh'cont) s
  rw [clampedGenerator_of_mem hs] at hd
  exact hd

/-- Uniqueness of the solution to `V' = A V`, `V 0 = 1` on `[0, 1]`, assuming `h` is self-adjoint
on `[0, 1]` and both `h` and `h'` are continuous on `[0, 1]`, for arbitrary `γ : ℝ`. -/
theorem eq_unitaryFlow_of_hasDerivWithinAt (γ : ℝ) {h h' V : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1))
    (hV0 : V 0 = 1)
    (hVd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt V (generator γ (h s) (h' s) * V s) (Set.Icc 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    V s = unitaryFlow γ h h' s := by
  let M : ℝ → A →L[ℝ] A :=
    fun t ↦ ContinuousLinearMap.mul ℝ A (generator γ (h t) (h' t))
  have hMcont : ContinuousOn M (Set.Icc 0 1) :=
    (ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn
      (continuousOn_generator γ hh hhcont hh'cont)
  exact (convex_Icc (0 : ℝ) 1).eqOn_of_hasDerivWithinAt_clm_apply hMcont hVd
    (fun t ht ↦ (hasDerivAt_unitaryFlow γ hh hhcont hh'cont ht).hasDerivWithinAt)
    (Set.left_mem_Icc.2 zero_le_one) (by simp [hV0]) hs

/-! ### Two-parameter propagator and path composition -/

/-- The diagonal propagator `U(s, s)` equals `1` when both `h` and `h'` are self-adjoint and
continuous on `[0, 1]`, for arbitrary `γ : ℝ`. -/
@[simp]
theorem propagator_self (γ : ℝ) {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hh' : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h' s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1)) (s : ℝ) :
    propagator γ h h' s s = 1 :=
  Unitary.mul_star_self_of_mem (unitaryFlow_mem_unitary γ hh hh' hhcont hh'cont s)

@[simp]
theorem propagator_zero (γ : ℝ) (h h' : ℝ → A) (s : ℝ) :
    propagator γ h h' s 0 = unitaryFlow γ h h' s := by
  simp [propagator_def]

@[simp]
theorem propagator_zero_left (γ : ℝ) (h h' : ℝ → A) (t : ℝ) :
    propagator γ h h' 0 t = star (unitaryFlow γ h h' t) := by
  simp [propagator_def]

@[simp]
theorem star_propagator (γ : ℝ) (h h' : ℝ → A) (s t : ℝ) :
    star (propagator γ h h' s t) = propagator γ h h' t s := by
  simp [propagator_def, star_mul]

/-- The two-parameter propagator `U(s, t)` is unitary for all `s, t : ℝ` when both `h` and `h'`
are self-adjoint and continuous on `[0, 1]`, for arbitrary `γ : ℝ`. -/
theorem propagator_mem_unitary (γ : ℝ) {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hh' : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h' s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1)) (s t : ℝ) :
    propagator γ h h' s t ∈ unitary A :=
  mul_mem (unitaryFlow_mem_unitary γ hh hh' hhcont hh'cont s)
    (Unitary.star_mem (unitaryFlow_mem_unitary γ hh hh' hhcont hh'cont t))

/-- For `s ∈ [0, 1]` and any base point `s₀ : ℝ`, `s ↦ propagator γ h h' s s₀` solves
`U' = generator γ (h s) (h' s) * U`, assuming `h` is self-adjoint on `[0, 1]` and both `h` and `h'`
are continuous on `[0, 1]`. -/
theorem hasDerivAt_propagator (γ : ℝ) {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ propagator γ h h' s s₀)
      (generator γ (h s) (h' s) * propagator γ h h' s s₀) s :=
  ((hasDerivAt_unitaryFlow γ hh hhcont hh'cont hs).mul_const
    (star (unitaryFlow γ h h' s₀))).congr_deriv (mul_assoc _ _ _)

/-- Uniqueness of the solution to `V' = A V`, `V s₀ = 1` on `[0, 1]` for `s₀ ∈ [0, 1]`, assuming
`h` and `h'` are self-adjoint and continuous on `[0, 1]`. -/
theorem eq_propagator_of_hasDerivWithinAt (γ : ℝ) {h h' V : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hh' : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h' s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hVs₀ : V s₀ = 1)
    (hVd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt V (generator γ (h s) (h' s) * V s) (Set.Icc 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    V s = propagator γ h h' s s₀ := by
  let M : ℝ → A →L[ℝ] A :=
    fun t ↦ ContinuousLinearMap.mul ℝ A (generator γ (h t) (h' t))
  have hMcont : ContinuousOn M (Set.Icc 0 1) :=
    (ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn
      (continuousOn_generator γ hh hhcont hh'cont)
  exact (convex_Icc (0 : ℝ) 1).eqOn_of_hasDerivWithinAt_clm_apply hMcont hVd
    (fun t ht ↦ (hasDerivAt_propagator γ hh hhcont hh'cont ht s₀).hasDerivWithinAt)
    hs₀ (by rw [hVs₀, propagator_self γ hh hh' hhcont hh'cont s₀]) hs

/-- Path composition for the two-parameter spectral-flow propagator:
`U(s₂, s₁) * U(s₁, s₀) = U(s₂, s₀)`, when both `h` and `h'` are self-adjoint and continuous on
`[0, 1]`, for arbitrary `γ : ℝ`. -/
theorem propagator_mul_propagator (γ : ℝ) {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hh' : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h' s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1))
    (s₂ s₁ s₀ : ℝ) :
    propagator γ h h' s₂ s₁ * propagator γ h h' s₁ s₀ = propagator γ h h' s₂ s₀ := by
  have hU1 := Unitary.star_mul_self_of_mem (unitaryFlow_mem_unitary γ hh hh' hhcont hh'cont s₁)
  simp only [propagator_def]
  calc unitaryFlow γ h h' s₂ * star (unitaryFlow γ h h' s₁) *
        (unitaryFlow γ h h' s₁ * star (unitaryFlow γ h h' s₀))
      = unitaryFlow γ h h' s₂ * (star (unitaryFlow γ h h' s₁) * unitaryFlow γ h h' s₁) *
          star (unitaryFlow γ h h' s₀) := by simp only [mul_assoc]
    _ = unitaryFlow γ h h' s₂ * star (unitaryFlow γ h h' s₀) := by rw [hU1, mul_one]

/-- The propagator from `s₀` to `s₀ + t` equals the left Dyson series of the shifted clamped
generator when both `h` and `h'` are self-adjoint and continuous on `[0, 1]`, for arbitrary
`γ : ℝ`. -/
theorem propagator_add_eq_dysonSeriesLeft (γ : ℝ)
    {h h' : ℝ → A}
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h s))
    (hh' : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (h' s))
    (hhcont : ContinuousOn h (Set.Icc 0 1)) (hh'cont : ContinuousOn h' (Set.Icc 0 1))
    (s₀ t : ℝ) :
    propagator γ h h' (s₀ + t) s₀ =
      TauCeti.dysonSeriesLeft (fun u ↦ clampedGenerator γ h h' (s₀ + u)) t := by
  have hcA := continuous_clampedGenerator γ hh hhcont hh'cont
  rw [propagator_def, unitaryFlow_def, unitaryFlow_def, TauCeti.star_dysonSeriesLeft hcA,
    show (fun s ↦ star (clampedGenerator γ h h' s)) = -clampedGenerator γ h h' from
      funext (star_clampedGenerator γ hh hh'),
    TauCeti.dysonSeriesLeft_comp_const_add hcA s₀ t]

end CStar

/-! ### Matrix eigenbasis formulas and exact band transport -/

open scoped Matrix.Norms.L2Operator

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For arbitrary `γ : ℝ` and a real diagonal matrix `diagonal (ofReal ∘ d)`, entry `(j, k)` of
`generator γ (diagonal (ofReal ∘ d)) H'` is `physFourier (filter γ) (d j - d k) * H' j k`. -/
theorem generator_diagonal_apply (γ : ℝ) (d : n → ℝ) (H' : Matrix n n ℂ) (j k : n) :
    generator γ (diagonal (Complex.ofReal ∘ d)) H' j k =
      TauCeti.physFourier (filter γ) (d j - d k) * H' j k := by
  let D : Matrix n n ℂ := diagonal (Complex.ofReal ∘ d)
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  have hint := integrable_generator_integrand γ hD.isSelfAdjoint H'
  rw [generator_def, MeasureTheory.integral_matrix_apply hint j k,
    TauCeti.physFourier_def, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [D, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Matrix.smul_apply, smul_eq_mul, mul_assoc, diagonal_mul, mul_diagonal,
    Pi.coe_exp, Pi.smul_apply, Function.comp_apply, ← Complex.exp_eq_exp_ℂ]
  have he : Complex.exp (Complex.I * (t : ℂ) * (d j : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ)) * (d k : ℂ)) =
      Complex.exp (Complex.I * (((d j - d k) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [neg_mul] at he ⊢
  rw [← he]
  ac_rfl

/-- **Exact eigenbasis matrix-element formula for the generator.** For arbitrary `γ : ℝ` and a
Hermitian matrix `H` with eigenbasis `U` and eigenvalues `λ`, entry `(j, k)` of
`Uᴴ * generator γ H H' * U` is `physFourier (filter γ) (λ j - λ k) * (Uᴴ * H' * U) j k`. -/
theorem star_eigenvectorUnitary_mul_generator_mul_eigenvectorUnitary_apply
    (γ : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ) (j k : n) :
    (star (hH.eigenvectorUnitary : Matrix n n ℂ) * generator γ H H' *
      (hH.eigenvectorUnitary : Matrix n n ℂ)) j k =
      TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) j k := by
  rw [star_mul_generator_mul_of_mem_unitary γ hH.eigenvectorUnitary.property H H',
    hH.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  exact generator_diagonal_apply γ hH.eigenvalues _ j k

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
window separation `γ`, `[generator γ H H', P]` equals the algebraic Daleckii–Krein expression
`U (L ⊙ (Uᴴ H' U)) Uᴴ` for the widened indicator `(Set.Icc (a - γ / 2) (b + γ / 2)).indicator 1`.
Along a Hermitian curve on `S ⊆ ℝ` with uniform window separation `γ > 0`, moving window endpoints
continuous within `S` at `s₀ ∈ S`, and derivative `H'` within `S` at `s₀`, this equals the
derivative of the band projector within `S` at `s₀` by
`hasDerivWithinAt_bandProjector_eq_commutator`. -/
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
  apply EquivLike.injective e.symm
  rw [← Unitary.conjStarAlgAut_apply (S := ℂ) hH.eigenvectorUnitary,
    StarAlgEquiv.symm_apply_apply, map_sub, map_mul, map_mul]
  simp only [e, Unitary.conjStarAlgAut_symm_apply,
    hH.star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary a b]
  ext j k
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, hadamard_apply,
    star_eigenvectorUnitary_mul_generator_mul_eigenvectorUnitary_apply γ hH H' j k,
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
  have hHsa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (H t) := fun t ht ↦ (hH t ht).isSelfAdjoint
  have hH'sa : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelfAdjoint (H' t) := fun t ht ↦
    (Matrix.isHermitian_of_hasDerivWithinAt
      (uniqueDiffOn_Icc zero_lt_one t ht) hH (hHd t ht)).isSelfAdjoint
  exact TauCeti.mul_star_mul_mul_star_eq_of_hasDerivWithinAt isPreconnected_Icc
    (fun t ht ↦ skewAdjoint.mem_iff.1 (generator_mem_skewAdjoint γ (hHsa t ht) (hH'sa t ht)))
    (fun t ht ↦ (hasDerivAt_unitaryFlow γ hHsa hHcont hH'cont ht).hasDerivWithinAt)
    (fun t ht ↦ hasDerivWithinAt_bandProjector_eq_commutator hγ hH hgap ht
      (hacont t ht) (hbcont t ht) (hHd t ht))
    hs₀ hs₁ (unitaryFlow_mem_unitary γ hHsa hH'sa hHcont hH'cont s₁)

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
  simpa using propagator_mul_bandProjector_mul_star hγ hH hH'cont hHd hacont hbcont hgap
    (Set.left_mem_Icc.2 zero_le_one) hs

end Matrix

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
  rw [generator_diagonal_apply γ ![0, g] twoLevelH' i j]
  fin_cases i <;> fin_cases j <;> simp [twoLevelH', hpos, hneg]

/-- At `s = 0` with gap parameter `γ = 1 / 2`, the anti-Hermitian generator for `twoLevelH` is
`!![0, 1; -1, 0]`. -/
theorem generator_twoLevel_zero :
    generator (1 / 2) (twoLevelH 0) twoLevelH' = !![0, 1; -1, 0] := by
  have hdiag : twoLevelH 0 = diagonal (Complex.ofReal ∘ ![0, (1 : ℝ)]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoLevelH]
  rw [hdiag]
  simpa using generator_diagonal_twoLevel (γ := 1 / 2) (g := 1) (by norm_num) (by norm_num)

/-- Spectral characteristic equation `lam * (lam - 1) = s ^ 2` for `twoLevelH s`. -/
private theorem mul_sub_one_eq_sq_of_mem_spectrum_twoLevelH {s lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (twoLevelH s)) : lam * (lam - 1) = s ^ 2 := by
  rw [← spectrum.algebraMap_mem_iff ℂ, Matrix.mem_spectrum_iff_fin_two] at hlam
  have htr : (twoLevelH s).trace = 1 := by simp [Matrix.trace_fin_two, twoLevelH]
  have hdet : (twoLevelH s).det = -((s : ℂ) ^ 2) := by
    simp [Matrix.det_fin_two, twoLevelH, sq]
  have hC : (lam : ℂ) ^ 2 - (lam : ℂ) - (s : ℂ) ^ 2 = 0 := by
    simpa [htr, hdet, sub_eq_add_neg] using hlam
  have hre := congrArg Complex.re hC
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

/-- At `s = 0`, the low-band projector of `twoLevelH 0` for the window `[-(1 / 4), 1 / 4]` is
`!![1, 0; 0, 0]`. -/
theorem bandProjector_twoLevelH_zero :
    (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4) = !![1, 0; 0, 0] := by
  rw [bandProjector_twoLevelH_eq (by constructor <;> norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [twoLevelH]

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
derivative `!![0, -1; -1, 0]`, matching `commutator_generator_bandProjector_twoLevel_zero`. -/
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
    refine (hrinv.smul ((hcoef.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).sub
      (hasDerivAt_twoLevelH 0))).congr_deriv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hr0, twoLevelH']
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
