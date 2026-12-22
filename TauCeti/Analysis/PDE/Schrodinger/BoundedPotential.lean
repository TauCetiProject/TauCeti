/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Schrödinger operators with bounded potentials

Let `E` be a finite-dimensional real inner product space, `F` a complex Hilbert space and
`V : E → ℝ` a potential. The Schrödinger operator `H_V = -Δ + V` on `L²(E; F)` is the sum of the
free Hamiltonian `-Δ` (`TauCeti.freeHamiltonian` at mass `1/2`) and of multiplication by `V`, each
on its maximal domain. When `V` is essentially bounded, multiplication by `V` is a bounded
self-adjoint operator, so `H_V` has the domain and the cores of `-Δ`.

## Main definitions

* `TauCeti.schrodingerOperator`: the operator `-Δ + V` on `dom (-Δ) ∩ dom V`.

## Main results

For an essentially bounded real potential `V`:

* `TauCeti.mem_domain_schrodingerOperator_iff_memSobolev`: the domain is `H²(E; F)`.
* `TauCeti.isSelfAdjoint_schrodingerOperator`: `H_V` is self-adjoint.
* `TauCeti.hasCore_schrodingerOperator_testFunction` and
  `TauCeti.hasCore_schrodingerOperator_schwartzMap`: test functions and Schwartz functions form
  cores, so that `-Δ + V` is essentially self-adjoint on each.
* `TauCeti.essInf_mul_norm_sq_le_re_inner_schrodingerOperator`: `H_V ≥ ess inf V`.
* `TauCeti.realSpectrum_schrodingerOperator_subset`: `σ(H_V) ⊆ [ess inf V, ∞)`.
* `TauCeti.spectrum_schrodingerOperator_const`: for a constant potential `c` the spectrum is
  `[c, ∞)`, so the lower bound is attained.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 6.4 and Section 7.2.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal FourierTransform SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {V : E → ℝ}

variable (F) in
/-- **The Schrödinger operator** `H_V = -Δ + V` on `L²(E; F)`: the sum of the free Hamiltonian
`-Δ` and of multiplication by `V`, on the intersection of `H²(E; F)` with the maximal domain of
multiplication by `V`. For essentially bounded `V` the domain is `H²(E; F)`. For an unbounded `V`
this operator need not be closed. -/
def schrodingerOperator (V : E → ℝ) :
    Lp F 2 (volume : Measure E) →ₗ.[ℂ] Lp F 2 (volume : Measure E) :=
  freeHamiltonian F (1 / 2) + Lp.maximalMultiplication 2 volume fun x ↦ (V x : ℂ)

theorem schrodingerOperator_def (V : E → ℝ) :
    schrodingerOperator F V =
      freeHamiltonian F (1 / 2) + Lp.maximalMultiplication 2 volume fun x ↦ (V x : ℂ) :=
  (rfl)

/-- Without a potential the Schrödinger operator is the free Hamiltonian. -/
@[simp]
theorem schrodingerOperator_zero :
    schrodingerOperator F (0 : E → ℝ) = freeHamiltonian F (1 / 2) := by
  have h : (fun x : E ↦ (((0 : E → ℝ) x : ℝ) : ℂ)) = 0 := by ext; simp
  rw [schrodingerOperator_def, h, Lp.maximalMultiplication_zero, add_zero]

/-- The Schrödinger operator only depends on the class of the potential. -/
theorem schrodingerOperator_congr_ae {W : E → ℝ} (h : V =ᵐ[volume] W) :
    schrodingerOperator F V = schrodingerOperator F W := by
  rw [schrodingerOperator_def, schrodingerOperator_def, Lp.maximalMultiplication_congr_ae
    (h.mono fun x hx ↦ by simp only [hx] : (fun x ↦ (V x : ℂ)) =ᵐ[volume] fun x ↦ (W x : ℂ))]

/-! ### Bounded potentials as bounded perturbations -/

/-- For an essentially bounded potential, `H_V` is the perturbation of the free Hamiltonian by the
bounded operator of multiplication by `V`. -/
theorem schrodingerOperator_eq_vadd (hV : MemLp (fun x ↦ (V x : ℂ)) ∞ volume) :
    schrodingerOperator F V =
      (Lp.multiplicationOperator (E := F) (p := 2) (hV.toLp _)).toLinearMap +ᵥ
        freeHamiltonian F (1 / 2) := by
  rw [schrodingerOperator_def, LinearPMap.vadd_eq_add_toPMap_top,
    ← Lp.maximalMultiplication_coeFn_eq_multiplicationOperator,
    Lp.maximalMultiplication_congr_ae hV.coeFn_toLp]

/-- Multiplication by an essentially bounded real potential is self-adjoint. -/
private theorem isSelfAdjoint_multiplicationOperator (hV : MemLp (fun x ↦ (V x : ℂ)) ∞ volume) :
    IsSelfAdjoint (Lp.multiplicationOperator (E := F) (p := 2) (hV.toLp _)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', Lp.adjoint_multiplicationOperator]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (hV.toLp _), hV.coeFn_toLp] with x hx hx'
  rw [hx, Pi.star_apply, hx']
  exact Complex.conj_ofReal _

/-- **The domain of `-Δ + V`** for an essentially bounded potential is that of `-Δ`. -/
theorem domain_schrodingerOperator (hV : MemLp V ∞ volume) :
    (schrodingerOperator F V).domain = (freeHamiltonian F (1 / 2)).domain := by
  rw [schrodingerOperator_eq_vadd (V := V) hV.ofReal]
  rfl

/-- **The domain of `-Δ + V` is the Sobolev space `H²`** for an essentially bounded potential. -/
theorem mem_domain_schrodingerOperator_iff_memSobolev (hV : MemLp V ∞ volume)
    {u : Lp F 2 (volume : Measure E)} :
    u ∈ (schrodingerOperator F V).domain ↔ MemSobolev 2 2 (u : 𝓢'(E, F)) := by
  rw [domain_schrodingerOperator hV, mem_domain_freeHamiltonian_iff_memSobolev (by norm_num)]

/-- **Bounded potentials give self-adjoint Schrödinger operators.** -/
theorem isSelfAdjoint_schrodingerOperator (hV : MemLp V ∞ volume) :
    IsSelfAdjoint (schrodingerOperator F V) := by
  rw [schrodingerOperator_eq_vadd (V := V) hV.ofReal]
  exact LinearPMap.isSelfAdjoint_perturb_bounded (isSelfAdjoint_freeHamiltonian _)
    (isSelfAdjoint_multiplicationOperator (V := V) hV.ofReal)

/-- A core of the free Hamiltonian is a core of `-Δ + V` for an essentially bounded potential. -/
theorem hasCore_schrodingerOperator (hV : MemLp V ∞ volume)
    {S : Submodule ℂ (Lp F 2 (volume : Measure E))} (hS : (freeHamiltonian F (1 / 2)).HasCore S) :
    (schrodingerOperator F V).HasCore S := by
  rw [schrodingerOperator_eq_vadd (V := V) hV.ofReal]
  exact (isSelfAdjoint_freeHamiltonian _).hasCore_perturb_bounded
    (isSelfAdjoint_multiplicationOperator (V := V) hV.ofReal) hS

/-- **Test functions form a core for `-Δ + V`** when `V` is essentially bounded. -/
theorem hasCore_schrodingerOperator_testFunction (hV : MemLp V ∞ volume) :
    (schrodingerOperator F V).HasCore
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_schrodingerOperator hV (hasCore_freeHamiltonian_testFunction (by norm_num))

/-- **Schwartz functions form a core for `-Δ + V`** when `V` is essentially bounded. -/
theorem hasCore_schrodingerOperator_schwartzMap (hV : MemLp V ∞ volume) :
    (schrodingerOperator F V).HasCore
      (LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_schrodingerOperator hV (hasCore_freeHamiltonian_schwartzMap (by norm_num))

/-! ### The lower bound -/

/-- **A lower bound of the potential is a lower bound of the operator**: if `γ ≤ V` almost
everywhere, then `γ ‖u‖² ≤ re ⟪H_V u, u⟫` on the domain. The potential need not be bounded above. -/
theorem mul_norm_sq_le_re_inner_schrodingerOperator {γ : ℝ} (hγ : ∀ᵐ x ∂volume, γ ≤ V x)
    (u : (schrodingerOperator F V).domain) :
    γ * ‖(u : Lp F 2 (volume : Measure E))‖ ^ 2 ≤
      (⟪schrodingerOperator F V u, (u : Lp F 2 (volume : Measure E))⟫_ℂ).re := by
  obtain ⟨u, hu⟩ := u
  let u₁ : (freeHamiltonian F (1 / 2)).domain := ⟨u, (Submodule.mem_inf.1 hu).1⟩
  let u₂ : (Lp.maximalMultiplication (E := F) 2 volume fun x ↦ (V x : ℂ)).domain :=
    ⟨u, (Submodule.mem_inf.1 hu).2⟩
  have happ : schrodingerOperator F V ⟨u, hu⟩ =
      freeHamiltonian F (1 / 2) u₁ + Lp.maximalMultiplication 2 volume (fun x ↦ (V x : ℂ)) u₂ :=
    rfl
  have h₂ : γ * ‖u‖ ^ 2 ≤
      (⟪Lp.maximalMultiplication 2 volume (fun x ↦ (V x : ℂ)) u₂, u⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, L2.inner_def, ← RCLike.re_to_complex,
      ← integral_re (L2.integrable_inner _ _), ← integral_re (L2.integrable_inner _ _),
      ← integral_const_mul]
    refine integral_mono_ae ((L2.integrable_inner u u).re.const_mul γ)
      (L2.integrable_inner _ _).re ?_
    filter_upwards [hγ, Lp.coeFn_maximalMultiplication u₂] with x hx hux
    rw [hux, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_right hx (inner_self_nonneg (𝕜 := ℂ))
  rw [happ, inner_add_left, Complex.add_re]
  linarith [re_inner_freeHamiltonian_self_nonneg (by norm_num) u₁]

/-- An essentially bounded real function is almost everywhere at least its essential infimum. -/
private theorem essInf_le_ae (hV : MemLp V ∞ volume) : ∀ᵐ x ∂volume, essInf V volume ≤ V x := by
  refine ae_essInf_le ?_
  have hlt : eLpNormEssSup V volume < ∞ :=
    eLpNorm_exponent_top hV.aestronglyMeasurable ▸ hV.eLpNorm_lt_top
  refine isBoundedUnder_of_eventually_ge (a := -(eLpNormEssSup V volume).toReal) ?_
  filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume)] with x hx
  have := ENNReal.toReal_mono hlt.ne hx
  rw [toReal_eNorm] at this
  exact (abs_le.1 this).1

/-- **`-Δ + V ≥ ess inf V`** for an essentially bounded potential. -/
theorem essInf_mul_norm_sq_le_re_inner_schrodingerOperator (hV : MemLp V ∞ volume)
    (u : (schrodingerOperator F V).domain) :
    essInf V volume * ‖(u : Lp F 2 (volume : Measure E))‖ ^ 2 ≤
      (⟪schrodingerOperator F V u, (u : Lp F 2 (volume : Measure E))⟫_ℂ).re :=
  mul_norm_sq_le_re_inner_schrodingerOperator (essInf_le_ae hV) u

/-- **The spectrum of `-Δ + V` lies in `[ess inf V, ∞)`** for an essentially bounded potential. -/
theorem realSpectrum_schrodingerOperator_subset (hV : MemLp V ∞ volume) :
    LinearPMap.realSpectrum (schrodingerOperator F V) ⊆ Ici (essInf V volume) :=
  (isSelfAdjoint_schrodingerOperator hV).realSpectrum_subset_Ici
    (essInf_mul_norm_sq_le_re_inner_schrodingerOperator hV)

/-- The bottom of the spectrum of `-Δ + V` is at least `ess inf V`. -/
theorem essInf_le_spectralBottom_schrodingerOperator [Nontrivial E] [Nontrivial F]
    (hV : MemLp V ∞ volume) :
    essInf V volume ≤ (schrodingerOperator F V).spectralBottom := by
  have : Nontrivial (Lp F 2 (volume : Measure E)) := by
    refine not_subsingleton_iff_nontrivial.1 fun _ ↦ ?_
    have h := (isSelfAdjoint_freeHamiltonian (E := E) (F := F) (1 / 2)).realSpectrum_eq_empty
    rw [realSpectrum_freeHamiltonian (by norm_num)] at h
    exact nonempty_Ici.ne_empty h
  exact ((isSelfAdjoint_schrodingerOperator hV).le_spectralBottom_iff
    ⟨_, realSpectrum_schrodingerOperator_subset hV⟩).2
    (essInf_mul_norm_sq_le_re_inner_schrodingerOperator hV)

/-! ### Constant potentials -/

/-- **A constant potential shifts the spectrum**: `σ(-Δ + c) = [c, ∞)`. In particular the lower
bound `ess inf V` for the spectrum is attained. -/
theorem spectrum_schrodingerOperator_const [Nontrivial E] [Nontrivial F] (c : ℝ) :
    (schrodingerOperator F fun _ : E ↦ c).spectrum = Complex.ofReal '' Ici c := by
  have hop : (schrodingerOperator F fun _ : E ↦ c) =
      (freeHamiltonian F (1 / 2)).subScalar (-(c : ℂ)) := by
    rw [schrodingerOperator_def, Lp.maximalMultiplication_const]
    refine LinearPMap.ext ?_ fun u _ _ ↦ ?_
    · rw [LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq, LinearPMap.subScalar_domain]
    rw [LinearPMap.add_apply, LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add]
    rfl
  ext z
  rw [hop, LinearPMap.mem_spectrum_iff, LinearPMap.mem_continuousResolventSet_subScalar_iff,
    ← LinearPMap.mem_spectrum_iff, spectrum_freeHamiltonian (by norm_num)]
  constructor
  · rintro ⟨t, ht, hz⟩
    refine ⟨t + c, by simpa using ht, ?_⟩
    rw [Complex.ofReal_add, hz]
    ring
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - c, sub_nonneg.2 ht, by push_cast; ring⟩

/-- The bottom of the spectrum of `-Δ + c` is `c`. -/
theorem spectralBottom_schrodingerOperator_const [Nontrivial E] [Nontrivial F] (c : ℝ) :
    (schrodingerOperator F fun _ : E ↦ c).spectralBottom = c := by
  have h : LinearPMap.realSpectrum (schrodingerOperator F fun _ : E ↦ c) = Ici c := by
    ext t
    rw [LinearPMap.mem_realSpectrum_iff, spectrum_schrodingerOperator_const]
    exact Complex.ofReal_injective.mem_set_image
  rw [LinearPMap.spectralBottom_def, h, csInf_Ici]

end TauCeti
