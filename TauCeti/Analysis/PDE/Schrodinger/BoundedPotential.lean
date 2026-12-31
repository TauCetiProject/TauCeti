/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift
import TauCeti.Topology.Perfect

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

For any real potential `V`, `TauCeti.mem_domain_schrodingerOperator_iff` and
`TauCeti.schrodingerOperator_apply` describe the domain and the action of `H_V`,
`TauCeti.coeFn_schrodingerOperator_toLp` and `TauCeti.coeFn_schrodingerOperator_ambientToLp`
compute it on Schwartz functions and on test functions,
`TauCeti.mem_graph_schrodingerOperator_iff_weakLaplacianLp` says that `H_V u = v` means
`Δu = V u - v` in the sense of distributions,
`TauCeti.closure_eq_schrodingerOperator` identifies `H_V` with the closure of `-Δ + V` on smooth
functions of compact support when test functions form a core, and
`TauCeti.mul_norm_sq_le_re_inner_schrodingerOperator` shows that a lower bound `γ ≤ V` gives
`H_V ≥ γ`, so that `H_V ≥ ess inf V` for a potential bounded below almost everywhere
(`TauCeti.essInf_mul_norm_sq_le_re_inner_schrodingerOperator`). For a constant potential `c`,
`H_V` is the free Hamiltonian shifted by `c` (`TauCeti.schrodingerOperator_const`). For an
essentially bounded real potential `V`:

* `TauCeti.mem_domain_schrodingerOperator_iff_memSobolev`: the domain is `H²(E; F)`.
* `TauCeti.isSelfAdjoint_schrodingerOperator`: `H_V` is self-adjoint.
* `TauCeti.hasCore_schrodingerOperator_testFunction` and
  `TauCeti.hasCore_schrodingerOperator_schwartzMap`: test functions and Schwartz functions form
  cores, so that `-Δ + V` is essentially self-adjoint on each.
* `TauCeti.realSpectrum_schrodingerOperator_subset_Ici`: `σ(H_V) ⊆ [ess inf V, ∞)`.
* `TauCeti.spectrum_schrodingerOperator_const`: for a constant potential `c` the spectrum is
  `[c, ∞)`, so the lower bound is attained.
* `TauCeti.essentialSpectrum_schrodingerOperator_const`: this spectrum is essential.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Theorem 6.4 and Section 7.2.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform SchwartzMap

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

/-- The domain of `-Δ + V` consists of the `u` in the domain of `-Δ` with `V u` square
integrable. -/
theorem mem_domain_schrodingerOperator_iff {u : Lp F 2 (volume : Measure E)} :
    u ∈ (schrodingerOperator F V).domain ↔
      u ∈ (freeHamiltonian F (1 / 2)).domain ∧ MemLp (fun x ↦ (V x : ℂ) • u x) 2 volume := by
  rw [schrodingerOperator_def, LinearPMap.add_domain, Submodule.mem_inf,
    Lp.mem_domain_maximalMultiplication]

/-- `H_V u` is the sum of `-Δ u` and of `V u`. -/
theorem schrodingerOperator_apply (u : (schrodingerOperator F V).domain) :
    schrodingerOperator F V u =
      freeHamiltonian F (1 / 2) ⟨u, (mem_domain_schrodingerOperator_iff.1 u.property).1⟩ +
        Lp.maximalMultiplication 2 volume (fun x ↦ (V x : ℂ))
          ⟨u, Lp.mem_domain_maximalMultiplication.2
            (mem_domain_schrodingerOperator_iff.1 u.property).2⟩ :=
  LinearPMap.add_apply _ _ u

/-- **`H_V u = v` means `Δu = V u - v`** in the sense of distributions, for `u`, `v` and `V u - v`
in `L²`. The class `w` of `V u - v` is a variable, so that it can be given by any representative. -/
theorem mem_graph_schrodingerOperator_iff_weakLaplacianLp {u v w : Lp F 2 (volume : Measure E)}
    (hw : w =ᵐ[volume] fun x ↦ (V x : ℂ) • u x - v x) :
    (u, v) ∈ (schrodingerOperator F V).graph ↔ (u, w) ∈ (weakLaplacianLp E F 2).graph := by
  have hH : (u, w) ∈ (weakLaplacianLp E F 2).graph ↔
      (u, -w) ∈ (freeHamiltonian F (1 / 2)).graph := by
    rw [mem_graph_freeHamiltonian_iff_weakLaplacianLp (by norm_num)]
    simp
  have hVu : MemLp (fun x ↦ (V x : ℂ) • u x) 2 volume :=
    ((Lp.memLp w).add (Lp.memLp v)).ae_eq (hw.mono fun x hx ↦ by simp [hx])
  -- Multiplication by `V` sends `u` to `w + v`.
  have hM : Lp.maximalMultiplication 2 volume (fun x ↦ (V x : ℂ))
      ⟨u, Lp.mem_domain_maximalMultiplication.2 hVu⟩ = w + v :=
    Lp.maximalMultiplication_apply_eq_iff.2 <| by
      filter_upwards [hw, Lp.coeFn_add w v] with x hx hx'
      rw [hx', Pi.add_apply, hx, sub_add_cancel]
  rw [hH, LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨_, hu⟩, rfl, h⟩
    refine ⟨⟨_, (mem_domain_schrodingerOperator_iff.1 hu).1⟩, rfl, ?_⟩
    rw [schrodingerOperator_apply, hM] at h
    exact (eq_sub_of_add_eq h).trans (sub_add_cancel_right v w)
  · rintro ⟨⟨_, hu⟩, rfl, h⟩
    refine ⟨⟨_, mem_domain_schrodingerOperator_iff.2 ⟨hu, hVu⟩⟩, rfl, ?_⟩
    rw [schrodingerOperator_apply, hM]
    exact (congrArg (· + (w + v)) h).trans (neg_add_cancel_left w v)

/-- On the class of a Schwartz function `f` in its domain, the operator `-Δ + V` is `-Δf + V f`. -/
theorem coeFn_schrodingerOperator_toLp (f : 𝓢(E, F))
    (hf : f.toLp 2 (volume : Measure E) ∈ (schrodingerOperator F V).domain) :
    schrodingerOperator F V ⟨_, hf⟩ =ᵐ[volume] fun x ↦ -(Δ (f : E → F)) x + (V x : ℂ) • f x := by
  have hdom := mem_domain_schrodingerOperator_iff.1 hf
  have hH : freeHamiltonian F (1 / 2) ⟨f.toLp 2 (volume : Measure E), hdom.1⟩ =
      -(Δ f).toLp 2 volume := by
    rw [freeHamiltonian_toLp, show (-(2 * ((1 / 2 : ℝ) : ℂ)))⁻¹ = -1 by push_cast; norm_num,
      neg_one_smul]
  rw [schrodingerOperator_apply, hH]
  filter_upwards [Lp.coeFn_add (-(Δ f).toLp 2 (volume : Measure E))
      (Lp.maximalMultiplication 2 volume (fun x ↦ (V x : ℂ))
        ⟨_, Lp.mem_domain_maximalMultiplication.2 hdom.2⟩),
    Lp.coeFn_neg ((Δ f).toLp 2 (volume : Measure E)), (Δ f).coeFn_toLp two_ne_zero volume,
    Lp.coeFn_maximalMultiplication (⟨_, Lp.mem_domain_maximalMultiplication.2 hdom.2⟩ :
        (Lp.maximalMultiplication (E := F) 2 (volume : Measure E) fun x ↦ (V x : ℂ)).domain),
    f.coeFn_toLp two_ne_zero volume] with x h₁ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₃, Pi.neg_apply, h₄, h₅, h₆, SchwartzMap.laplacian_apply]

/-- On the class of a test function `φ` in its domain, the operator `-Δ + V` is `-Δφ + V φ`. -/
theorem coeFn_schrodingerOperator_ambientToLp (φ : 𝓓((⊤ : Opens E), F))
    (hφ : TestFunction.ambientToLp ℂ 2 (volume : Measure E) φ ∈ (schrodingerOperator F V).domain) :
    schrodingerOperator F V ⟨_, hφ⟩ =ᵐ[volume] fun x ↦ -(Δ (φ : E → F)) x + (V x : ℂ) • φ x := by
  have hf : TestFunction.ambientToLp ℂ 2 (volume : Measure E) φ =
      (TestFunction.toSchwartzMapCLM ℝ φ).toLp 2 volume :=
    TestFunction.ambientToLp_eq_toLp_toSchwartzMapCLM φ
  have h := coeFn_schrodingerOperator_toLp _ (hf ▸ hφ)
  rw [TestFunction.coe_toSchwartzMapCLM] at h
  simpa only [hf] using h

/-- **The closure of `-Δ + V` on smooth functions of compact support.** Let `V` be a real potential
such that test functions form a core for `-Δ + V`. If the domain of `T` consists of the classes of
smooth compactly supported functions and `T f = -Δf + V f` there, then the closure of `T` is
`-Δ + V`. -/
theorem closure_eq_schrodingerOperator
    (hcore : (schrodingerOperator F V).HasCore
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap))
    {T : Lp F 2 (volume : Measure E) →ₗ.[ℂ] Lp F 2 (volume : Measure E)}
    (hdom : ∀ u, u ∈ T.domain ↔
      ∃ f : E → F, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ u =ᵐ[volume] f)
    (hact : ∀ (u : T.domain) (f : E → F), ContDiff ℝ ∞ f → HasCompactSupport f →
      (u : Lp F 2 (volume : Measure E)) =ᵐ[volume] f →
        T u =ᵐ[volume] fun x ↦ -(Δ f) x + (V x : ℂ) • f x) :
    T.closure = schrodingerOperator F V := by
  -- `T` is the restriction of `-Δ + V` to test functions.
  have hT : T = (schrodingerOperator F V).domRestrict
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) := by
    refine LinearPMap.ext (SetLike.ext fun u ↦ ?_) fun u hu hu' ↦ ?_
    · rw [hdom, LinearPMap.domRestrict_domain, inf_eq_left.2 hcore.le_domain]
      constructor
      · rintro ⟨f, hf, hfc, huf⟩
        exact ⟨⟨f, hf, hfc, fun _ _ ↦ mem_univ _⟩,
          Lp.ext ((TestFunction.coeFn_ambientToLp _).trans huf.symm)⟩
      · rintro ⟨φ, rfl⟩
        exact ⟨φ, φ.contDiff, φ.hasCompactSupport, TestFunction.coeFn_ambientToLp _⟩
    · obtain ⟨φ, rfl⟩ := (Submodule.mem_inf.1 hu').1
      have hφ := hcore.le_domain ⟨φ, rfl⟩
      have hr : (schrodingerOperator F V).domRestrict _ ⟨_, hu'⟩ =
          schrodingerOperator F V ⟨_, hφ⟩ := LinearPMap.domRestrict_apply rfl
      rw [hr]
      refine Lp.ext ((hact _ φ φ.contDiff φ.hasCompactSupport
        (TestFunction.coeFn_ambientToLp _)).trans ?_)
      exact (coeFn_schrodingerOperator_ambientToLp φ hφ).symm
  rw [hT, hcore.closure_eq]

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

/-- **The domain of `-Δ + V`** for an essentially bounded potential is that of `-Δ`. -/
theorem domain_schrodingerOperator (hV : MemLp V ∞ volume) :
    (schrodingerOperator F V).domain = (freeHamiltonian F (1 / 2)).domain := by
  rw [schrodingerOperator_eq_vadd (V := V) hV.ofReal, LinearPMap.vadd_domain]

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
    (Lp.isSelfAdjoint_multiplicationOperator (Lp.star_eq_self_of_ae_eq_ofReal hV.ofReal.coeFn_toLp))

/-- A core of the free Hamiltonian is a core of `-Δ + V` for an essentially bounded potential. -/
theorem hasCore_schrodingerOperator (hV : MemLp V ∞ volume)
    {S : Submodule ℂ (Lp F 2 (volume : Measure E))} (hS : (freeHamiltonian F (1 / 2)).HasCore S) :
    (schrodingerOperator F V).HasCore S := by
  rw [schrodingerOperator_eq_vadd (V := V) hV.ofReal]
  exact (isSelfAdjoint_freeHamiltonian _).hasCore_perturb_bounded
    (Lp.isSelfAdjoint_multiplicationOperator
      (Lp.star_eq_self_of_ae_eq_ofReal hV.ofReal.coeFn_toLp)) hS

/-- **Test functions form a core for `-Δ + V`** when `V` is essentially bounded. -/
theorem hasCore_schrodingerOperator_testFunction (hV : MemLp V ∞ volume) :
    (schrodingerOperator F V).HasCore
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_schrodingerOperator hV hasCore_freeHamiltonian_testFunction

/-- **Schwartz functions form a core for `-Δ + V`** when `V` is essentially bounded. -/
theorem hasCore_schrodingerOperator_schwartzMap (hV : MemLp V ∞ volume) :
    (schrodingerOperator F V).HasCore
      (LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_schrodingerOperator hV hasCore_freeHamiltonian_schwartzMap

/-! ### The lower bound -/

/-- **A lower bound of the potential is a lower bound of the operator**: if `γ ≤ V` almost
everywhere, then `γ ‖u‖² ≤ re ⟪H_V u, u⟫` on the domain. The potential need not be bounded above. -/
theorem mul_norm_sq_le_re_inner_schrodingerOperator {γ : ℝ} (hγ : ∀ᵐ x ∂volume, γ ≤ V x)
    (u : (schrodingerOperator F V).domain) :
    γ * ‖(u : Lp F 2 (volume : Measure E))‖ ^ 2 ≤
      (⟪schrodingerOperator F V u, (u : Lp F 2 (volume : Measure E))⟫_ℂ).re := by
  obtain ⟨u, hu⟩ := u
  let u₁ : (freeHamiltonian F (1 / 2)).domain := ⟨u, (mem_domain_schrodingerOperator_iff.1 hu).1⟩
  let u₂ : (Lp.maximalMultiplication (E := F) 2 volume fun x ↦ (V x : ℂ)).domain :=
    ⟨u, Lp.mem_domain_maximalMultiplication.2 (mem_domain_schrodingerOperator_iff.1 hu).2⟩
  have h₂ : γ * ‖u‖ ^ 2 ≤
      (⟪Lp.maximalMultiplication 2 volume (fun x ↦ (V x : ℂ)) u₂, u⟫_ℂ).re := by
    rw [← RCLike.re_eq_complex_re]
    refine L2.mul_norm_sq_le_re_inner_of_ae ?_
    filter_upwards [hγ, Lp.re_inner_maximalMultiplication_self_ae u₂] with x hx hu₂
    exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_eq hu₂.symm
  rw [schrodingerOperator_apply, inner_add_left, Complex.add_re]
  linarith [re_inner_freeHamiltonian_self_nonneg (by norm_num) u₁]

/-- **`-Δ + V ≥ ess inf V`** for a potential bounded below almost everywhere. -/
theorem essInf_mul_norm_sq_le_re_inner_schrodingerOperator
    (hV : IsBoundedUnder (· ≥ ·) (ae volume) V) (u : (schrodingerOperator F V).domain) :
    essInf V volume * ‖(u : Lp F 2 (volume : Measure E))‖ ^ 2 ≤
      (⟪schrodingerOperator F V u, (u : Lp F 2 (volume : Measure E))⟫_ℂ).re :=
  mul_norm_sq_le_re_inner_schrodingerOperator (ae_essInf_le hV) u

/-- **The spectrum of `-Δ + V` lies in `[ess inf V, ∞)`** for an essentially bounded potential. -/
theorem realSpectrum_schrodingerOperator_subset_Ici (hV : MemLp V ∞ volume) :
    LinearPMap.realSpectrum (schrodingerOperator F V) ⊆ Ici (essInf V volume) :=
  (isSelfAdjoint_schrodingerOperator hV).realSpectrum_subset_Ici
    (essInf_mul_norm_sq_le_re_inner_schrodingerOperator hV.isBoundedUnder_ge)

/-- The bottom of the spectrum of `-Δ + V` is at least `ess inf V`. -/
theorem essInf_le_spectralBottom_schrodingerOperator [Nontrivial F] (hV : MemLp V ∞ volume) :
    essInf V volume ≤ (schrodingerOperator F V).spectralBottom := by
  have : Nontrivial (Lp F 2 (volume : Measure E)) :=
    (nontrivial_Lp_iff ENNReal.ofNat_ne_top).2 ⟨‹_›, _, measurableSet_ball,
      (Metric.measure_ball_pos _ (0 : E) one_pos).ne', measure_ball_lt_top.ne⟩
  exact ((isSelfAdjoint_schrodingerOperator hV).le_spectralBottom_iff
    ⟨_, realSpectrum_schrodingerOperator_subset_Ici hV⟩).2
    (essInf_mul_norm_sq_le_re_inner_schrodingerOperator hV.isBoundedUnder_ge)

/-! ### Constant potentials -/

/-- **A constant potential shifts the free Hamiltonian**: `-Δ + c` is `-Δ - (-c)`, on the domain
of `-Δ`. -/
theorem schrodingerOperator_const (c : ℝ) :
    (schrodingerOperator F fun _ : E ↦ c) = (freeHamiltonian F (1 / 2)).subScalar (-(c : ℂ)) := by
  rw [schrodingerOperator_def, Lp.maximalMultiplication_const]
  refine LinearPMap.ext ?_ fun u _ _ ↦ ?_
  · rw [LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq, LinearPMap.subScalar_domain]
  rw [LinearPMap.add_apply, LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add,
    LinearMap.toPMap_apply, LinearMap.smul_apply, LinearMap.id_apply]

/-- **A constant potential shifts the spectrum**: `σ(-Δ + c) = [c, ∞)`. In particular the lower
bound `ess inf V` for the spectrum is attained. -/
theorem spectrum_schrodingerOperator_const [Nontrivial E] [Nontrivial F] (c : ℝ) :
    (schrodingerOperator F fun _ : E ↦ c).spectrum = Complex.ofReal '' Ici c := by
  ext z
  rw [schrodingerOperator_const, LinearPMap.mem_spectrum_iff,
    LinearPMap.mem_continuousResolventSet_subScalar_iff, ← LinearPMap.mem_spectrum_iff,
    spectrum_freeHamiltonian (by norm_num)]
  constructor
  · rintro ⟨t, ht, hz⟩
    refine ⟨t + c, by simpa using ht, ?_⟩
    rw [Complex.ofReal_add, hz]
    ring
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - c, sub_nonneg.2 ht, by push_cast; ring⟩

/-- **The essential spectrum of `-Δ + c` is `[c, ∞)`**, since the spectrum `[c, ∞)` has no isolated
points. For `c ≠ 0` it differs from the essential spectrum of `-Δ`. -/
theorem essentialSpectrum_schrodingerOperator_const [Nontrivial E] [Nontrivial F] (c : ℝ) :
    (schrodingerOperator F fun _ : E ↦ c).essentialSpectrum = Complex.ofReal '' Ici c := by
  rw [LinearPMap.essentialSpectrum_eq_spectrum_of_preperfect, spectrum_schrodingerOperator_const]
  rw [spectrum_schrodingerOperator_const]
  exact Complex.isometry_ofReal.isEmbedding.preperfect_image.2
    (isPreconnected_Ici.preperfect_of_nontrivial (Ici_infinite c).nontrivial)

/-- The bottom of the spectrum of `-Δ + c` is `c`. -/
theorem spectralBottom_schrodingerOperator_const [Nontrivial E] [Nontrivial F] (c : ℝ) :
    (schrodingerOperator F fun _ : E ↦ c).spectralBottom = c := by
  have h : LinearPMap.realSpectrum (schrodingerOperator F fun _ : E ↦ c) = Ici c := by
    ext t
    rw [LinearPMap.mem_realSpectrum_iff, spectrum_schrodingerOperator_const]
    exact Complex.ofReal_injective.mem_set_image
  rw [LinearPMap.spectralBottom_def, h, csInf_Ici]

end TauCeti
