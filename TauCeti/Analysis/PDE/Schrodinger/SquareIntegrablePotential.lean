/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Bound
public import TauCeti.Analysis.PDE.Schrodinger.BoundedPotential
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.SupNorm
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Schrödinger operators with potentials in `L² + L^∞`

Let `E` be a real inner product space of dimension less than four, `F` a complex Hilbert space and
`V = V₂ + V_b` a real potential on `E` with `V₂ ∈ L²` and `V_b ∈ L^∞`. Functions in `H²(E; F)`
are essentially bounded, with a supremum norm at most `a ‖u‖₂ + ε ‖Δu‖₂` for every `ε > 0`, so
multiplication by `V` is relatively bounded with respect to `-Δ` with relative bound zero. By the
Kato–Rellich theorem `-Δ + V` is self-adjoint on `H²(E; F)` and bounded below, and test functions
form a core. This covers potentials on `ℝ³` with an `L²` singularity.

## Main results

* `TauCeti.exists_isRelativelyBounded_maximalMultiplication_freeHamiltonian`: the bound of `‖V u‖₂`
  for `V ∈ L²`, with a free parameter.
* `TauCeti.exists_isRelativelyBounded_maximalMultiplication_add_freeHamiltonian`: multiplication
  by `V₂ + V_b` is `(-Δ)`-bounded with an arbitrarily small constant in front of `‖Δu‖₂`.
* `TauCeti.mem_domain_schrodingerOperator_add_iff_memSobolev`: the domain of `-Δ + V₂ + V_b` is
  `H²(E; F)`.
* `TauCeti.isSelfAdjoint_schrodingerOperator_add`: `-Δ + V₂ + V_b` is self-adjoint.
* `TauCeti.exists_isRelativelyBounded_schrodingerOperator_add_freeHamiltonian`: its graph norm is
  equivalent to that of `-Δ`.
* `TauCeti.exists_mul_norm_sq_le_re_inner_schrodingerOperator_add`: it is bounded below.
* `TauCeti.hasCore_schrodingerOperator_add_testFunction`: test functions form a core.
* `TauCeti.isSelfAdjoint_closure_neg_laplacian_add_potential`: the operator `-Δ + V₂ + V_b` on
  smooth functions of compact support is essentially self-adjoint.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Lemma 10.1 and Theorem 10.2.
-/

public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian _root_.LinearPMap MeasureTheory Module Set
  TemperedDistribution Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {V₂ Vb : E → ℝ}

/-! ### The relative bound -/

/-- The coefficient of `‖Δu‖₂` in the bound of the supremum norm tends to zero as `R → ∞`. -/
private theorem exists_pos_mul_rpow_div_le {d : ℝ} (hd : d < 4) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ K * R ^ (d / 2) / (4 * Real.pi ^ 2 * R ^ 2) ≤ ε := by
  have h : Tendsto (fun R : ℝ ↦ K / (4 * Real.pi ^ 2) * R ^ (-(2 - d / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - d / 2)).const_mul
      (K / (4 * Real.pi ^ 2))
  obtain ⟨R, hRε, hR⟩ := ((h.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
  refine ⟨R, hR, le_trans (le_of_eq ?_) hRε⟩
  rw [neg_sub, Real.rpow_sub hR, Real.rpow_ofNat]
  field_simp

/-- **The relative bound of a square integrable potential.** In dimension `d < 4` there is a
constant `K` with `‖V u‖₂ ≤ ‖V‖₂ K R^(d/2) (‖u‖₂ + ‖Δu‖₂ / (4π²R²))` for all `V ∈ L²`, `R > 0` and
`u ∈ H²(E; F)`. -/
theorem exists_isRelativelyBounded_maximalMultiplication_freeHamiltonian (hd : finrank ℝ E < 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ V : E → ℂ, MemLp V 2 volume → ∀ R : ℝ, 0 < R →
      (Lp.maximalMultiplication (E := F) 2 volume V).IsRelativelyBounded (freeHamiltonian F (1 / 2))
        ((eLpNorm V 2 volume).toReal * K * R ^ ((finrank ℝ E : ℝ) / 2))
        ((eLpNorm V 2 volume).toReal * K * R ^ ((finrank ℝ E : ℝ) / 2) /
          (4 * Real.pi ^ 2 * R ^ 2)) := by
  obtain ⟨K, hK₀, hK⟩ := exists_eLpNorm_top_le_of_mem_domain_freeHamiltonian (E := E) (F := F) hd
  refine ⟨K, hK₀, fun V hV R hR ↦ ?_⟩
  have hmem {u : Lp F 2 (volume : Measure E)} (hu : u ∈ (freeHamiltonian F (1 / 2)).domain) :
      MemLp (fun x ↦ V x • u x) 2 volume :=
    hV.smul (memLp_top_of_mem_domain_freeHamiltonian hd hu)
  refine ⟨fun u hu ↦ Lp.mem_domain_maximalMultiplication.2 (hmem hu), fun u ↦ ?_⟩
  set b := ‖freeHamiltonian F (1 / 2) u‖
  set B : ℝ := K * R ^ ((finrank ℝ E : ℝ) / 2) *
    (‖(u : Lp F 2 (volume : Measure E))‖ + b / (4 * Real.pi ^ 2 * R ^ 2))
  have hB : 0 ≤ B := by positivity
  rw [Lp.maximalMultiplication_apply (hmem u.property), Lp.norm_toLp]
  calc (eLpNorm (fun x ↦ V x • (u : Lp F 2 (volume : Measure E)) x) 2 volume).toReal
      ≤ (eLpNorm V 2 volume * ENNReal.ofReal B).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top hV.eLpNorm_ne_top ENNReal.ofReal_ne_top) ?_
        refine (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (Lp.aestronglyMeasurable _)).trans ?_
        gcongr
        exact hK R hR u
    _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]
        simp only [B]
        ring

/-- **Relative bound zero for square integrable potentials.** In dimension less than four,
multiplication by `V₂ ∈ L²` is relatively bounded with respect to `-Δ`, with an arbitrarily small
constant in front of `‖Δu‖₂`. -/
private theorem exists_isRelativelyBounded_maximalMultiplication_of_memLp_two
    (hd : finrank ℝ E < 4) (h₂ : MemLp V₂ 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ (Lp.maximalMultiplication (E := F) 2 (volume : Measure E)
      fun x ↦ (V₂ x : ℂ)).IsRelativelyBounded (freeHamiltonian F (1 / 2)) a ε := by
  obtain ⟨K, hK₀, hK⟩ :=
    exists_isRelativelyBounded_maximalMultiplication_freeHamiltonian (E := E) (F := F) hd
  obtain ⟨R, hR, hRε⟩ := exists_pos_mul_rpow_div_le (d := finrank ℝ E) (by exact_mod_cast hd)
    ((eLpNorm (fun x ↦ (V₂ x : ℂ)) 2 volume).toReal * K) hε
  exact ⟨_, by positivity, (hK _ h₂.ofReal R hR).mono le_rfl hRε⟩

/-- **Relative bound zero for potentials in `L² + L^∞`.** In dimension less than four,
multiplication by `V₂ + V_b` with `V₂ ∈ L²` and `V_b ∈ L^∞` is relatively bounded with respect to
`-Δ`, with an arbitrarily small constant in front of `‖Δu‖₂`. -/
theorem exists_isRelativelyBounded_maximalMultiplication_add_freeHamiltonian
    (hd : finrank ℝ E < 4) (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ (Lp.maximalMultiplication (E := F) 2 (volume : Measure E)
      fun x ↦ ((V₂ + Vb) x : ℂ)).IsRelativelyBounded (freeHamiltonian F (1 / 2)) a ε := by
  obtain ⟨a, ha, h⟩ :=
    exists_isRelativelyBounded_maximalMultiplication_of_memLp_two (F := F) hd h₂ hε
  -- Multiplication by `V_b` is the restriction of a bounded operator.
  have hb' : MemLp (fun x ↦ (Vb x : ℂ)) ∞ volume := hb.ofReal
  have h' := ContinuousLinearMap.isRelativelyBounded_toPMap
    (Lp.multiplicationOperator (E := F) (p := 2) (hb'.toLp _))
    (A := freeHamiltonian (E := E) F (1 / 2)) le_top
  rw [← Lp.maximalMultiplication_coeFn_eq_multiplicationOperator,
    Lp.maximalMultiplication_congr_ae hb'.coeFn_toLp] at h'
  have hadd := h.add h'
  rw [add_zero] at hadd
  have hle := Lp.le_maximalMultiplication_add (E := F) (p := 2) (μ := (volume : Measure E))
    (fun x ↦ (V₂ x : ℂ)) fun x ↦ (Vb x : ℂ)
  have hV : (fun x ↦ (V₂ x : ℂ)) + (fun x ↦ (Vb x : ℂ)) = fun x ↦ ((V₂ + Vb) x : ℂ) := by
    ext x
    simp
  rw [hV] at hle
  refine ⟨a + ‖Lp.multiplicationOperator (E := F) (p := 2) (hb'.toLp _)‖, by positivity,
    hadd.domain_le.trans hle.1, fun u ↦ ?_⟩
  -- The sum of the two multiplication operators is a restriction of multiplication by the sum.
  rw [← hle.2 (x := ⟨u, hadd.domain_le u.property⟩) (y := ⟨u, _⟩) rfl]
  exact hadd.norm_apply_le u

/-! ### Self-adjointness on `H²` -/

/-- **The domain of `-Δ + V₂ + V_b`** is that of `-Δ`, for `V₂ ∈ L²` and `V_b ∈ L^∞` in dimension
less than four. -/
theorem domain_schrodingerOperator_add (hd : finrank ℝ E < 4) (h₂ : MemLp V₂ 2 volume)
    (hb : MemLp Vb ∞ volume) :
    (schrodingerOperator F (V₂ + Vb)).domain = (freeHamiltonian F (1 / 2)).domain := by
  obtain ⟨a, -, h⟩ := exists_isRelativelyBounded_maximalMultiplication_add_freeHamiltonian
    (F := F) hd h₂ hb one_pos
  rw [schrodingerOperator_def]
  exact h.domain_add

/-- **The domain of `-Δ + V₂ + V_b` is the Sobolev space `H²`**, for `V₂ ∈ L²` and `V_b ∈ L^∞` in
dimension less than four. -/
theorem mem_domain_schrodingerOperator_add_iff_memSobolev (hd : finrank ℝ E < 4)
    (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume) {u : Lp F 2 (volume : Measure E)} :
    u ∈ (schrodingerOperator F (V₂ + Vb)).domain ↔ MemSobolev 2 2 (u : 𝓢'(E, F)) := by
  rw [domain_schrodingerOperator_add hd h₂ hb,
    mem_domain_freeHamiltonian_iff_memSobolev (by norm_num)]

/-- Multiplication by the real potential `V₂ + V_b` is symmetric. -/
private theorem isFormalAdjoint_maximalMultiplication_add (h₂ : MemLp V₂ 2 volume)
    (hb : MemLp Vb ∞ volume) :
    (Lp.maximalMultiplication (E := F) 2 (volume : Measure E)
      fun x ↦ ((V₂ + Vb) x : ℂ)).IsFormalAdjoint
      (Lp.maximalMultiplication (E := F) 2 (volume : Measure E) fun x ↦ ((V₂ + Vb) x : ℂ)) :=
  (Lp.isSelfAdjoint_maximalMultiplication
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (h₂.aestronglyMeasurable.add hb.aestronglyMeasurable))
    (.of_forall fun _ ↦ Complex.conj_ofReal _)).isFormalAdjoint

/-- **Schrödinger operators with potentials in `L² + L^∞` are self-adjoint** on `H²`, in dimension
less than four. -/
theorem isSelfAdjoint_schrodingerOperator_add (hd : finrank ℝ E < 4) (h₂ : MemLp V₂ 2 volume)
    (hb : MemLp Vb ∞ volume) : IsSelfAdjoint (schrodingerOperator F (V₂ + Vb)) := by
  obtain ⟨a, -, h⟩ := exists_isRelativelyBounded_maximalMultiplication_add_freeHamiltonian
    (F := F) hd h₂ hb one_half_pos
  rw [schrodingerOperator_def]
  exact (isSelfAdjoint_freeHamiltonian _).add_of_isRelativelyBounded
    (isFormalAdjoint_maximalMultiplication_add h₂ hb) h one_half_lt_one

/-- **The graph norms of `-Δ + V₂ + V_b` and of `-Δ` are equivalent**, for `V₂ ∈ L²` and
`V_b ∈ L^∞` in dimension less than four: each operator is relatively bounded with respect to the
other. -/
theorem exists_isRelativelyBounded_schrodingerOperator_add_freeHamiltonian
    (hd : finrank ℝ E < 4) (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume) :
    ∃ C : ℝ, 0 ≤ C ∧
      (schrodingerOperator F (V₂ + Vb)).IsRelativelyBounded (freeHamiltonian F (1 / 2)) C C ∧
      (freeHamiltonian F (1 / 2)).IsRelativelyBounded (schrodingerOperator F (V₂ + Vb)) C C := by
  obtain ⟨a, ha, h⟩ := exists_isRelativelyBounded_maximalMultiplication_add_freeHamiltonian
    (F := F) hd h₂ hb one_half_pos
  have hself : (freeHamiltonian (E := E) F (1 / 2)).IsRelativelyBounded
      (freeHamiltonian F (1 / 2)) 0 1 := ⟨le_rfl, fun x ↦ by simp⟩
  have h' := h.isRelativelyBounded_self_add one_half_lt_one
  have h₁ : a / (1 - 1 / 2) = 2 * a := by ring
  have h₃ : (1 - 1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [h₁, h₃] at h'
  rw [schrodingerOperator_def]
  exact ⟨2 * a + 2, by positivity, (hself.add h).mono (by linarith) (by linarith),
    h'.mono (by linarith) (by linarith)⟩

/-- **`-Δ + V₂ + V_b` is bounded below**, for `V₂ ∈ L²` and `V_b ∈ L^∞` in dimension less than
four. The potential itself need not be bounded below. -/
theorem exists_mul_norm_sq_le_re_inner_schrodingerOperator_add (hd : finrank ℝ E < 4)
    (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume) :
    ∃ γ : ℝ, ∀ u : (schrodingerOperator F (V₂ + Vb)).domain,
      γ * ‖(u : Lp F 2 (volume : Measure E))‖ ^ 2 ≤
        (⟪schrodingerOperator F (V₂ + Vb) u, (u : Lp F 2 (volume : Measure E))⟫_ℂ).re := by
  obtain ⟨a, ha, h⟩ := exists_isRelativelyBounded_maximalMultiplication_add_freeHamiltonian
    (F := F) hd h₂ hb one_half_pos
  have hA := isSelfAdjoint_schrodingerOperator_add (F := F) hd h₂ hb
  refine (hA.bddBelow_realSpectrum_iff).1 ⟨0 - max (a / (1 - 1 / 2)) (a + 1 / 2 * |0|),
    fun t ht ↦ not_lt.1 fun hlt ↦ ?_⟩
  refine (mem_spectrum_iff _ _).1 (mem_realSpectrum_iff.1 ht) ?_
  rw [schrodingerOperator_def]
  refine IsSelfAdjoint.ofReal_mem_continuousResolventSet_add_of_isRelativelyBounded
    (isSelfAdjoint_freeHamiltonian _)
    (isFormalAdjoint_maximalMultiplication_add h₂ hb) h ha one_half_pos.le one_half_lt_one
    (fun u ↦ by
      rw [zero_mul]
      exact re_inner_freeHamiltonian_self_nonneg (by norm_num) u) hlt

/-! ### Cores -/

/-- A core of the free Hamiltonian is a core of `-Δ + V₂ + V_b`, for `V₂ ∈ L²` and `V_b ∈ L^∞` in
dimension less than four. -/
theorem hasCore_schrodingerOperator_add (hd : finrank ℝ E < 4) (h₂ : MemLp V₂ 2 volume)
    (hb : MemLp Vb ∞ volume) {S : Submodule ℂ (Lp F 2 (volume : Measure E))}
    (hS : (freeHamiltonian F (1 / 2)).HasCore S) :
    (schrodingerOperator F (V₂ + Vb)).HasCore S := by
  obtain ⟨a, -, h⟩ := exists_isRelativelyBounded_maximalMultiplication_add_freeHamiltonian
    (F := F) hd h₂ hb one_half_pos
  rw [schrodingerOperator_def]
  exact (isSelfAdjoint_freeHamiltonian _).hasCore_add_of_isRelativelyBounded
    (isFormalAdjoint_maximalMultiplication_add h₂ hb) h one_half_lt_one hS

/-- **Test functions form a core for `-Δ + V₂ + V_b`**, for `V₂ ∈ L²` and `V_b ∈ L^∞` in dimension
less than four. -/
theorem hasCore_schrodingerOperator_add_testFunction (hd : finrank ℝ E < 4)
    (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume) :
    (schrodingerOperator F (V₂ + Vb)).HasCore
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_schrodingerOperator_add hd h₂ hb hasCore_freeHamiltonian_testFunction

/-- **Schwartz functions form a core for `-Δ + V₂ + V_b`**, for `V₂ ∈ L²` and `V_b ∈ L^∞` in
dimension less than four. -/
theorem hasCore_schrodingerOperator_add_schwartzMap (hd : finrank ℝ E < 4)
    (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume) :
    (schrodingerOperator F (V₂ + Vb)).HasCore
      (LinearMap.range (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E)).toLinearMap) :=
  hasCore_schrodingerOperator_add hd h₂ hb hasCore_freeHamiltonian_schwartzMap

/-- On the class of a test function `φ` the operator `-Δ + V` is `-Δφ + V φ`. -/
private theorem coeFn_schrodingerOperator_ambientToLp {V : E → ℝ} (φ : 𝓓((⊤ : Opens E), F))
    (hφ : TestFunction.ambientToLp ℂ 2 (volume : Measure E) φ ∈ (schrodingerOperator F V).domain) :
    schrodingerOperator F V ⟨_, hφ⟩ =ᵐ[volume] fun x ↦ -(Δ (φ : E → F)) x + (V x : ℂ) • φ x := by
  have hdom := (mem_domain_schrodingerOperator_iff.1 hφ).1
  set f : 𝓢(E, F) := TestFunction.toSchwartzMapCLM ℝ φ
  have hf : TestFunction.ambientToLp ℂ 2 (volume : Measure E) φ = f.toLp 2 volume :=
    TestFunction.ambientToLp_eq_toLp_toSchwartzMapCLM φ
  have hfφ : (f : E → F) = φ := TestFunction.coe_toSchwartzMapCLM (𝕜 := ℝ) φ
  have hH : freeHamiltonian F (1 / 2) ⟨TestFunction.ambientToLp ℂ 2 (volume : Measure E) φ, hdom⟩ =
      -(Δ f).toLp 2 volume := by
    have h := freeHamiltonian_toLp (m := 1 / 2) f (hf ▸ hdom)
    rw [show (-(2 * ((1 / 2 : ℝ) : ℂ)))⁻¹ = -1 by push_cast; norm_num, neg_one_smul] at h
    rw [← h]
    exact congrArg _ (Subtype.ext hf)
  rw [schrodingerOperator_apply, hH]
  filter_upwards [Lp.coeFn_add (-(Δ f).toLp 2 (volume : Measure E))
      (Lp.maximalMultiplication 2 volume (fun x ↦ (V x : ℂ))
        ⟨_, Lp.mem_domain_maximalMultiplication.2 (mem_domain_schrodingerOperator_iff.1 hφ).2⟩),
    Lp.coeFn_neg ((Δ f).toLp 2 (volume : Measure E)), (Δ f).coeFn_toLp two_ne_zero volume,
    Lp.coeFn_maximalMultiplication (⟨_, Lp.mem_domain_maximalMultiplication.2
      (mem_domain_schrodingerOperator_iff.1 hφ).2⟩ :
        (Lp.maximalMultiplication (E := F) 2 (volume : Measure E) fun x ↦ (V x : ℂ)).domain),
    TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := (volume : Measure E)) φ]
    with x h₁ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₃, Pi.neg_apply, h₄, h₅, h₆, SchwartzMap.laplacian_apply, hfφ]

/-- **Essential self-adjointness of `-Δ + V₂ + V_b` on smooth functions of compact support.** Let
`E` have dimension less than four, and let `V₂ ∈ L²` and `V_b ∈ L^∞` be real. If the domain of `T`
consists of the classes of smooth compactly supported functions and `T f = -Δf + (V₂ + V_b) f`
there, then the closure of `T` is self-adjoint. -/
theorem isSelfAdjoint_closure_neg_laplacian_add_potential (hd : finrank ℝ E < 4)
    (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume)
    (T : Lp F 2 (volume : Measure E) →ₗ.[ℂ] Lp F 2 (volume : Measure E))
    (hdom : ∀ u, u ∈ T.domain ↔
      ∃ f : E → F, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ u =ᵐ[volume] f)
    (hact : ∀ (u : T.domain) (f : E → F), ContDiff ℝ ∞ f → HasCompactSupport f →
      (u : Lp F 2 (volume : Measure E)) =ᵐ[volume] f →
        T u =ᵐ[volume] fun x ↦ -(Δ f) x + ((V₂ x + Vb x : ℝ) : ℂ) • f x) :
    IsSelfAdjoint T.closure := by
  have hcore := hasCore_schrodingerOperator_add_testFunction (F := F) hd h₂ hb
  -- `T` is the restriction of the self-adjoint operator `-Δ + V₂ + V_b` to test functions.
  have hT : T = (schrodingerOperator F (V₂ + Vb)).domRestrict
      (LinearMap.range (TestFunction.ambientToLp ℂ 2 (volume : Measure E) :
        𝓓((⊤ : Opens E), F) →L[ℂ] Lp F 2 (volume : Measure E)).toLinearMap) := by
    refine LinearPMap.ext (SetLike.ext fun u ↦ ?_) fun u hu hu' ↦ ?_
    · rw [hdom, domRestrict_domain, inf_eq_left.2 hcore.le_domain]
      constructor
      · rintro ⟨f, hf, hfc, huf⟩
        exact ⟨⟨f, hf, hfc, fun _ _ ↦ mem_univ _⟩,
          Lp.ext ((TestFunction.coeFn_ambientToLp _).trans huf.symm)⟩
      · rintro ⟨φ, rfl⟩
        exact ⟨φ, φ.contDiff, φ.hasCompactSupport, TestFunction.coeFn_ambientToLp _⟩
    · obtain ⟨φ, rfl⟩ := (Submodule.mem_inf.1 hu').1
      have hφ := hcore.le_domain ⟨φ, rfl⟩
      have hr : (schrodingerOperator F (V₂ + Vb)).domRestrict _ ⟨_, hu'⟩ =
          schrodingerOperator F (V₂ + Vb) ⟨_, hφ⟩ := domRestrict_apply rfl
      rw [hr]
      refine Lp.ext ((hact _ φ φ.contDiff φ.hasCompactSupport
        (TestFunction.coeFn_ambientToLp _)).trans ?_)
      exact (coeFn_schrodingerOperator_ambientToLp φ hφ).symm
  rw [hT, hcore.closure_eq]
  exact isSelfAdjoint_schrodingerOperator_add hd h₂ hb

end TauCeti
