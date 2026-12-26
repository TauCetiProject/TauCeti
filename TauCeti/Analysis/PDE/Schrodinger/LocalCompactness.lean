/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Compact
public import TauCeti.Analysis.PDE.Schrodinger.BoundedPotential
public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.Resolvent
public import TauCeti.MeasureTheory.Function.VanishesAtInfinity
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Fourier.L2Multiplier.HilbertSchmidt
import TauCeti.Analysis.PDE.Schrodinger.SquareIntegrablePotential
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

/-!
# Local compactness for the free Hamiltonian

Let `E` be a finite-dimensional real inner product space and `F` a finite-dimensional complex inner
product space. For an essentially bounded potential `V : E → ℂ` that vanishes at infinity
(`MeasureTheory.VanishesAtInfinity`), the operators `V (c - Δ)⁻¹` and `(c - Δ)⁻¹ V` on `L²(E, F)`
are compact for every `c > 0`: the symbol `(c + 4π² ‖ξ‖²)⁻¹` of the resolvent also vanishes at
infinity, so this is a case of the compactness of the product of a multiplication operator and a
Fourier multiplier. Here `(c - Δ)⁻¹ = (H₀ + c)⁻¹`, where `H₀ = -Δ` is `TauCeti.freeHamiltonian` at
mass `1/2` (`TauCeti.resolvent_freeHamiltonian_neg`).

Hence multiplication by `V` is compact relative to the free Hamiltonian, in the sense of
`LinearPMap.IsRelativelyCompact`, which does not refer to a point of the resolvent set. For a real
potential the resolvents of `-Δ + V` and `-Δ` therefore differ by a compact operator at every
common point of their resolvent sets, in particular at every nonreal point. This is the input of
Weyl's theorem for the essential spectrum of `-Δ + V`.

In dimension less than four the same holds for a potential `V₂ + V_b` with `V₂ ∈ L²` and `V_b`
essentially bounded and vanishing at infinity: `V₂` is a limit in `L²` of continuous functions of
compact support, and the relative bound of a potential in `L²` is a multiple of its `L²` norm.

The decay of `V` cannot be dropped: for `V = 1` the operator is the resolvent `(c - Δ)⁻¹`, which is
not compact when `E` and `F` are nonzero.

## Main results

* `TauCeti.isCompactOperator_multiplicationOperator_comp_laplacianResolventCLM`,
  `TauCeti.isCompactOperator_laplacianResolventCLM_comp_multiplicationOperator`: the operators
  `V (c - Δ)⁻¹` and `(c - Δ)⁻¹ V` are compact.
* `TauCeti.isRelativelyCompact_maximalMultiplication_freeHamiltonian`: multiplication by `V` is
  compact relative to the free Hamiltonian.
* `TauCeti.isCompactOperator_resolvent_schrodingerOperator_sub`: the resolvents of `-Δ + V` and
  `-Δ` differ by a compact operator.
* `TauCeti.isRelativelyCompact_maximalMultiplication_add_freeHamiltonian`,
  `TauCeti.isCompactOperator_resolvent_schrodingerOperator_add_sub`: the same for potentials in
  `L² + L^∞` whose bounded part vanishes at infinity.
* `TauCeti.not_isCompactOperator_laplacianResolventCLM`: the resolvent `(c - Δ)⁻¹` is not compact.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Lemma 7.11.
-/

public section

noncomputable section

open Filter MeasureTheory Module
open scoped ENNReal FourierTransform Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {V : E → ℂ} {m c : ℝ}

/-! ### Compactness -/

section Compact

variable [FiniteDimensional ℂ F]

/-- The class of the symbol of the resolvent `(c - Δ)⁻¹` vanishes at infinity. -/
private theorem vanishesAtInfinity_toLp_laplacianResolventSymbol (hc : 0 < c) :
    VanishesAtInfinity ((memLp_laplacianResolventSymbol (E := E) hc).toLp _) volume := by
  refine (vanishesAtInfinity_of_tendsto ?_).congr_ae (MemLp.coeFn_toLp _).symm
  rw [← Complex.ofReal_zero]
  exact (Complex.continuous_ofReal.tendsto 0).comp (tendsto_laplacianResolventSymbol_cobounded c)

/-- **Local compactness**: for an essentially bounded `V` vanishing at infinity, `V (c - Δ)⁻¹` is
a compact operator on `L²`. -/
theorem isCompactOperator_multiplicationOperator_comp_laplacianResolventCLM
    (hV : MemLp V ∞ volume) (hV₀ : VanishesAtInfinity V volume) (hc : 0 < c) :
    IsCompactOperator (Lp.multiplicationOperator (E := F) (p := 2) (hV.toLp V) ∘L
      Lp.laplacianResolventCLM F hc) := by
  rw [Lp.laplacianResolventCLM_eq_fourierMultiplierCLM]
  exact Lp.isCompactOperator_multiplicationOperator_comp_fourierMultiplierCLM
    (hV₀.congr_ae hV.coeFn_toLp.symm) (vanishesAtInfinity_toLp_laplacianResolventSymbol hc)

/-- For an essentially bounded `V` vanishing at infinity, `(c - Δ)⁻¹ V` is a compact operator on
`L²`. -/
theorem isCompactOperator_laplacianResolventCLM_comp_multiplicationOperator
    (hV : MemLp V ∞ volume) (hV₀ : VanishesAtInfinity V volume) (hc : 0 < c) :
    IsCompactOperator (Lp.laplacianResolventCLM F hc ∘L
      Lp.multiplicationOperator (E := F) (p := 2) (hV.toLp V)) := by
  rw [Lp.laplacianResolventCLM_eq_fourierMultiplierCLM]
  exact Lp.isCompactOperator_fourierMultiplierCLM_comp_multiplicationOperator
    (hV₀.congr_ae hV.coeFn_toLp.symm) (vanishesAtInfinity_toLp_laplacianResolventSymbol hc)

/-- **Potentials vanishing at infinity are compact relative to the free Hamiltonian**: if `V` is
essentially bounded and vanishes at infinity, then multiplication by `V` is compact relative to
`H₀ = -Δ / (2m)`, for every `m ≠ 0`. -/
theorem isRelativelyCompact_maximalMultiplication_freeHamiltonian (hm : m ≠ 0)
    (hV : MemLp V ∞ volume) (hV₀ : VanishesAtInfinity V volume) :
    (Lp.maximalMultiplication (E := F) 2 volume V).IsRelativelyCompact (freeHamiltonian F m) := by
  have htop := Lp.domain_maximalMultiplication_eq_top (E := F) (p := 2) hV
  refine ⟨htop ▸ le_top, fun C ↦ ?_⟩
  obtain ⟨K, hK, hKV⟩ := (isCompactOperator_multiplicationOperator_comp_laplacianResolventCLM
    (F := F) hV hV₀ one_pos).image_closedBall_subset_compact ((1 + ‖(2 * m : ℂ)‖) * C)
  refine ⟨K, hK, fun u hu ↦ ?_⟩
  -- `V u = V (1 - Δ)⁻¹ (u + 2m H₀ u)`, and `u + 2m H₀ u` is bounded by the graph norm of `u`.
  convert hKV ⟨(1 : ℂ) • (u : Lp F 2 (volume : Measure E)) + (2 * m : ℂ) • freeHamiltonian F m u,
    mem_closedBall_zero_iff.2 ?_, rfl⟩ using 1
  · have h := laplacianResolventCLM_smul_add_smul_freeHamiltonian hm one_pos u
    rw [Complex.ofReal_one] at h
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, h,
      Lp.maximalMultiplication_apply_eq_iff]
    filter_upwards [Lp.multiplicationOperator_ae (hV.toLp V) (u : Lp F 2 (volume : Measure E)),
      hV.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  · grw [norm_add_le, norm_smul_le, norm_smul_le, norm_one, ← hu]
    nlinarith [norm_nonneg (2 * m : ℂ), norm_nonneg (u : Lp F 2 (volume : Measure E)),
      norm_nonneg (freeHamiltonian F m u)]

/-- **The resolvents of `-Δ + V` and `-Δ` differ by a compact operator** at every common point of
the resolvent sets, for an essentially bounded real potential `V` vanishing at infinity. Both
operators are self-adjoint, so every nonreal `z` is such a point
(`IsSelfAdjoint.mem_continuousResolventSet_of_im_ne_zero`). -/
theorem isCompactOperator_resolvent_schrodingerOperator_sub {V : E → ℝ} (hV : MemLp V ∞ volume)
    (hV₀ : VanishesAtInfinity V volume) {z : ℂ}
    (hz : z ∈ (freeHamiltonian (E := E) F (1 / 2)).continuousResolventSet)
    (hz' : z ∈ (schrodingerOperator F V).continuousResolventSet) :
    IsCompactOperator
      ((schrodingerOperator F V).resolvent z -
        (freeHamiltonian (E := E) F (1 / 2)).resolvent z) := by
  have hV₀' : VanishesAtInfinity (fun x ↦ (V x : ℂ)) volume :=
    hV₀.mono (.of_forall fun x ↦ (Complex.norm_real _).le)
  rw [schrodingerOperator_def] at hz' ⊢
  exact (isRelativelyCompact_maximalMultiplication_freeHamiltonian one_half_pos.ne' hV.ofReal
    hV₀').isCompactOperator_resolvent_add_sub hz hz'

/-! ### Potentials in `L² + L^∞` -/

/-- Multiplication by a square integrable function is compact relative to `-Δ`, in dimension less
than four. -/
private theorem isRelativelyCompact_maximalMultiplication_of_memLp_two (hd : finrank ℝ E < 4)
    (hV : MemLp V 2 volume) :
    (Lp.maximalMultiplication (E := F) 2 volume V).IsRelativelyCompact
      (freeHamiltonian F (1 / 2)) := by
  obtain ⟨K, hK₀, hK⟩ :=
    exists_isRelativelyBounded_maximalMultiplication_freeHamiltonian (E := E) (F := F) hd
  refine LinearPMap.isRelativelyCompact_of_forall_exists_isRelativelyBounded_sub fun ε hε ↦ ?_
  -- Approximate `V` in `L²` by a continuous function `g` of compact support.
  obtain ⟨g, hgc, hg, hgcont, hg₂⟩ := hV.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / (K + 1))).ne'
  have hbound := hK (V - g) (hV.sub hg₂) 1 one_pos
  have hN : (eLpNorm (V - g) 2 volume).toReal * K ≤ ε := by
    calc (eLpNorm (V - g) 2 volume).toReal * K ≤ ε / (K + 1) * (K + 1) := by
          gcongr
          · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg
          · linarith
      _ = ε := by field_simp
  rw [Real.one_rpow, mul_one, one_pow, mul_one] at hbound
  have hbound' := hbound.mono hN ((div_le_self (by positivity)
    (by nlinarith [Real.two_le_pi])).trans hN)
  have hgtop := hgcont.memLp_top_of_hasCompactSupport hgc volume
  have hgA := isRelativelyCompact_maximalMultiplication_freeHamiltonian (F := F)
    (one_half_pos (α := ℝ)).ne' hgtop
    (vanishesAtInfinity_of_isBounded hgc.isCompact.isBounded
      (.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport hx))
  -- `V u = (V - g) u + g u` puts the domain of `-Δ` in that of multiplication by `V`.
  have hle := Lp.le_maximalMultiplication_add (E := F) (p := 2) (μ := (volume : Measure E))
    (V - g) g
  rw [sub_add_cancel] at hle
  have hdom := (le_inf hbound'.domain_le hgA.domain_le).trans hle.1
  refine ⟨_, hgA, le_inf hdom hgA.domain_le, fun u ↦ ?_⟩
  convert hbound'.norm_apply_le u using 2
  rw [LinearPMap.sub_apply, sub_eq_iff_eq_add]
  exact (hle.2 (x := ⟨u, le_inf hbound'.domain_le hgA.domain_le u.property⟩)
    (y := ⟨u, hdom u.property⟩) rfl).symm

/-- **Potentials in `L² + L^∞` whose bounded part vanishes at infinity are compact relative to
the free Hamiltonian** `H₀ = -Δ / (2m)`, for every `m ≠ 0`, in dimension less than four. -/
theorem isRelativelyCompact_maximalMultiplication_add_freeHamiltonian (hd : finrank ℝ E < 4)
    (hm : m ≠ 0) {V₂ Vb : E → ℂ} (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume)
    (hb₀ : VanishesAtInfinity Vb volume) :
    (Lp.maximalMultiplication (E := F) 2 volume (V₂ + Vb)).IsRelativelyCompact
      (freeHamiltonian F m) :=
  (((isRelativelyCompact_maximalMultiplication_of_memLp_two hd h₂).of_isRelativelyBounded
    (isRelativelyBounded_freeHamiltonian hm (1 / 2))).add
      (isRelativelyCompact_maximalMultiplication_freeHamiltonian hm hb hb₀)).mono_left
        (Lp.le_maximalMultiplication_add _ _)

/-- **The resolvents of `-Δ + V₂ + V_b` and `-Δ` differ by a compact operator** at every common
point of the resolvent sets, for real `V₂ ∈ L²` and `V_b ∈ L^∞` with `V_b` vanishing at infinity,
in dimension less than four. Both operators are self-adjoint
(`TauCeti.isSelfAdjoint_schrodingerOperator_add`), so every nonreal `z` is such a point. -/
theorem isCompactOperator_resolvent_schrodingerOperator_add_sub (hd : finrank ℝ E < 4)
    {V₂ Vb : E → ℝ} (h₂ : MemLp V₂ 2 volume) (hb : MemLp Vb ∞ volume)
    (hb₀ : VanishesAtInfinity Vb volume) {z : ℂ}
    (hz : z ∈ (freeHamiltonian (E := E) F (1 / 2)).continuousResolventSet)
    (hz' : z ∈ (schrodingerOperator F (V₂ + Vb)).continuousResolventSet) :
    IsCompactOperator
      ((schrodingerOperator F (V₂ + Vb)).resolvent z -
        (freeHamiltonian (E := E) F (1 / 2)).resolvent z) := by
  have hb₀' : VanishesAtInfinity (fun x ↦ (Vb x : ℂ)) volume :=
    hb₀.mono (.of_forall fun x ↦ (Complex.norm_real _).le)
  have h := isRelativelyCompact_maximalMultiplication_add_freeHamiltonian (F := F) hd
    one_half_pos.ne' (V₂ := fun x ↦ (V₂ x : ℂ)) (Vb := fun x ↦ (Vb x : ℂ)) h₂.ofReal hb.ofReal hb₀'
  have hV : (fun x ↦ (V₂ x : ℂ)) + (fun x ↦ (Vb x : ℂ)) = fun x ↦ ((V₂ + Vb) x : ℂ) := by
    ext x
    simp
  rw [hV] at h
  rw [schrodingerOperator_def] at hz' ⊢
  exact h.isCompactOperator_resolvent_add_sub hz hz'

end Compact

/-- **The resolvent `(c - Δ)⁻¹` is not compact** when `E` and `F` are nonzero. So the hypothesis
that `V` vanishes at infinity cannot be dropped from
`TauCeti.isCompactOperator_multiplicationOperator_comp_laplacianResolventCLM`: it fails for
`V = 1`. -/
theorem not_isCompactOperator_laplacianResolventCLM [Nontrivial E] [Nontrivial F] (hc : 0 < c) :
    ¬ IsCompactOperator (Lp.laplacianResolventCLM (E := E) F hc) := by
  intro hK
  -- `(c - Δ)⁻¹` is the resolvent of `-Δ` at `-c` up to sign, and the spectrum `[0, ∞)` of `-Δ` is
  -- uncountable.
  have h := isResolventAt_freeHamiltonian (E := E) (F := F) one_half_pos hc
  have hcount := (LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    h.mem_continuousResolventSet <| by
      rw [resolvent_freeHamiltonian_neg hc, FunLike.coe_neg]
      exact hK.neg).countable_spectrum
  rw [spectrum_freeHamiltonian one_half_pos] at hcount
  exact zero_lt_one.not_ge (Cardinal.Real.Ioo_countable_iff.1
    ((Set.countable_of_injective_of_countable_image Complex.ofReal_injective.injOn hcount).mono
      fun _ hx ↦ hx.1.le))

end TauCeti
