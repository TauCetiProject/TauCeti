/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RidgeFunction
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.MvPolynomial.Homogeneous.Vanishing
public import TauCeti.Analysis.NeuralNetwork.Shallow.Ridge.Plane
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.IntegrationByParts
import TauCeti.MeasureTheory.Integral.ClosureOnCompacts
import TauCeti.RingTheory.MvPolynomial.Polarization
import TauCeti.Topology.ContinuousMap.CompactConvergence.Polynomial

/-!
# Ridge functions with prescribed directions: the theorem of Vostrecov and Kreines

Let `E` be a finite-dimensional real inner product space with an orthonormal basis `u`, and let
`Ω ⊆ E` be a set of directions. `u.NoHomogeneousVanishingOn Ω` says that every homogeneous
polynomial in the coordinates `⟪u i, x⟫` that vanishes at every point of `Ω` is zero. The theorem
of Vostrecov and Kreines says that the linear span of ridge functions `x ↦ h ⟪a, x⟫` with `a ∈ Ω`
and continuous `h` is dense on compact sets exactly under this condition. This file proves
that the condition is necessary, and combines this
with the sufficiency criterion to obtain the full equivalence.

Let `q ≠ 0` be homogeneous of degree `m` and vanish on `Ω`. By polarization `q` is a combination
`Q x = ∑ k, c k * ⟪b k, x⟫ ^ m` of powers of linear forms. For a smooth bump `φ`, the compactly
supported smooth function `ψ = ∑ k, c k • ∂_{b k}^m φ` is orthogonal to every ridge polynomial
`s (⟪a, x⟫)` with `a ∈ Ω`: integrating by parts `m` times turns its integral against `ψ` into
`(-1)^m Q(a) ∫ s^(m) (⟪a, x⟫) φ(x) dx = 0`. By the Weierstrass theorem `ψ` is then orthogonal to
every ridge function with direction in `Ω`, and hence to uniform limits on compact sets
of finite linear combinations of these functions. But
`∫ ⟪w, x⟫^m ψ(x) dx = (-1)^m m! Q(w) ∫ φ`, so a point where `Q(w) ≠ 0` gives a power
outside the closure. The analytic part holds in every real
inner product space, after restriction to the finite-dimensional span of the `b k`.

## Main results

* `MeasureTheory.Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts_ridgeSpan`:
  a compactly supported weight orthogonal to the ridge polynomials with directions in `Ω`
  is orthogonal to every function approximated by `ridgeSpan Ω` on compact sets.
* `TauCeti.not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow`: if the form
  `Q = ∑ k, c k * ⟪b k, ·⟫ ^ m` vanishes on `Ω` and is nonzero somewhere, then `ridgeSpan Ω` is
  not dense on compact sets.
* `OrthonormalBasis.noHomogeneousVanishingOn_of_denseOnCompacts_ridgeSpan`: if `ridgeSpan Ω` is
  dense on compact sets, then `u.NoHomogeneousVanishingOn Ω` (necessity in the theorem of
  Vostrecov and Kreines).
* `OrthonormalBasis.denseOnCompacts_ridgeSpan_iff`: the theorem of Vostrecov and Kreines, that
  `ridgeSpan Ω` is dense on compact sets if and only if `u.NoHomogeneousVanishingOn Ω`.

## References

* Allan Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University
  Press, 2015: Theorem 6.2, pp. 61–63 (here with integration by parts in place of the Fourier
  transform).
* B. A. Vostrecov and M. A. Kreines, *Approximation of continuous functions by superpositions of
  plane waves*, Dokl. Akad. Nauk SSSR 140 (1961), 1237–1240.
-/

public section

open MeasureTheory LineDeriv MvPolynomial
open scoped RealInnerProductSpace Distributions Polynomial

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let `ψ` be integrable with compact support. If `∫ s(⟪a, x⟫) • ψ(x) dμ = 0` for every real
polynomial `s` and every `a ∈ Ω`, then `∫ f • ψ dμ = 0` for every `f` approximated by `ridgeSpan Ω`
uniformly on compact sets. -/
theorem _root_.MeasureTheory.Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts_ridgeSpan
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {ψ : E → F} (hψ : Integrable ψ μ)
    (hψc : HasCompactSupport ψ) {Ω : Set E}
    (hs : ∀ a ∈ Ω, ∀ s : ℝ[X], ∫ x, s.eval ⟪a, x⟫ • ψ x ∂μ = 0) {f : E → ℝ}
    (hf : f ∈ closureOnCompacts (ridgeSpan Ω : Set (E → ℝ))) : ∫ x, f x • ψ x ∂μ = 0 := by
  have hint {k : E → ℝ} (hk : Continuous k) : Integrable (fun x => k x • ψ x) μ :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_right _ _).trans (subset_tsupport ψ))).mp
      (hψ.integrableOn.continuousOn_smul_of_subset hk.continuousOn hψc
        (isClosed_tsupport ψ).measurableSet subset_rfl)
  -- the continuous functions `g` with `∫ g • ψ = 0`, a submodule containing `ridgeSpan Ω`
  let A : Submodule ℝ (E → ℝ) :=
    { carrier := {g | Continuous g ∧ ∫ x, g x • ψ x ∂μ = 0}
      add_mem' := fun {g h} hg hh => ⟨hg.1.add hh.1, by
        simp only [Pi.add_apply, add_smul]
        rw [integral_add (hint hg.1) (hint hh.1), hg.2, hh.2, add_zero]⟩
      zero_mem' := ⟨continuous_const, by simp⟩
      smul_mem' := fun r g hg => ⟨hg.1.const_smul r, by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [integral_smul, hg.2, smul_zero]⟩ }
  have hA : ridgeSpan Ω ≤ A := by
    refine ridgeSpan_le_iff.mpr fun a ha h hh => ⟨by fun_prop, ?_⟩
    -- Weierstrass: `h ∘ ⟪a, ·⟫` is a uniform limit of ridge polynomials on compact sets
    refine hψ.integral_smul_eq_zero_of_mem_closureOnCompacts hψc
      (S := Set.range fun s : ℝ[X] => fun x => s.eval ⟪a, x⟫) ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨(hint (by fun_prop)).aestronglyMeasurable, hs a ha s⟩
    · exact comp_mem_closureOnCompacts (e := fun x => ⟪a, x⟫) (by fun_prop)
        (by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩)
        (denseOnCompacts_polynomial_eval.mem_closureOnCompacts hh)
  exact hψ.integral_smul_eq_zero_of_mem_closureOnCompacts (S := (A : Set (E → ℝ))) hψc
    (fun g (hg : Continuous g ∧ _) => ⟨(hint hg.1).aestronglyMeasurable, hg.2⟩)
    (closureOnCompacts_mono (fun g hg => hA hg) hf)

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In finite dimension, a form `Q x = ∑ k, c k * ⟪b k, x⟫ ^ m` vanishing on `Ω` also vanishes
at any `w` for which `x ↦ ⟪w, x⟫ ^ m` lies in the closure of `ridgeSpan Ω` on compact sets. -/
private theorem sum_mul_inner_pow_eq_zero_of_mem_closureOnCompacts_ridgeSpan_of_finiteDimensional
    [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ] (c : κ → ℝ) (b : κ → E) (m : ℕ) {Ω : Set E}
    (hΩ : ∀ a ∈ Ω, ∑ k, c k * ⟪b k, a⟫ ^ m = 0)
    {w : E} (hw : (fun x => ⟪w, x⟫ ^ m) ∈ closureOnCompacts (ridgeSpan Ω : Set (E → ℝ))) :
    ∑ k, c k * ⟪b k, w⟫ ^ m = 0 := by
  borelize E
  set μ : Measure E := Measure.addHaar
  -- a smooth bump `φ`, and `ψ = ∑ k, c k • ∂_{b k}^m φ`
  obtain ⟨φ, -, -, hφ⟩ := TestFunction.exists_nonneg_integral_eq_one (Ω := ⊤) (n := ⊤)
    (μ := μ) isOpen_univ Set.univ_nonempty (Set.subset_univ _)
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) := ∑ k, c k • (∂_{b k})^[m] φ
  -- `∫ h(⟪a, x⟫) ψ(x) dμ = (-1)^m Q(a) ∫ h⁽ᵐ⁾(⟪a, x⟫) φ(x) dμ`
  have key {h : ℝ → ℝ} (hh : ContDiff ℝ m h) (a : E) : ∫ x, h ⟪a, x⟫ * ψ x ∂μ =
      (-1) ^ m * (∑ k, c k * ⟪b k, a⟫ ^ m) * ∫ x, iteratedDeriv m h ⟪a, x⟫ * φ x ∂μ := by
    have hi : LocallyIntegrableOn (fun x => h ⟪a, x⟫) (⊤ : TopologicalSpace.Opens E) μ :=
      (hh.continuous.comp (continuous_const.inner continuous_id)).locallyIntegrable
        |>.locallyIntegrableOn _
    simp_rw [mul_comm (h _), ← smul_eq_mul, ← Distribution.ofFun_apply hi]
    unfold ψ
    rw [map_sum]
    simp_rw [map_smul, Distribution.ofFun_apply hi, ← innerSL_apply_apply ℝ a,
      hh.integral_iterate_lineDerivOp_smul_comp_clm (innerSL ℝ a),
      smul_eq_mul, mul_comm (φ _), innerSL_apply_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm, neg_pow]
    ring
  -- Test the power at w against the differentiated bump ψ.
  have hzero := Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts_ridgeSpan (μ := μ)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) ψ.hasCompactSupport
    (fun a ha s => by
      simp only [smul_eq_mul]
      rw [key (h := fun t => s.eval t) (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) s m),
        hΩ a ha, mul_zero, zero_mul])
    hw
  simp only [smul_eq_mul] at hzero
  have hpow := key (h := (· ^ m)) (by fun_prop) w
  rw [hpow] at hzero
  simpa [Nat.descFactorial_self, integral_const_mul, hφ, Nat.factorial_ne_zero] using hzero

/-- If a form `Q x = ∑ k, c k * ⟪b k, x⟫ ^ m` vanishes on `Ω`, it also vanishes at any `w`
whose associated power lies in the compact-convergence closure of `ridgeSpan Ω`. -/
theorem sum_mul_inner_pow_eq_zero_of_mem_closureOnCompacts_ridgeSpan
    {κ : Type*} [Fintype κ] (c : κ → ℝ) (b : κ → E) (m : ℕ) {Ω : Set E}
    (hΩ : ∀ a ∈ Ω, ∑ k, c k * ⟪b k, a⟫ ^ m = 0)
    {w : E} (hw : (fun x => ⟪w, x⟫ ^ m) ∈ closureOnCompacts (ridgeSpan Ω : Set (E → ℝ))) :
    ∑ k, c k * ⟪b k, w⟫ ^ m = 0 := by
  -- Restrict to the span of the `b k`, projecting both the directions and `w`.
  let V := Submodule.span ℝ (Set.range b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have hrestrict : (fun x => ⟪V.orthogonalProjectionOnto w, x⟫ ^ m) ∈
      closureOnCompacts (ridgeSpan (V.orthogonalProjectionOnto '' Ω) : Set (V → ℝ)) := by
    have hle : ridgeSpan Ω ≤ (ridgeSpan (V.orthogonalProjectionOnto '' Ω)).comap
        (LinearMap.funLeft ℝ ℝ (Subtype.val : V → E)) :=
      ridgeSpan_le_iff.mpr fun a ha h hh => Submodule.mem_comap.mpr <| by
        convert compInner_mem_ridgeSpan (Set.mem_image_of_mem V.orthogonalProjectionOnto ha) hh
          using 1
        ext x
        simp [LinearMap.funLeft_apply]
    simpa [Function.comp_def] using comp_mem_closureOnCompacts
      (T := (ridgeSpan (V.orthogonalProjectionOnto '' Ω) : Set (V → ℝ)))
      (continuous_subtypeVal (p := fun x => x ∈ V)) (fun _ hg => hle hg) hw
  let B : κ → V := fun k => ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hproj : ∀ a ∈ V.orthogonalProjectionOnto '' Ω, ∑ k, c k * ⟪B k, a⟫ ^ m = 0 := by
    rintro _ ⟨a, ha, rfl⟩
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hΩ a ha
  simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
    sum_mul_inner_pow_eq_zero_of_mem_closureOnCompacts_ridgeSpan_of_finiteDimensional
      c B m hproj hrestrict

/-- A form vanishing on `Ω` but nonzero somewhere obstructs density of `ridgeSpan Ω`. -/
theorem not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow {κ : Type*} [Fintype κ] (c : κ → ℝ)
    (b : κ → E) (m : ℕ) {Ω : Set E} (hΩ : ∀ a ∈ Ω, ∑ k, c k * ⟪b k, a⟫ ^ m = 0)
    (hQ : ∃ w, ∑ k, c k * ⟪b k, w⟫ ^ m ≠ 0) :
    ¬ DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ)) := by
  obtain ⟨w, hw⟩ := hQ
  intro hdense
  exact hw (sum_mul_inner_pow_eq_zero_of_mem_closureOnCompacts_ridgeSpan c b m hΩ
    (w := w) (hdense.mem_closureOnCompacts (by fun_prop)))

/-- **Vostrecov–Kreines, necessity.** Let `u` be an orthonormal basis of `E`, indexed by a finite
type. If the linear span of ridge functions with directions in `Ω` is dense on compact sets, then
no nonzero homogeneous polynomial in the coordinates `⟪u i, x⟫` vanishes on `Ω`. -/
theorem _root_.OrthonormalBasis.noHomogeneousVanishingOn_of_denseOnCompacts_ridgeSpan
    {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) {Ω : Set E}
    (h : DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ))) : u.NoHomogeneousVanishingOn Ω := by
  rw [OrthonormalBasis.noHomogeneousVanishingOn_iff]
  intro m q hq hΩ
  by_contra hq0
  -- by polarization, `q` is a combination of `m`-th powers of linear forms
  have hmem : q ∈ Submodule.span ℝ
      ((fun y : ι → ℝ => (∑ i, y i • X i : MvPolynomial ι ℝ) ^ m) '' Set.univ) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ
      (fun r hr => MvPolynomial.funext fun x => by simpa using hr x trivial)]
    exact (mem_homogeneousSubmodule m q).mpr hq
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.mp hmem
  choose y _ hy using fun k => (g k).property
  have heval (x : E) : eval (fun i => ⟪u i, x⟫) q = ∑ k, c k * ⟪∑ i, y k i • u i, x⟫ ^ m := by
    simp [← hcg, ← hy, sum_inner, real_inner_smul_left]
  refine not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow c (fun k => ∑ i, y k i • u i) m
    (fun a ha => (heval a).symm.trans (hΩ a ha)) ?_ h
  by_contra! hzero
  apply hq0
  refine MvPolynomial.funext fun z => ?_
  have hcoord : (fun i => ⟪u i, ∑ i, z i • u i⟫) = z :=
    funext (u.orthonormal.inner_right_fintype z)
  rw [← hcoord, heval]
  exact hzero _

/-- **The theorem of Vostrecov and Kreines.** Let `E` be a real inner product space and let `u`
be an orthonormal basis of `E`, indexed by a finite type. For any set `Ω` of directions, the
linear span of ridge functions with directions in `Ω` is dense on compact sets if and only if no
nonzero homogeneous polynomial in the coordinates `⟪u i, x⟫` vanishes on `Ω`. -/
theorem _root_.OrthonormalBasis.denseOnCompacts_ridgeSpan_iff {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℝ E) {Ω : Set E} :
    DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ)) ↔ u.NoHomogeneousVanishingOn Ω := by
  refine ⟨u.noHomogeneousVanishingOn_of_denseOnCompacts_ridgeSpan, fun h => ?_⟩
  refine u.denseOnCompacts_ridgeSpan_of_forall_eval_eq_zero_imp_eq_zero fun q hq => ?_
  refine (u.noHomogeneousVanishingOn_iff_forall_eq_zero_of_eval_univ_smul.mp h) q ?_
  -- Every point of the union of the lines has the form `t • a` with `a ∈ Ω`.
  rintro _ ⟨t, -, a, ha, rfl⟩
  exact hq a ha t

end TauCeti
