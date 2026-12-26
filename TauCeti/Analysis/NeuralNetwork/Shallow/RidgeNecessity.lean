/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RidgeFunction
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Integral.ClosureOnCompacts
import TauCeti.RingTheory.MvPolynomial.JetPairing.LineRestriction
import TauCeti.RingTheory.MvPolynomial.Polarization
import TauCeti.Topology.ContinuousMap.CompactConvergence.Polynomial

/-!
# Ridge functions with prescribed directions: necessity of the vanishing condition

Let `E` be a finite-dimensional real inner product space with an orthonormal basis `u`, and let
`Ω ⊆ E` be a set of directions. `TauCeti.NoHomogeneousVanishingOn u Ω` says that every homogeneous
polynomial in the coordinates `⟪u i, x⟫` that vanishes at every point of `Ω` is zero. The theorem
of Vostrecov and Kreines says that the ridge functions `x ↦ h ⟪a, x⟫` with `a ∈ Ω` and `h`
continuous are dense on compact sets exactly under this condition. This file proves that the
condition is necessary.

Let `q ≠ 0` be homogeneous of degree `m` and vanish on `Ω`. By polarization `q` is a combination
`Q x = ∑ k, c k * ⟪b k, x⟫ ^ m` of powers of linear forms. For a smooth bump `φ`, the compactly
supported smooth function `ψ = ∑ k, c k • ∂_{b k}^m φ` is orthogonal to every ridge polynomial
`s (⟪a, x⟫)` with `a ∈ Ω`: integrating by parts `m` times turns its integral against `ψ` into
`(-1)^m Q(a) ∫ s^(m) (⟪a, x⟫) φ(x) dx = 0`. By the Weierstrass theorem `ψ` is then orthogonal to
every ridge function with direction in `Ω`, and hence to their uniform limits on compact sets. But
`∫ Q ψ = (-1)^m m! (∑ j, c j * Q (b j)) ∫ φ`, and `m! ∑ j, c j * Q (b j)` is the jet pairing of `q`
with itself, which is positive; so `Q` is not such a limit. The analytic part holds in every real
inner product space, after restriction to the finite-dimensional span of the `b k`.

## Main definitions

* `TauCeti.NoHomogeneousVanishingOn u Ω`: no nonzero homogeneous polynomial in the coordinates of
  `u` vanishes on `Ω`.

## Main results

* `TauCeti.noHomogeneousVanishingOn_iff`: the defining property.
* `TauCeti.integral_comp_inner_mul_lineDerivOp`,
  `TauCeti.integral_comp_inner_mul_iterate_lineDerivOp`: integration by parts of a smooth ridge
  function against a line derivative, and an iterated one, of a test function.
* `TauCeti.integral_mul_eq_zero_of_mem_closureOnCompacts_ridgeSpan`: a compactly supported weight
  orthogonal to the ridge polynomials with directions in `Ω` is orthogonal to every function
  approximated by `ridgeSpan Ω` on compact sets.
* `TauCeti.not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow`: if the form
  `Q = ∑ k, c k * ⟪b k, ·⟫ ^ m` vanishes on `Ω` and `∑ j, c j * Q (b j) ≠ 0`, then `ridgeSpan Ω` is
  not dense on compact sets.
* `OrthonormalBasis.noHomogeneousVanishingOn_of_denseOnCompacts_ridgeSpan`: if `ridgeSpan Ω` is
  dense on compact sets, then `NoHomogeneousVanishingOn u Ω` (necessity in the theorem of
  Vostrecov and Kreines).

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

/-- Let `ψ` be integrable with compact support. If `∫ s(⟪a, x⟫) ψ(x) dμ = 0` for every real
polynomial `s` and every `a ∈ Ω`, then `∫ f ψ dμ = 0` for every `f` approximated by `ridgeSpan Ω`
uniformly on compact sets. -/
theorem integral_mul_eq_zero_of_mem_closureOnCompacts_ridgeSpan [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {ψ : E → ℝ} (hψ : Integrable ψ μ)
    (hψc : HasCompactSupport ψ) {Ω : Set E}
    (hs : ∀ a ∈ Ω, ∀ s : ℝ[X], ∫ x, s.eval ⟪a, x⟫ * ψ x ∂μ = 0) {f : E → ℝ}
    (hf : f ∈ closureOnCompacts (ridgeSpan Ω : Set (E → ℝ))) : ∫ x, f x * ψ x ∂μ = 0 := by
  have hint {k : E → ℝ} (hk : Continuous k) : Integrable (fun x => k x * ψ x) μ :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right _ _).trans (subset_tsupport ψ))).mp
      (hψ.integrableOn.continuousOn_mul_of_subset hk.continuousOn hψc
        (isClosed_tsupport ψ).measurableSet subset_rfl)
  -- the continuous functions `g` with `∫ g ψ = 0`, a submodule containing `ridgeSpan Ω`
  let A : Submodule ℝ (E → ℝ) :=
    { carrier := {g | Continuous g ∧ ∫ x, g x * ψ x ∂μ = 0}
      add_mem' := fun {g h} hg hh => ⟨hg.1.add hh.1, by
        simp only [Pi.add_apply, add_mul]
        rw [integral_add (hint hg.1) (hint hh.1), hg.2, hh.2, add_zero]⟩
      zero_mem' := ⟨continuous_const, by simp⟩
      smul_mem' := fun r g hg => ⟨hg.1.const_smul r, by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_const_mul, hg.2, mul_zero]⟩ }
  have hA : ridgeSpan Ω ≤ A := by
    refine ridgeSpan_le_iff.mpr fun a ha h hh => ⟨by fun_prop, ?_⟩
    -- Weierstrass: `h ∘ ⟪a, ·⟫` is a uniform limit of ridge polynomials on compact sets
    refine integral_mul_eq_zero_of_mem_closureOnCompacts hψ hψc
      (S := Set.range fun s : ℝ[X] => fun x => s.eval ⟪a, x⟫) ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨hint (by fun_prop), hs a ha s⟩
    · exact comp_mem_closureOnCompacts (e := fun x => ⟪a, x⟫) (by fun_prop)
        (by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩)
        (denseOnCompacts_polynomial_eval.mem_closureOnCompacts hh)
  exact integral_mul_eq_zero_of_mem_closureOnCompacts (S := (A : Set (E → ℝ))) hψ hψc
    (fun g (hg : Continuous g ∧ _) => ⟨hint hg.1, hg.2⟩)
    (closureOnCompacts_mono (fun g hg => hA hg) hf)

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- No nonzero homogeneous polynomial vanishes on `Ω`: a homogeneous polynomial `q` of any degree
in the coordinates `⟪u i, x⟫` of an orthonormal basis `u` that vanishes at every point of `Ω` is
zero. -/
def NoHomogeneousVanishingOn {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E)
    (Ω : Set E) : Prop :=
  ∀ (m : ℕ) (q : MvPolynomial ι ℝ), q.IsHomogeneous m →
    (∀ a ∈ Ω, eval (fun i => ⟪u i, a⟫) q = 0) → q = 0

/-- Unfolding `NoHomogeneousVanishingOn`. -/
theorem noHomogeneousVanishingOn_iff {ι : Type*} [Fintype ι] {u : OrthonormalBasis ι ℝ E}
    {Ω : Set E} :
    NoHomogeneousVanishingOn u Ω ↔ ∀ (m : ℕ) (q : MvPolynomial ι ℝ), q.IsHomogeneous m →
      (∀ a ∈ Ω, eval (fun i => ⟪u i, a⟫) q = 0) → q = 0 :=
  Iff.rfl

section IntegrationByParts

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {U : TopologicalSpace.Opens E}

/-- **Integration by parts against a ridge function.** For a continuously differentiable
`h : ℝ → ℝ`, vectors `a` and `v`, and a test function `g`,
`∫ h(⟪a, x⟫) ∂ᵥg(x) dμ = -⟪a, v⟫ ∫ h'(⟪a, x⟫) g(x) dμ` for an additive Haar measure `μ`. -/
theorem integral_comp_inner_mul_lineDerivOp {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (a v : E)
    (g : 𝓓(U, ℝ)) :
    ∫ x, h ⟪a, x⟫ * ∂_{v} g x ∂μ = -(⟪a, v⟫ * ∫ x, deriv h ⟪a, x⟫ * g x ∂μ) := by
  have hs (x : E) : HasFDerivAt (fun y => h ⟪a, y⟫) (deriv h ⟪a, x⟫ • innerSL ℝ a) x :=
    (hh.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x (innerSL ℝ a).hasFDerivAt
  have hs' (x : E) : fderiv ℝ (fun y => h ⟪a, y⟫) x v = ⟪a, v⟫ * deriv h ⟪a, x⟫ := by
    rw [(hs x).fderiv]
    simp [mul_comm]
  have hgd : Differentiable ℝ g := g.contDiff.differentiable (by simp)
  have hg' (x : E) : ∂_{v} g x = fderiv ℝ g x v := by
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      (hgd x).lineDeriv_eq_fderiv]
  -- A nonzero test function forces `E` to be locally compact, hence finite-dimensional.
  rcases g.hasCompactSupport.eq_zero_or_locallyCompactSpace_of_addGroup g.continuous with hg0 | _
  · simp [hg', hg0]
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  have hint {k : E → ℝ} (hk : Continuous k) (G : 𝓓(U, ℝ)) : Integrable (fun x => k x * G x) μ :=
    (hk.mul G.continuous).integrable_of_hasCompactSupport G.hasCompactSupport.mul_left
  have hc : Continuous fun x => h ⟪a, x⟫ := hh.continuous.comp (by fun_prop)
  have hc' : Continuous fun x => deriv h ⟪a, x⟫ := (hh.continuous_deriv le_rfl).comp (by fun_prop)
  have hfg' := hint hc (∂_{v} g)
  simp_rw [hg'] at hfg' ⊢
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ hfg' (hint hc g)
    (fun x _ => (hs x).differentiableAt) (fun x _ => hgd x)]
  · simp_rw [hs', mul_assoc, integral_const_mul]
  · simp_rw [hs', mul_assoc]
    exact (hint hc' g).const_mul _

/-- **Repeated integration by parts against a ridge function.** For an `n` times continuously
differentiable `h : ℝ → ℝ`, vectors `a` and `v`, and a test function `g`,
`∫ h(⟪a, x⟫) ∂ᵥⁿg(x) dμ = (-⟪a, v⟫)ⁿ ∫ h⁽ⁿ⁾(⟪a, x⟫) g(x) dμ` for an additive Haar measure `μ`. -/
theorem integral_comp_inner_mul_iterate_lineDerivOp {n : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ n h)
    (a v : E) (g : 𝓓(U, ℝ)) :
    ∫ x, h ⟪a, x⟫ * (∂_{v})^[n] g x ∂μ =
      (-⟪a, v⟫) ^ n * ∫ x, iteratedDeriv n h ⟪a, x⟫ * g x ∂μ := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have h1 : ContDiff ℝ 1 (iteratedDeriv n h) := by
      rw [iteratedDeriv_eq_iterate]
      exact_mod_cast ContDiff.iterate_deriv' 1 n (by rwa [Nat.add_comm 1 n])
    rw [Function.iterate_succ_apply, ih (hh.of_le (by exact_mod_cast n.le_succ)),
      integral_comp_inner_mul_lineDerivOp h1, ← iteratedDeriv_succ, pow_succ]
    ring

end IntegrationByParts

/-- The finite-dimensional case of `not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow`, where an
additive Haar measure and smooth bump functions are available. -/
private theorem not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow_of_finiteDimensional
    [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ] (c : κ → ℝ) (b : κ → E) (m : ℕ) {Ω : Set E}
    (hΩ : ∀ a ∈ Ω, ∑ k, c k * ⟪b k, a⟫ ^ m = 0)
    (hQ : ∑ j, c j * ∑ k, c k * ⟪b k, b j⟫ ^ m ≠ 0) :
    ¬ DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ)) := by
  intro hdense
  borelize E
  set μ : Measure E := Measure.addHaar
  -- a smooth bump `φ`, and `ψ = ∑ k, c k • ∂_{b k}^m φ`
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, by simp⟩
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) := ∑ k, c k • (∂_{b k})^[m] φ
  have hint {h : E → ℝ} (hh : Continuous h) (G : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
      Integrable (fun x => h x * G x) μ :=
    (hh.mul G.continuous).integrable_of_hasCompactSupport G.hasCompactSupport.mul_left
  -- `∫ h(⟪a, x⟫) ψ(x) dμ = (-1)^m Q(a) ∫ h⁽ᵐ⁾(⟪a, x⟫) φ(x) dμ`
  have key {h : ℝ → ℝ} (hh : ContDiff ℝ m h) (a : E) : ∫ x, h ⟪a, x⟫ * ψ x ∂μ =
      (-1) ^ m * (∑ k, c k * ⟪b k, a⟫ ^ m) * ∫ x, iteratedDeriv m h ⟪a, x⟫ * φ x ∂μ := by
    have hψ (x : E) : ψ x = ∑ k, c k * ((∂_{b k})^[m] φ) x := by simp [ψ]
    simp_rw [hψ, Finset.mul_sum, mul_left_comm _ (c _)]
    rw [integral_finsetSum _ fun k _ =>
      (hint (h := fun x => h ⟪a, x⟫) (hh.continuous.comp (by fun_prop)) _).const_mul (c k)]
    simp_rw [integral_const_mul, integral_comp_inner_mul_iterate_lineDerivOp hh]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm, neg_pow]
    ring
  refine hQ ?_
  have hφ : 0 < ∫ x, φ x ∂μ := f.integral_pos
  have hzero := integral_mul_eq_zero_of_mem_closureOnCompacts_ridgeSpan (μ := μ)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) ψ.hasCompactSupport
    (fun a ha s => by
      rw [key (h := fun t => s.eval t) (by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) s m),
        hΩ a ha, mul_zero, zero_mul])
    (hdense.mem_closureOnCompacts (f := fun x => ∑ j, c j * ⟪b j, x⟫ ^ m) (by fun_prop))
  -- `∫ Q ψ dμ = (-1)^m m! (∑ j, c j * Q (b j)) ∫ φ dμ`
  have h1 (j : κ) : ∫ x, ⟪b j, x⟫ ^ m * ψ x ∂μ =
      (-1) ^ m * (∑ k, c k * ⟪b k, b j⟫ ^ m) * (m.factorial * ∫ x, φ x ∂μ) := by
    simpa [Nat.descFactorial_self, integral_const_mul] using
      key (h := (· ^ m)) (by fun_prop) (b j)
  simp_rw [Finset.sum_mul, mul_assoc] at hzero
  rw [integral_finsetSum _ fun j _ => (hint (by fun_prop) ψ).const_mul (c j)] at hzero
  simp_rw [integral_const_mul, h1] at hzero
  have hprod : (∑ j, c j * ∑ k, c k * ⟪b k, b j⟫ ^ m) *
      ((-1) ^ m * (m.factorial * ∫ x, φ x ∂μ)) = 0 := by
    rw [← hzero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact (mul_eq_zero.mp hprod).resolve_right
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (by positivity) hφ.ne'))

/-- Let `Q x = ∑ k, c k * ⟪b k, x⟫ ^ m` be a form of degree `m` in finitely many linear forms on a
real inner product space. If `Q` vanishes on `Ω` and `∑ j, c j * Q (b j) ≠ 0`, then the ridge
functions with directions in `Ω` are not dense on compact sets. -/
theorem not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow {κ : Type*} [Fintype κ] (c : κ → ℝ)
    (b : κ → E) (m : ℕ) {Ω : Set E} (hΩ : ∀ a ∈ Ω, ∑ k, c k * ⟪b k, a⟫ ^ m = 0)
    (hQ : ∑ j, c j * ∑ k, c k * ⟪b k, b j⟫ ^ m ≠ 0) :
    ¬ DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ)) := by
  -- restrict to the finite-dimensional span `V` of the `b k`, with directions projected to `V`
  intro hdense
  let V := Submodule.span ℝ (Set.range b)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  refine not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow_of_finiteDimensional (E := V) c
    (fun k => ⟨b k, Submodule.subset_span ⟨k, rfl⟩⟩) m (Ω := V.orthogonalProjectionOnto '' Ω) ?_
    (by simpa using hQ) ?_
  · rintro _ ⟨a, ha, rfl⟩
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hΩ a ha
  · refine denseOnCompacts_iff.mpr fun K hK f hf ε hε => ?_
    obtain ⟨g, hg, hfg⟩ := denseOnCompacts_iff.mp hdense (hK.image continuous_subtypeVal)
      (f := f ∘ V.orthogonalProjectionOnto)
      (hf.comp V.orthogonalProjectionOnto.continuous.continuousOn
        (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)) hε
    have hle : ridgeSpan Ω ≤ (ridgeSpan (V.orthogonalProjectionOnto '' Ω)).comap
        (LinearMap.funLeft ℝ ℝ (Subtype.val : V → E)) :=
      ridgeSpan_le_iff.mpr fun a ha h hh => Submodule.mem_comap.mpr <| by
        convert compInner_mem_ridgeSpan (Set.mem_image_of_mem V.orthogonalProjectionOnto ha) hh
          using 1
        ext x
        simp [LinearMap.funLeft_apply]
    exact ⟨g ∘ Subtype.val, hle hg, fun x hx => by simpa using hfg x ⟨x, hx, rfl⟩⟩

/-- **Vostrecov–Kreines, necessity.** Let `u` be an orthonormal basis of `E`, indexed by a finite
type. If the ridge functions with directions in `Ω` are dense on compact sets, then no nonzero
homogeneous polynomial in the coordinates `⟪u i, x⟫` vanishes on `Ω`. -/
theorem _root_.OrthonormalBasis.noHomogeneousVanishingOn_of_denseOnCompacts_ridgeSpan
    {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) {Ω : Set E}
    (h : DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ))) : NoHomogeneousVanishingOn u Ω := by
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
  have hcoord (k : Fin n) : (fun i => ⟪u i, ∑ i, y k i • u i⟫) = y k :=
    funext (u.orthonormal.inner_right_fintype (y k))
  have heval (x : E) : eval (fun i => ⟪u i, x⟫) q = ∑ k, c k * ⟪∑ i, y k i • u i, x⟫ ^ m := by
    simp [← hcg, ← hy, sum_inner, real_inner_smul_left]
  refine not_denseOnCompacts_ridgeSpan_of_sum_mul_inner_pow c (fun k => ∑ i, y k i • u i) m
    (fun a ha => (heval a).symm.trans (hΩ a ha)) ?_ h
  -- `m! ∑ j, c j * q (y j)` is the jet pairing of `q` with itself, which is positive
  simp_rw [← heval, hcoord]
  have hjet : jetPairing q (q : MvPowerSeries ι ℝ) =
      m.factorial * ∑ k, c k * eval (y k) q := by
    nth_rewrite 1 [← hcg]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← hy,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [smul_eq_C_mul, hq.jetPairing_linearForm_pow, smul_eq_mul]
    ring
  exact right_ne_zero_of_mul (hjet ▸ (jetPairing_self_pos hq0).ne')

end TauCeti
