/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.LaurentSeries
public import TauCeti.Analysis.Meromorphic.Polynomial
public import TauCeti.Analysis.Meromorphic.Pullback
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Differentiation of meromorphic germs

Differentiation makes the field of meromorphic germs at a point a differential algebra over
the scalar field, acting by constant functions. The derivative uses only values on a punctured
neighbourhood, never the value assigned to a representative at its centre. It is constructed using
`Filter.Germ.map'` and Mathlib's `Filter.EventuallyEq.nhdsNE_deriv` and `MeromorphicAt.deriv`.

The bundled `TauCeti.meromorphicGerms.derivation` supplies linearity, the Leibniz rule, and
Mathlib's inverse, quotient and integer-power rules for derivations. Its representative
formula identifies this algebraic derivative with the usual analytic derivative, and
`TauCeti.meromorphicGerms.derivation_pullback` gives the chain rule for analytic changes of
coordinate preserving punctured neighbourhoods. In characteristic zero the germs of derivative zero
are the constants (`TauCeti.meromorphicGerms.derivation_eq_zero_iff`). The Laurent expansion turns
differentiation of germs into the formal derivative
(`TauCeti.meromorphicGerms.laurentSeries_derivation`).

## References

* Otto Forster, *Lectures on Riemann Surfaces*, §1.
-/

public noncomputable section

open Filter Topology Polynomial

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {a b : 𝕜}

private def differentiate (φ : meromorphicGerms 𝕜 a) : meromorphicGerms 𝕜 a :=
  ⟨Germ.map' deriv (fun {_ _} h ↦ h.nhdsNE_deriv) φ.val, by
    obtain ⟨f, hf, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
    rw [← hφ]
    exact (Germ.map'_coe deriv (fun {_ _} h ↦ h.nhdsNE_deriv) f).symm ▸
      coe_mem_meromorphicGerms.mpr hf.deriv⟩

private theorem coe_differentiate {φ : meromorphicGerms 𝕜 a} {f : 𝕜 → 𝕜}
    (hφ : (φ : Germ (𝓝[≠] a) 𝕜) = f) :
    ((differentiate φ : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
      (deriv f : Germ (𝓝[≠] a) 𝕜) :=
  (congrArg (Germ.map' deriv (fun {_ _} h ↦ h.nhdsNE_deriv)) hφ).trans
    (Germ.map'_coe deriv (fun {_ _} h ↦ h.nhdsNE_deriv) f)

private theorem differentiate_mk {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) :
    differentiate (mk f hf) = mk (deriv f) hf.deriv :=
  Subtype.ext ((coe_differentiate (coe_mk f hf)).trans (coe_mk (deriv f) hf.deriv).symm)

/-- Differentiation of meromorphic germs, as a `𝕜`-derivation, where scalars act by
constant functions. -/
def derivation : Derivation 𝕜 (meromorphicGerms 𝕜 a) (meromorphicGerms 𝕜 a) where
  toFun := differentiate
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_mk φ
    obtain ⟨g, hg, rfl⟩ := exists_mk ψ
    simp only [← mk_add, differentiate_mk, mk_eq_mk_iff]
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    exact deriv_add hfz.differentiableAt hgz.differentiableAt
  map_smul' c φ := by
    obtain ⟨f, hf, rfl⟩ := exists_mk φ
    simp only [← mk_smul, differentiate_mk, mk_eq_mk_iff]
    exact .of_forall fun z ↦ deriv_const_smul_field c f
  map_one_eq_zero' := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← mk_one, differentiate_mk, ← mk_zero,
      mk_eq_mk_iff]
    exact .of_forall fun z ↦ deriv_const z (1 : 𝕜)
  leibniz' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_mk φ
    obtain ⟨g, hg, rfl⟩ := exists_mk ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, ← mk_mul, ← mk_add,
      differentiate_mk, mk_eq_mk_iff]
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    rw [deriv_mul hfz.differentiableAt hgz.differentiableAt]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring

/-- The underlying punctured germ of the derivative is obtained by differentiating any
representative. No value at the centre is used. -/
theorem coe_derivation {φ : meromorphicGerms 𝕜 a} {f : 𝕜 → 𝕜}
    (hφ : (φ : Germ (𝓝[≠] a) 𝕜) = f) :
    ((derivation φ : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
      (deriv f : Germ (𝓝[≠] a) 𝕜) :=
  coe_differentiate hφ

/-- Differentiation on the germ field agrees with differentiation of meromorphic functions. -/
@[simp]
theorem derivation_mk {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) :
    derivation (mk f hf) = mk (deriv f) hf.deriv :=
  differentiate_mk hf

/-- The coordinate germ has derivative one. In particular differentiation on the germ field
is nonzero. -/
@[simp]
theorem derivation_coordinate :
    derivation (coordinate a) = 1 := by
  rw [coordinate_eq_mk a, derivation_mk, ← mk_one, mk_eq_mk_iff]
  exact .of_forall fun z ↦ by simp

/-- Iterated differentiation on the germ field agrees with the iterated derivative of meromorphic
functions. -/
@[simp]
theorem iterate_derivation_mk {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) (n : ℕ) :
    derivation^[n] (mk f hf) =
      mk (iteratedDeriv n f)
        (by simpa only [iteratedDeriv_eq_iterate] using hf.iterated_deriv) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, derivation_mk, iteratedDeriv_succ]

/-- Differentiation of polynomial germs is the formal derivative of polynomials. -/
@[simp]
theorem derivation_ofPolynomial {k : Type*} [CommSemiring k] [Algebra k 𝕜] (P : k[X]) :
    derivation (ofPolynomial k a P) = ofPolynomial k a (Polynomial.derivative P) := by
  simp only [ofPolynomial_eq_mk, derivation_mk, mk_eq_mk_iff]
  exact .of_forall fun z ↦ P.deriv_aeval

/-- In characteristic zero, the meromorphic germs with derivative zero are the constants. -/
theorem derivation_eq_zero_iff [CharZero 𝕜] {φ : meromorphicGerms 𝕜 a} :
    derivation φ = 0 ↔ ∃ c, algebraMap 𝕜 _ c = φ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨c, rfl⟩; exact derivation.map_algebraMap c⟩
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  have hd : deriv f =ᶠ[𝓝[≠] a] 0 := by
    rwa [derivation_mk, ← mk_zero, mk_eq_mk_iff] at h
  by_cases h0 : meromorphicOrderAt f a = 0
  · -- A germ of order zero has a limit `c`, and subtracting `c` makes the order positive.
    obtain ⟨c, -, hc⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hf).2 h0
    have hfc : MeromorphicAt (fun z ↦ f z - c) a := hf.sub (.const c a)
    refine ⟨c, ?_⟩
    rw [← mk_const, mk_eq_mk_iff]
    have := eventuallyEq_zero_of_deriv_eventuallyEq_zero_of_meromorphicOrderAt_ne_zero
      (by simpa [deriv_sub_const_fun] using hd)
      ((tendsto_zero_iff_meromorphicOrderAt_pos hfc).1 (by simpa using hc.sub_const c)).ne'
    filter_upwards [this] with z hz using (sub_eq_zero.1 hz).symm
  · refine ⟨0, ?_⟩
    rw [map_zero, ← mk_zero, mk_eq_mk_iff]
    exact
      (eventuallyEq_zero_of_deriv_eventuallyEq_zero_of_meromorphicOrderAt_ne_zero hd h0).symm

/-- The chain rule on meromorphic germ fields. Pullback by an analytic coordinate map
intertwines differentiation up to multiplication by its derivative germ. -/
theorem derivation_pullback (g : 𝕜 → 𝕜) (hg : AnalyticAt 𝕜 g a) (hga : g a = b)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] b)) (φ : meromorphicGerms 𝕜 b) :
    derivation (pullback g hg hga ht φ) =
      pullback g hg hga ht (derivation φ) * mk (deriv g) hg.meromorphicAt.deriv := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  simp only [pullback_mk, derivation_mk, ← mk_mul, mk_eq_mk_iff]
  filter_upwards [ht.eventually hf.eventually_analyticAt,
    nhdsWithin_le_nhds hg.eventually_analyticAt] with z hfz hgz
  exact deriv_comp z hfz.differentiableAt hgz.differentiableAt

/-- The Laurent expansion of the derivative of a meromorphic germ is the formal derivative of its
Laurent expansion. -/
@[simp]
theorem laurentSeries_derivation (φ : meromorphicGerms 𝕜 a) :
    laurentSeries a (derivation φ) = _root_.LaurentSeries.derivative 𝕜 (laurentSeries a φ) := by
  -- Both sides satisfy the Leibniz rule and agree on germs of analytic functions.
  have han {ψ : meromorphicGerms 𝕜 a} (hψ : 0 ≤ order ψ) :
      laurentSeries a (derivation ψ) = laurentSeriesDerivation 𝕜 (laurentSeries a ψ) := by
    obtain ⟨h, hh, rfl⟩ := order_nonneg_iff_exists_analyticAt.1 hψ
    rw [derivation_mk, laurentSeries_mk_of_analyticAt hh.deriv, laurentSeries_mk_of_analyticAt hh,
      laurentSeriesDerivation_apply, ← PowerSeries.coe_derivative, derivative_taylorSeries hh]
  have hmul (φ ψ : meromorphicGerms 𝕜 a) := (laurentSeriesDerivation 𝕜).leibniz
    (laurentSeries a φ) (laurentSeries a ψ)
  rw [← laurentSeriesDerivation_apply]
  obtain ⟨N, hN⟩ := (eventually_order_coordinate_pow_mul_nonneg φ).exists
  have hc : 0 ≤ order (coordinate a ^ N) := by
    rw [← zpow_natCast, order_coordinate_zpow]
    exact_mod_cast N.cast_nonneg
  have h1 := han hN
  rw [Derivation.leibniz, map_add, map_mul, hmul] at h1
  simp only [smul_eq_mul, map_mul, han hc, add_left_inj] at h1
  exact mul_left_cancel₀ ((_root_.map_ne_zero _).2 (pow_ne_zero N (coordinate_ne_zero a))) h1

end TauCeti.meromorphicGerms
