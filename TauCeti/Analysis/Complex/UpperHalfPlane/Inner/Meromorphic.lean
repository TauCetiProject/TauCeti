/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Topology.Closure
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Meromorphic inner functions

An inner function `θ` of the upper half-plane `ℂ₊` is *meromorphic inner* when it extends to a
meromorphic function on `ℂ` (`TauCeti.IsMeromorphicInner`). The extension is unique once it is put
in Mathlib's normal form, which gives it the value `0` at its poles
(`TauCeti.IsMeromorphicInner.existsUnique_meromorphicNFOn`), so the structure of `θ` can be read
off from a function `θ` that is inner and in normal form on all of `ℂ`. For such a function (the
statement about orders only needs `θ` to be meromorphic on `ℂ`):

* `θ(z) = 1 / θ#(z)` for every `z`, where `θ#(z) = conj (θ (conj z))`
  (`TauCeti.IsUpperHalfPlaneInner.eq_inv_conj`): the function `θ θ#` is meromorphic on `ℂ` and
  equal to `|θ|² = 1` at almost every real point, hence off a discrete set;
* the order of `θ` at `conj z` is minus its order at `z`
  (`TauCeti.IsUpperHalfPlaneInner.meromorphicOrderAt_conj`), so the poles of `θ` are the
  conjugates of its zeros, with the same multiplicities;
* `θ` is analytic on the closed upper half-plane, with modulus `1` on `ℝ`
  (`TauCeti.IsUpperHalfPlaneInner.analyticAt_of_meromorphicNFOn`,
  `TauCeti.IsUpperHalfPlaneInner.norm_ofReal_eq_one`): it has neither zeros nor poles on `ℝ`.

The zeros of a meromorphic inner function in `ℂ₊` do not accumulate in `ℂ`: each compact set
contains finitely many (`TauCeti.IsMeromorphicInner.finite_zeros_inter`), and a family of zeros,
repeated at most according to multiplicity, tends to infinity
(`TauCeti.IsMeromorphicInner.tendsto_cofinite_cocompact_of_encard_le_analyticOrderAt`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace TauCeti

variable {θ φ : ℂ → ℂ}

/-- A function `θ` is **meromorphic inner** when it is inner on the upper half-plane and agrees
there with a function meromorphic on `ℂ`. -/
def IsMeromorphicInner (θ : ℂ → ℂ) : Prop :=
  IsUpperHalfPlaneInner θ ∧ ∃ Θ : ℂ → ℂ, Meromorphic Θ ∧ EqOn θ Θ upperHalfPlaneSet

/-- The defining property of a meromorphic inner function. -/
theorem isMeromorphicInner_iff : IsMeromorphicInner θ ↔
    IsUpperHalfPlaneInner θ ∧ ∃ Θ : ℂ → ℂ, Meromorphic Θ ∧ EqOn θ Θ upperHalfPlaneSet :=
  Iff.rfl

/-- Being meromorphic inner only depends on the values in the upper half-plane. -/
theorem _root_.Set.EqOn.isMeromorphicInner_iff (h : EqOn θ φ upperHalfPlaneSet) :
    IsMeromorphicInner θ ↔ IsMeromorphicInner φ := by
  rw [TauCeti.isMeromorphicInner_iff, TauCeti.isMeromorphicInner_iff, h.isUpperHalfPlaneInner_iff]
  exact and_congr_right fun _ ↦ exists_congr fun Θ ↦ and_congr_right fun _ ↦
    ⟨h.symm.trans, h.trans⟩

/-- An inner function that is itself meromorphic on `ℂ` is meromorphic inner. -/
theorem IsUpperHalfPlaneInner.isMeromorphicInner (hθ : IsUpperHalfPlaneInner θ)
    (hm : Meromorphic θ) : IsMeromorphicInner θ :=
  ⟨hθ, θ, hm, eqOn_refl _ _⟩

/-- A constant function is meromorphic inner exactly when it has modulus `1`. -/
@[simp]
theorem isMeromorphicInner_const_iff {c : ℂ} : (IsMeromorphicInner fun _ ↦ c) ↔ ‖c‖ = 1 :=
  ⟨fun h ↦ isUpperHalfPlaneInner_const_iff.1 h.1,
    fun h ↦ (isUpperHalfPlaneInner_const_iff.2 h).isMeromorphicInner (.const c)⟩

/-- The constant function `1` is meromorphic inner. -/
@[simp]
theorem isMeromorphicInner_one : IsMeromorphicInner 1 :=
  isMeromorphicInner_const_iff.2 norm_one

/-- For real `c`, the function `e^{icz}` is meromorphic inner exactly when `c ≥ 0`. -/
theorem isMeromorphicInner_cexp_iff {c : ℝ} :
    (IsMeromorphicInner fun z ↦ cexp (I * c * z)) ↔ 0 ≤ c :=
  ⟨fun h ↦ isUpperHalfPlaneInner_cexp_iff.1 h.1,
    fun h ↦ (isUpperHalfPlaneInner_cexp_iff.2 h).isMeromorphicInner fun z ↦
      AnalyticAt.meromorphicAt (by fun_prop)⟩

namespace IsMeromorphicInner

/-- A meromorphic inner function is inner. -/
theorem isUpperHalfPlaneInner (hθ : IsMeromorphicInner θ) : IsUpperHalfPlaneInner θ :=
  hθ.1

/-- **Products of meromorphic inner functions are meromorphic inner.** -/
theorem mul (hθ : IsMeromorphicInner θ) (hφ : IsMeromorphicInner φ) :
    IsMeromorphicInner (θ * φ) := by
  obtain ⟨Θ, hΘ, hθΘ⟩ := hθ.2
  obtain ⟨Φ, hΦ, hφΦ⟩ := hφ.2
  exact ⟨hθ.1.mul hφ.1, Θ * Φ, hΘ.mul hΦ, fun z hz ↦ by simp [hθΘ hz, hφΦ hz]⟩

/-- A finite product of meromorphic inner functions is meromorphic inner. -/
theorem prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsMeromorphicInner (f i)) : IsMeromorphicInner (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsMeromorphicInner (fun _ _ ↦ mul) isMeromorphicInner_one h

/-- A power of a meromorphic inner function is meromorphic inner. -/
theorem pow (hθ : IsMeromorphicInner θ) (n : ℕ) : IsMeromorphicInner (θ ^ n) := by
  simpa using prod (s := Finset.range n) fun _ _ ↦ hθ

end IsMeromorphicInner

/-! ### Inner functions in normal form on the plane -/

namespace IsUpperHalfPlaneInner

/-- An inner function that is meromorphic on `ℂ` is analytic with modulus `1` at almost every
real point. -/
theorem ae_analyticAt_and_norm_eq_one (hθ : IsUpperHalfPlaneInner θ) (hm : Meromorphic θ) :
    ∀ᵐ x : ℝ, AnalyticAt ℂ θ x ∧ ‖θ x‖ = 1 := by
  have hc := (hm.countable_compl_analyticAt.preimage ofReal_injective).ae_notMem volume
  filter_upwards [hc, hθ.ae_norm_upperHalfPlaneBoundaryFun_eq_one] with x hx h1
  have hx' : AnalyticAt ℂ θ x := by simpa using hx
  rw [upperHalfPlaneBoundaryFun_eq_of_continuousWithinAt
    hx'.continuousAt.continuousWithinAt] at h1
  exact ⟨hx', h1⟩

/-- An inner function that is meromorphic on `ℂ` satisfies `θ θ# = 1` near `0`, off `0`. -/
private theorem eventually_mul_conj_eq_one (hθ : IsUpperHalfPlaneInner θ) (hm : Meromorphic θ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), θ z * conj (θ (conj z)) = 1 := by
  have hg : Meromorphic fun z ↦ θ z * conj (θ (conj z)) - 1 :=
    (hm.mul hm.conj_conj).sub (.const 1)
  refine ((hg 0).eventually_eq_zero_or_eventually_ne_zero.resolve_right fun h ↦ ?_).mono
    fun z hz ↦ sub_eq_zero.1 hz
  -- Otherwise the identity fails at every real point near `0`, but it holds almost everywhere.
  have h0 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using continuous_ofReal.continuousAt.tendsto_nhdsNE (x := (0 : ℝ)) ofReal_injective
  obtain ⟨x, hx, hx0⟩ := (((Measure.dense_of_ae
    (hθ.ae_analyticAt_and_norm_eq_one hm)).frequently_mem_nhdsWithin
      isOpen_compl_singleton).and_eventually (h0.eventually h)).exists
  exact hx0 (by simp [mul_conj', hx.2])

/-- The order of a meromorphic inner function at `conj z` is minus its order at `z`: its poles are
the conjugates of its zeros, with the same multiplicities. -/
theorem meromorphicOrderAt_conj (hθ : IsUpperHalfPlaneInner θ) (hm : Meromorphic θ) (z : ℂ) :
    meromorphicOrderAt θ (conj z) = -meromorphicOrderAt θ z := by
  have h : θ =ᶠ[𝓝[≠] (conj z)] (conj ∘ θ ∘ conj)⁻¹ :=
    (meromorphicOn_univ.2 hm).eventuallyEq_of_isPreconnected
      (meromorphicOn_univ.2 hm.conj_conj.inv) isPreconnected_univ (mem_univ 0) (mem_univ _)
      ((hθ.eventually_mul_conj_eq_one hm).mono fun _ ↦ eq_inv_of_mul_eq_one_left)
  rw [meromorphicOrderAt_congr h, meromorphicOrderAt_inv, meromorphicOrderAt_conj_conj, conj_conj]

/-- An inner function that is meromorphic on `ℂ` does not vanish to infinite order. -/
theorem meromorphicOrderAt_ne_top (hθ : IsUpperHalfPlaneInner θ) (hm : Meromorphic θ) (z : ℂ) :
    meromorphicOrderAt θ z ≠ ⊤ := by
  obtain ⟨w, hw, hw0⟩ := hθ.exists_ne_zero
  refine hm.exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨w, ?_⟩ z
  rw [(hθ.analyticAt hw).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hw0]
  exact WithTop.zero_ne_top

/-- A meromorphic inner function has order `0` at each real point. -/
theorem meromorphicOrderAt_ofReal_eq_zero (hθ : IsUpperHalfPlaneInner θ) (hm : Meromorphic θ)
    (x : ℝ) : meromorphicOrderAt θ x = 0 := by
  have h := hθ.meromorphicOrderAt_conj hm x
  rw [conj_ofReal] at h
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hθ.meromorphicOrderAt_ne_top hm x)
  rw [← hn] at h ⊢
  norm_cast at h ⊢
  omega

/-- An inner function that is meromorphic on `ℂ` is nonzero off a discrete closed set. For a normal
form, which vanishes at its poles, this set contains the poles as well as the zeros. -/
theorem eventually_codiscrete_ne_zero (hθ : IsUpperHalfPlaneInner θ) (hm : Meromorphic θ) :
    ∀ᶠ z in codiscrete ℂ, θ z ≠ 0 :=
  hm.eventually_codiscrete_ne_zero (x := I) <|
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm I)).1 (hθ.meromorphicOrderAt_ne_top hm I)

variable (hθ : IsUpperHalfPlaneInner θ) (hm : MeromorphicNFOn θ univ)

include hθ hm

/-- **Reflection of a meromorphic inner function.** If `θ` is inner and in meromorphic normal form
on `ℂ`, then `θ(z) = 1 / conj (θ (conj z))` for every `z`. At the zeros and the poles of `θ` both
sides are `0`. -/
theorem eq_inv_conj (z : ℂ) : θ z = (conj (θ (conj z)))⁻¹ := by
  refine hm.eqOn_of_isPreconnected (g := (conj ∘ θ ∘ conj)⁻¹)
    (by rw [meromorphicNFOn_inv, meromorphicNFOn_conj_conj_iff, preimage_univ]; exact hm)
    isPreconnected_univ (mem_univ 0) ?_ (mem_univ z)
  filter_upwards [hθ.eventually_mul_conj_eq_one (meromorphicOn_univ.1 hm.meromorphicOn)] with w hw
  exact eq_inv_of_mul_eq_one_left hw

/-- A meromorphic inner function in normal form is analytic at each point of the closed upper
half-plane. -/
theorem analyticAt_of_meromorphicNFOn {z : ℂ} (hz : 0 ≤ z.im) : AnalyticAt ℂ θ z := by
  rcases hz.eq_or_lt with hz | hz
  · rw [← (hm (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      ← show (z.re : ℂ) = z from Complex.ext rfl hz,
      hθ.meromorphicOrderAt_ofReal_eq_zero (meromorphicOn_univ.1 hm.meromorphicOn)]
  · exact hθ.analyticAt hz

/-- A meromorphic inner function in normal form has modulus `1` at every real point. In particular
it has neither zeros nor poles on `ℝ`. -/
theorem norm_ofReal_eq_one (x : ℝ) : ‖θ x‖ = 1 := by
  have h0 : θ x ≠ 0 := (hm (mem_univ _)).meromorphicOrderAt_eq_zero_iff.1
    (hθ.meromorphicOrderAt_ofReal_eq_zero (meromorphicOn_univ.1 hm.meromorphicOn) x)
  have h := congrArg norm (hθ.eq_inv_conj hm x)
  rw [conj_ofReal, norm_inv, RCLike.norm_conj, ← div_eq_one_iff_eq (by simpa using h0),
    div_inv_eq_mul] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (θ x)])

end IsUpperHalfPlaneInner

/-! ### The extension of a meromorphic inner function -/

namespace IsMeromorphicInner

/-- **The meromorphic extension of a meromorphic inner function**: exactly one function in
meromorphic normal form on `ℂ` agrees with `θ` on the upper half-plane. -/
theorem existsUnique_meromorphicNFOn (hθ : IsMeromorphicInner θ) :
    ∃! Θ : ℂ → ℂ, MeromorphicNFOn Θ univ ∧ EqOn θ Θ upperHalfPlaneSet := by
  obtain ⟨Θ, hΘ, hθΘ⟩ := hθ.2
  have hΘ' : MeromorphicOn Θ univ := meromorphicOn_univ.2 hΘ
  refine ⟨toMeromorphicNFOn Θ univ, ⟨meromorphicNFOn_toMeromorphicNFOn Θ univ, fun z hz ↦ ?_⟩,
    fun Φ ⟨hΦ, hθΦ⟩ ↦ ?_⟩
  · -- `Θ` is analytic at the points of the upper half-plane, so its value there is unchanged.
    have ha : AnalyticAt ℂ Θ z := (hθΘ.isUpperHalfPlaneInner_iff.1 hθ.1).analyticAt hz
    rw [hθΘ hz, toMeromorphicNFOn_eq_toMeromorphicNFAt hΘ' (mem_univ z),
      toMeromorphicNFAt_eq_self.2 ha.meromorphicNFAt]
  · refine funext fun w ↦ hΦ.eqOn_of_isPreconnected (meromorphicNFOn_toMeromorphicNFOn Θ univ)
      isPreconnected_univ (mem_univ I) ?_ (mem_univ w)
    refine EventuallyEq.trans ?_ (hΘ'.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ I)).symm
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (isOpen_upperHalfPlaneSet.mem_nhds (x := I) (by simp))] with z hz
    rw [← hθΦ hz, hθΘ hz]

/-- Each compact subset of `ℂ` contains finitely many zeros of a meromorphic inner function in the
upper half-plane: these zeros do not accumulate, not even at a real point. -/
theorem finite_zeros_inter (hθ : IsMeromorphicInner θ) {K : Set ℂ} (hK : IsCompact K) :
    ({z : ℂ | 0 < z.im ∧ θ z = 0} ∩ K).Finite := by
  obtain ⟨Θ, hΘ, hθΘ⟩ := hθ.2
  have h := (hθΘ.isUpperHalfPlaneInner_iff.1 hθ.1).eventually_codiscrete_ne_zero hΘ
  refine (hK.finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (subset_univ K) h)).subset ?_
  exact fun z hz ↦ ⟨hz.2, by simpa [← hθΘ hz.1.1] using hz.1.2⟩

section Zeros

variable {ι : Type*} {a : ι → ℂ} (hθ : IsMeromorphicInner θ) (ha : ∀ i, 0 < (a i).im)
  (hord : ∀ z : ℂ, 0 < z.im → {i | a i = z}.encard ≤ analyticOrderAt θ z)

include hθ ha hord

/-- **The zeros of a meromorphic inner function tend to infinity**: a family of zeros in the upper
half-plane, repeated at most according to multiplicity, tends to infinity. -/
theorem tendsto_cofinite_cocompact_of_encard_le_analyticOrderAt :
    Tendsto a cofinite (cocompact ℂ) := by
  refine tendsto_cofinite_cocompact_iff.2 fun K hK ↦ ?_
  refine ((hθ.finite_zeros_inter hK).biUnion (t := fun z ↦ {i | a i = z}) fun z hz ↦ ?_).subset
    fun i hi ↦ ?_
  · exact encard_ne_top_iff.1 (ne_top_of_le_ne_top
      (hθ.isUpperHalfPlaneInner.analyticOrderAt_ne_top hz.1.1) (hord z hz.1.1))
  · refine mem_biUnion (x := a i) ⟨⟨ha i, ?_⟩, hi⟩ rfl
    refine apply_eq_zero_of_analyticOrderAt_ne_zero fun h ↦ ?_
    have h0 := hord _ (ha i)
    rw [h, nonpos_iff_eq_zero, encard_eq_zero] at h0
    exact eq_empty_iff_forall_notMem.1 h0 i rfl

/-- The conjugates `conj aᵢ` of zeros `aᵢ` of a meromorphic inner function, repeated at most
according to multiplicity, form a closed set. -/
theorem isClosed_range_conj_of_encard_le_analyticOrderAt : IsClosed (range fun i ↦ conj (a i)) :=
  (hθ.tendsto_cofinite_cocompact_of_encard_le_analyticOrderAt ha hord)
    |>.isClosed_range_conj_of_cofinite_cocompact

/-- Real points are off the closure of the conjugates of zeros `aᵢ` of a meromorphic inner function,
repeated at most according to multiplicity. -/
theorem ofReal_notMem_closure_range_conj_of_encard_le_analyticOrderAt (x : ℝ) :
    (x : ℂ) ∉ closure (range fun i ↦ conj (a i)) :=
  ofReal_notMem_closure_range_conj_of_tendsto_cofinite_cocompact (fun i ↦ (ha i).ne')
    (hθ.tendsto_cofinite_cocompact_of_encard_le_analyticOrderAt ha hord) x

end Zeros

end IsMeromorphicInner

end TauCeti
