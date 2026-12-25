/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Order.Hereditary
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.Order.Star.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Cutdown
import TauCeti.Analysis.CStarAlgebra.Ideal
import TauCeti.Analysis.CStarAlgebra.RieszDecomposition
import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Basic

/-!
# The Pedersen ideal of a C⋆-algebra

The Pedersen ideal `TauCeti.pedersenIdeal A` of a (possibly nonunital) C⋆-algebra `A` is the
intersection of all dense two-sided ideals of `A`. It is itself dense
(`TauCeti.dense_pedersenIdeal`), so it is the smallest dense two-sided ideal of `A`
(`TauCeti.isLeast_pedersenIdeal`). It is generated, as a two-sided ideal, by the elements
`cfcₙ f a` with `0 ≤ a` and `f` vanishing on a neighbourhood of `0`
(`TauCeti.pedersenIdeal_eq_span`). It contains every self-adjoint or normal element whose
quasispectrum does not accumulate at `0`
(`TauCeti.mem_pedersenIdeal_of_eventually_notMem_quasispectrum`), in particular every projection
(`IsStarProjection.mem_pedersenIdeal`). It is hereditary (`TauCeti.isHereditary_pedersenIdeal`):
if `0 ≤ b ≤ a` and `a` lies in the Pedersen ideal, so does `b`. In a unital C⋆-algebra it is the
whole algebra (`TauCeti.pedersenIdeal_eq_top`).

The key step is that every dense two-sided ideal `I` contains `cfcₙ f a` whenever `f` vanishes on
`{t | ‖t‖ < ε}` (`TwoSidedIdeal.cfcₙ_mem_of_dense`). With `ψ t = star t / max (‖t‖², ε²)` one has
`f t * (ψ t * t) = f t` and `‖ψ t‖ ≤ ε⁻¹`. Choose `b ∈ I` with `‖a - b‖ < ε` and put
`z = ψ(a) (b - a)`, so that `‖z‖ < 1` and `f(a) + f(a) z = f(a) ψ(a) b ∈ I`. Since `z` is
quasiregular, `f(a)` lies in `I`.

Heredity rests on right units. Each generator `cfcₙ f a` is `u K K v` for a self-adjoint `K` with
`K e = K` for some `e` in the Pedersen ideal: `K` is `cfcₙ χ a` for a cutoff `χ` that is `1` where
`f` does not vanish. Polarizing, every `a` in the Pedersen ideal has `a + a⋆ ≤ ∑ₖ yₖ yₖ⋆` for
finitely many `yₖ` with right units `eₖ` in the Pedersen ideal. If `0 ≤ b ≤ a`, the
noncommutative Riesz decomposition (`TauCeti.exists_star_mul_self_eq_sum_of_mul_star_self_le_sum`)
gives `b = ∑ₖ tₖ tₖ⋆` with `tₖ⋆ tₖ ≤ yₖ⋆ yₖ`. As `eₖ` is a right unit of `yₖ⋆ yₖ`, it is one of
`tₖ` (`StarOrderedRing.mul_eq_self_of_star_mul_self_le`), and `tₖ tₖ⋆ = tₖ eₖ tₖ⋆` lies in the
Pedersen ideal.

The Pedersen ideal is functorial: every `⋆`-homomorphism `φ : A → B` maps `pedersenIdeal A` into
`pedersenIdeal B` (`TauCeti.pedersenIdeal_le_comap`), and onto it when `φ` has dense range
(`TauCeti.map_pedersenIdeal`). Applied to the inclusion of a closed `⋆`-subalgebra `B` of `A`, the
first gives `Ped(B) ⊆ Ped(A) ∩ B` (`TauCeti.pedersenIdeal_le_comap_subtype`); applied to the
quotient map `A → A ⧸ J` by a closed ideal, the second says that the image of `Ped(A)` is
`Ped(A ⧸ J)` (`TauCeti.map_mk_pedersenIdeal`).

## Main declarations

* `TwoSidedIdeal.cfcₙ_mem_of_dense`: a dense two-sided ideal of a Banach algebra with an isometric
  nonunital continuous functional calculus contains `cfcₙ f a` for every `f` vanishing near `0`.
* `TauCeti.pedersenIdeal`: the Pedersen ideal, with `TauCeti.mem_pedersenIdeal`,
  `TauCeti.pedersenIdeal_le_of_dense`, `TauCeti.dense_pedersenIdeal` and
  `TauCeti.isLeast_pedersenIdeal`.
* `TauCeti.cfcₙ_mem_pedersenIdeal` and `TauCeti.pedersenIdeal_eq_span`: its generators.
* `TauCeti.mem_pedersenIdeal_of_eventually_notMem_quasispectrum` and
  `IsStarProjection.mem_pedersenIdeal`: elements with `0` isolated in their quasispectrum, and
  projections.
* `TauCeti.isHereditary_pedersenIdeal`: heredity.
* `TauCeti.pedersenIdeal_eq_top`: the unital case.
* `TauCeti.pedersenIdeal_le_comap` and `TauCeti.map_pedersenIdeal`: functoriality, with the
  special cases `TauCeti.pedersenIdeal_le_comap_subtype` for closed `⋆`-subalgebras and
  `TauCeti.map_mk_pedersenIdeal` for quotients.

## References

* G. K. Pedersen, *Measure theory for C⋆-algebras*, Math. Scand. 19 (1966), 131–145.
* G. K. Pedersen, *C⋆-Algebras and their Automorphism Groups*, Theorem 5.6.1.
* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  II.5.2.4 and II.5.2.5.
-/

public section

open Filter Topology
open scoped CStarAlgebra

namespace TwoSidedIdeal

/-- For `ε > 0`, the function `ψ t = star t / max (‖t‖², ε²)` is continuous, vanishes at `0`, is
bounded by `ε⁻¹`, and inverts `t` wherever `ε ≤ ‖t‖`. -/
private theorem exists_inv_cutoff {𝕜 : Type*} [RCLike 𝕜] {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝕜 → 𝕜, Continuous ψ ∧ ψ 0 = 0 ∧ (∀ t, ‖ψ t‖ ≤ ε⁻¹) ∧ ∀ t, ε ≤ ‖t‖ → ψ t * t = 1 := by
  set m : 𝕜 → ℝ := fun t => max (‖t‖ ^ 2) (ε ^ 2)
  have hm_pos (t : 𝕜) : 0 < m t := lt_max_of_lt_right (by positivity)
  refine ⟨fun t => ((m t : ℝ) : 𝕜)⁻¹ * star t,
    ((RCLike.continuous_ofReal.comp ((continuous_norm.pow 2).max continuous_const)).inv₀
      fun t => RCLike.ofReal_ne_zero.mpr (hm_pos t).ne').mul continuous_star,
    by simp, fun t => ?_, fun t hεt => ?_⟩
  · have hle : ‖t‖ * ε ≤ m t := by
      nlinarith [le_max_left (‖t‖ ^ 2) (ε ^ 2), le_max_right (‖t‖ ^ 2) (ε ^ 2), norm_nonneg t]
    simpa [abs_of_pos (hm_pos t), inv_mul_le_iff₀ (hm_pos t), le_mul_inv_iff₀ hε] using hle
  · have hmt : m t = ‖t‖ ^ 2 := max_eq_left (pow_le_pow_left₀ hε.le hεt 2)
    have ht0 : t ≠ 0 := norm_pos_iff.mp (hε.trans_le hεt)
    simp [hmt, mul_assoc, RCLike.star_def, RCLike.conj_mul, ht0]

variable {𝕜 A : Type*} {p : A → Prop} [RCLike 𝕜] [NonUnitalNormedRing A] [CompleteSpace A]
  [StarRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalIsometricContinuousFunctionalCalculus 𝕜 A p]

/-- A dense two-sided ideal of a Banach algebra with an isometric nonunital continuous functional
calculus contains `cfcₙ f a` for every function `f` vanishing on a neighbourhood of `0`. -/
theorem cfcₙ_mem_of_dense {I : TwoSidedIdeal A} (hI : Dense (I : Set A)) {f : 𝕜 → 𝕜}
    (hf : f =ᶠ[𝓝 0] 0) (a : A) : cfcₙ f a ∈ I := by
  by_cases ha : p a
  swap
  · rw [cfcₙ_apply_of_not_predicate a ha]
    exact I.zero_mem
  by_cases hfc : ContinuousOn f (quasispectrum 𝕜 a)
  swap
  · rw [cfcₙ_apply_of_not_continuousOn a hfc]
    exact I.zero_mem
  obtain ⟨ε, hε, hfε⟩ := Metric.eventually_nhds_iff.mp hf
  obtain ⟨ψ, hψ_cont, hψ0, hψ_norm, hψ_inv⟩ := exists_inv_cutoff (𝕜 := 𝕜) hε
  have hfψ (t : 𝕜) : f t * (ψ t * t) = f t := by
    by_cases ht : ‖t‖ < ε
    · simp [hfε (by simpa using ht)]
    · rw [hψ_inv t (not_lt.mp ht), mul_one]
  set x := cfcₙ f a with hx
  set u := cfcₙ ψ a
  have hxu : x * (u * a) = x := by
    have hf0 : f 0 = 0 := hf.self_of_nhds
    have hua : u * a = cfcₙ (fun t => ψ t * t) a := by
      rw [cfcₙ_mul ψ (fun t => t) a hψ_cont.continuousOn hψ0, cfcₙ_id' 𝕜 a]
    rw [hua, hx, ← cfcₙ_mul f (fun t => ψ t * t) a hfc hf0
      (hψ_cont.mul continuous_id).continuousOn (by simp [hψ0])]
    exact cfcₙ_congr fun t _ => hfψ t
  have hu_norm : ‖u‖ ≤ ε⁻¹ := norm_cfcₙ_le fun t _ => hψ_norm t
  obtain ⟨b, hbI, hab⟩ := Metric.mem_closure_iff.mp (hI.closure_eq ▸ Set.mem_univ a) ε hε
  -- `z = ψ(a) (b - a)` has norm less than one, and `x + x z = x ψ(a) b` lies in `I`.
  set z := u * (b - a) with hz
  have hz_norm : ‖z‖ < 1 := by
    calc ‖z‖ ≤ ‖u‖ * ‖b - a‖ := norm_mul_le _ _
      _ ≤ ε⁻¹ * ‖b - a‖ := by gcongr
      _ < ε⁻¹ * ε := by
        gcongr
        rwa [← dist_eq_norm, dist_comm]
      _ = 1 := inv_mul_cancel₀ hε.ne'
  have hmem : x + x * z ∈ I := by
    have : x + x * z = x * (u * b) := by
      rw [hz, mul_sub, mul_sub, hxu]
      abel
    rw [this]
    exact I.mul_mem_left _ _ (I.mul_mem_left _ _ hbI)
  -- Undo the factor `1 + z` with the quasi-inverse `y` of `z`.
  obtain ⟨y, hy, -⟩ := isQuasiregular_iff.mp (IsQuasiregular.of_norm_lt_one hz_norm)
  have hxy : x = (x + x * z) + (x + x * z) * y := by
    calc x = x + x * (y + z + z * y) := by rw [hy, mul_zero, add_zero]
      _ = (x + x * z) + (x + x * z) * y := by noncomm_ring
  rw [hxy]
  exact I.add_mem hmem (I.mul_mem_right _ _ hmem)

end TwoSidedIdeal

namespace TauCeti

section NonUnital

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The **Pedersen ideal** of a C⋆-algebra `A`: the intersection of all dense two-sided ideals of
`A`. It is itself dense (`TauCeti.dense_pedersenIdeal`), so it is the smallest dense two-sided
ideal of `A` (`TauCeti.isLeast_pedersenIdeal`). -/
def pedersenIdeal : TwoSidedIdeal A :=
  sInf {I : TwoSidedIdeal A | Dense (I : Set A)}

variable {A}

/-- An element lies in the Pedersen ideal exactly when it lies in every dense two-sided ideal. -/
theorem mem_pedersenIdeal {x : A} :
    x ∈ pedersenIdeal A ↔ ∀ I : TwoSidedIdeal A, Dense (I : Set A) → x ∈ I :=
  TwoSidedIdeal.mem_sInf (R := A)

/-- Every dense two-sided ideal contains the Pedersen ideal. -/
theorem pedersenIdeal_le_of_dense {I : TwoSidedIdeal A} (hI : Dense (I : Set A)) :
    pedersenIdeal A ≤ I :=
  sInf_le hI

/-- The Pedersen ideal contains `cfcₙ f a` for every function `f` vanishing on a neighbourhood
of `0`; this applies both to the real functional calculus of self-adjoint elements and to the
complex functional calculus of normal elements. -/
theorem cfcₙ_mem_pedersenIdeal {𝕜 : Type*} {p : A → Prop} [RCLike 𝕜] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalIsometricContinuousFunctionalCalculus 𝕜 A p] {f : 𝕜 → 𝕜} (hf : f =ᶠ[𝓝 0] 0)
    (a : A) : cfcₙ f a ∈ pedersenIdeal A :=
  mem_pedersenIdeal.mpr fun _ hI => TwoSidedIdeal.cfcₙ_mem_of_dense hI hf a

/-- The Pedersen ideal contains every element `a` of the domain of the continuous functional
calculus (a self-adjoint or a normal element) whose quasispectrum does not accumulate at `0`. -/
theorem mem_pedersenIdeal_of_eventually_notMem_quasispectrum {𝕜 : Type*} {p : A → Prop}
    [RCLike 𝕜] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalIsometricContinuousFunctionalCalculus 𝕜 A p] {a : A} (ha : p a)
    (h : ∀ᶠ t in 𝓝[≠] (0 : 𝕜), t ∉ quasispectrum 𝕜 a) : a ∈ pedersenIdeal A := by
  obtain ⟨ε, hε, hεa⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  classical
  -- `a = cfcₙ f a` for the function `f` that is `0` on the `ε`-ball and the identity outside.
  have hf : (fun t : 𝕜 ↦ if ‖t‖ < ε then 0 else t) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) hε] with t ht
    simp [mem_ball_zero_iff.mp ht]
  have := cfcₙ_mem_pedersenIdeal hf a
  rwa [cfcₙ_congr (g := id) fun t ht ↦ ?_, cfcₙ_id 𝕜 a ha] at this
  by_cases htε : ‖t‖ < ε
  · by_cases ht0 : t = 0
    · simp [ht0]
    · exact absurd ht (hεa (by simpa using htε) ht0)
  · simp [htε]

/-- Every projection of a C⋆-algebra lies in its Pedersen ideal. -/
theorem _root_.IsStarProjection.mem_pedersenIdeal {e : A} (he : IsStarProjection e) :
    e ∈ pedersenIdeal A := by
  have hfin : (quasispectrum ℝ e).Finite := ((Set.finite_singleton (1 : ℝ)).insert 0).subset
    (isStarProjection_iff_quasispectrum_subset_and_isSelfAdjoint.mp he).1
  exact mem_pedersenIdeal_of_eventually_notMem_quasispectrum he.isSelfAdjoint
    (hfin.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0))

/-- The two-sided ideal generated by the elements `cfcₙ f a` with `0 ≤ a` and `f` vanishing near
`0` is dense. -/
private theorem dense_span_cfcₙ [PartialOrder A] [StarOrderedRing A] :
    Dense ((TwoSidedIdeal.span
      {x | ∃ (f : ℝ → ℝ) (a : A), 0 ≤ a ∧ f =ᶠ[𝓝 0] 0 ∧ cfcₙ f a = x} : TwoSidedIdeal A) :
      Set A) := by
  set J := (TwoSidedIdeal.span
    {x | ∃ (f : ℝ → ℝ) (a : A), 0 ≤ a ∧ f =ᶠ[𝓝 0] 0 ∧ cfcₙ f a = x}).topologicalClosure
  have : IsClosed (J : Set A) := TwoSidedIdeal.isClosed_topologicalClosure _
  -- The closure `J` contains every positive element, hence their complex span, which is `A`.
  have hpos {a : A} (ha : 0 ≤ a) : a ∈ J := by
    refine TwoSidedIdeal.mem_topologicalClosure.mpr (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    have hf : (fun t : ℝ ↦ max (t - ε / 2) 0) =ᶠ[𝓝 0] 0 := by
      filter_upwards [Iio_mem_nhds (half_pos hε)] with t ht
      simp [sub_nonpos.mpr ht.le]
    exact ⟨_, TwoSidedIdeal.subset_span ⟨_, a, ha, hf, rfl⟩, (dist_eq_norm a _).trans_lt
      ((norm_sub_cfcₙ_max_sub_zero_le ha (half_pos hε).le).trans_lt (half_lt_self hε))⟩
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun a => ?_)
  have ha : a ∈ Submodule.span ℂ {a : A | 0 ≤ a} :=
    CStarAlgebra.span_nonneg (A := A) ▸ Submodule.mem_top
  have haJ : a ∈ J := by
    induction ha using Submodule.span_induction with
    | mem x hx => exact hpos hx
    | zero => exact J.zero_mem
    | add x y _ _ hx hy => exact J.add_mem hx hy
    | smul c x _ hx => exact J.smul_mem_of_isClosed c hx
  exact TwoSidedIdeal.mem_topologicalClosure.mp haJ

/-- The Pedersen ideal is generated, as a two-sided ideal, by the elements `cfcₙ f a` with
`0 ≤ a` and `f` vanishing on a neighbourhood of `0`. -/
theorem pedersenIdeal_eq_span [PartialOrder A] [StarOrderedRing A] :
    pedersenIdeal A = TwoSidedIdeal.span
      {x | ∃ (f : ℝ → ℝ) (a : A), 0 ≤ a ∧ f =ᶠ[𝓝 0] 0 ∧ cfcₙ f a = x} := by
  refine le_antisymm (pedersenIdeal_le_of_dense dense_span_cfcₙ) (TwoSidedIdeal.span_le.mpr ?_)
  rintro _ ⟨f, a, -, hf, rfl⟩
  exact cfcₙ_mem_pedersenIdeal hf a

/-- The Pedersen ideal is dense. -/
theorem dense_pedersenIdeal : Dense (pedersenIdeal A : Set A) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  rw [pedersenIdeal_eq_span]
  exact dense_span_cfcₙ

/-- The Pedersen ideal is the smallest dense two-sided ideal. -/
theorem isLeast_pedersenIdeal :
    IsLeast {I : TwoSidedIdeal A | Dense (I : Set A)} (pedersenIdeal A) :=
  ⟨dense_pedersenIdeal, fun _ hI => pedersenIdeal_le_of_dense hI⟩

/-! ### Heredity -/

/-- The cutoff `t ↦ min 1 (max 0 (|t| / δ - 1))`, which vanishes on `[-δ, δ]` and is `1` outside
`(-2δ, 2δ)`. -/
private noncomputable def cutoff (δ t : ℝ) : ℝ := min 1 (max 0 (|t| / δ - 1))

private theorem continuous_cutoff (δ : ℝ) : Continuous (cutoff δ) := by
  unfold cutoff
  fun_prop

private theorem cutoff_eq_zero {δ t : ℝ} (ht : |t| ≤ δ) : cutoff δ t = 0 := by
  rw [cutoff, max_eq_left (sub_nonpos.mpr (div_le_one_of_le₀ ht ((abs_nonneg t).trans ht))),
    min_eq_right zero_le_one]

private theorem cutoff_eq_one {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ |t|) : cutoff δ t = 1 :=
  min_eq_left <| le_max_of_le_right <| by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith

private theorem cutoff_eventuallyEq_zero (δ : ℝ) : cutoff δ =ᶠ[𝓝 0] 0 := by
  rcases le_or_gt δ 0 with hδ | hδ
  · -- For `δ ≤ 0`, `|t| / δ ≤ 0`, so the cutoff vanishes everywhere.
    have h (t : ℝ) : |t| / δ - 1 ≤ 0 := by
      linarith [div_nonpos_of_nonneg_of_nonpos (abs_nonneg t) hδ]
    exact Filter.Eventually.of_forall fun t ↦ by
      rw [Pi.zero_apply, cutoff, max_eq_left (h t), min_eq_right zero_le_one]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    exact cutoff_eq_zero (by simpa using (mem_ball_zero_iff.mp ht).le)

/-- Every generator `cfcₙ f a` of the Pedersen ideal is `u * K * K * v` for a self-adjoint `K` with
a right unit in the Pedersen ideal: take `K = cfcₙ χ a` for a cutoff `χ` that is `1` where `f` does
not vanish, and `v = cfcₙ χ' a` for a wider cutoff `χ'` with `χ χ' = χ`. -/
private theorem exists_cfcₙ_eq_mul_mul_mul {f : ℝ → ℝ} (hf : f =ᶠ[𝓝 0] 0) (a : A) :
    ∃ u K v : A, IsSelfAdjoint K ∧ (∃ e ∈ pedersenIdeal A, K * e = K) ∧
      cfcₙ f a = u * K * K * v := by
  obtain ⟨δ', hδ', hf'⟩ := Metric.eventually_nhds_iff.mp hf
  set δ := δ' / 2
  have hδ : 0 < δ := half_pos hδ'
  have h0 (ε : ℝ) : cutoff ε 0 = 0 := (cutoff_eventuallyEq_zero ε).eq_of_nhds
  have hχ := (continuous_cutoff δ).continuousOn (s := quasispectrum ℝ a)
  have hχ' := (continuous_cutoff (δ / 2)).continuousOn (s := quasispectrum ℝ a)
  -- The two cutoffs: `χ χ' = χ`.
  have hmul (t : ℝ) : cutoff δ t * cutoff (δ / 2) t = cutoff δ t := by
    rcases le_or_gt |t| δ with ht | ht
    · rw [cutoff_eq_zero ht, zero_mul]
    · rw [cutoff_eq_one (half_pos hδ) (by linarith), mul_one]
  have hKe : cfcₙ (cutoff δ) a * cfcₙ (cutoff (δ / 2)) a = cfcₙ (cutoff δ) a := by
    rw [← cfcₙ_mul _ _ a hχ (h0 δ) hχ' (h0 _)]
    exact cfcₙ_congr fun t _ ↦ hmul t
  refine ⟨cfcₙ f a, cfcₙ (cutoff δ) a, cfcₙ (cutoff (δ / 2)) a, cfcₙ_predicate _ a,
    ⟨_, cfcₙ_mem_pedersenIdeal (cutoff_eventuallyEq_zero _) a, hKe⟩, ?_⟩
  by_cases hfc : ContinuousOn f (quasispectrum ℝ a)
  · have hf0 : f 0 = 0 := hf' (by simpa using hδ')
    have hft {t : ℝ} (ht : |t| < 2 * δ) : f t = 0 :=
      hf' (by rwa [Real.dist_eq, sub_zero, show δ' = 2 * δ by ring])
    rw [mul_assoc (cfcₙ f a * cfcₙ (cutoff δ) a), hKe, ← cfcₙ_mul f (cutoff δ) a hfc hf0 hχ
      (h0 δ), ← cfcₙ_mul (fun t ↦ f t * cutoff δ t) (cutoff δ) a (hfc.mul hχ) (by simp [hf0])
        hχ (h0 δ)]
    refine cfcₙ_congr fun t _ ↦ ?_
    rcases lt_or_ge |t| (2 * δ) with ht | ht
    · rw [hft ht, zero_mul, zero_mul]
    · rw [cutoff_eq_one hδ ht, mul_one, mul_one]
  · simp [cfcₙ_apply_of_not_continuousOn a hfc]

section Hereditary

variable [PartialOrder A] [StarOrderedRing A]

/-- The elements `y y⋆` for which `y` has a right unit in the Pedersen ideal. -/
private def unitSquares : Set A :=
  {w | ∃ y e : A, e ∈ pedersenIdeal A ∧ y * e = y ∧ y * star y = w}

/-- For `a` in the Pedersen ideal, `±(a + a⋆)` is dominated by a finite sum of elements `y y⋆`
for which `y` has a right unit in the Pedersen ideal. -/
private theorem exists_le_of_mem_pedersenIdeal {a : A} (ha : a ∈ pedersenIdeal A) :
    ∃ c ∈ AddSubmonoid.closure (unitSquares (A := A)), a + star a ≤ c ∧ -(a + star a) ≤ c := by
  set T : Set A := {z | ∃ u K v : A, IsSelfAdjoint K ∧ (∃ e ∈ pedersenIdeal A, K * e = K) ∧
    z = u * K * K * v}
  have hT : a ∈ AddSubgroup.closure T := by
    refine (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure_absorbing ?_ ?_).mp ?_
    · rintro x _ ⟨u, K, v, hK, he, rfl⟩
      exact ⟨x * u, K, v, hK, he, by noncomm_ring⟩
    · rintro _ x ⟨u, K, v, hK, he, rfl⟩
      exact ⟨u, K, v * x, hK, he, by noncomm_ring⟩
    · rw [pedersenIdeal_eq_span] at ha
      refine TwoSidedIdeal.span_mono ?_ ha
      rintro _ ⟨f, b, -, hf, rfl⟩
      exact exists_cfcₙ_eq_mul_mul_mul hf b
  clear ha
  induction hT using AddSubgroup.closure_induction with
  | mem z hz =>
    -- `±(u K K v + v⋆ K K u⋆) ≤ (u K)(u K)⋆ + (v⋆ K)(v⋆ K)⋆`.
    obtain ⟨u, K, v, hK, ⟨e, he, hKe⟩, rfl⟩ := hz
    refine ⟨u * K * star (u * K) + star v * K * star (star v * K),
      add_mem (AddSubmonoid.subset_closure ⟨u * K, e, he, by rw [mul_assoc, hKe], rfl⟩)
        (AddSubmonoid.subset_closure ⟨star v * K, e, he, by rw [mul_assoc, hKe], rfl⟩), ?_, ?_⟩
    · refine sub_nonneg.mp ?_
      convert mul_star_self_nonneg (u * K - star v * K) using 1
      simp only [star_mul, star_sub, star_star, hK.star_eq]
      noncomm_ring
    · refine sub_nonneg.mp ?_
      convert mul_star_self_nonneg (u * K + star v * K) using 1
      simp only [star_mul, star_add, star_star, hK.star_eq]
      noncomm_ring
  | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨c, hc, hzc, hzc'⟩ := hz
    obtain ⟨d, hd, hwd, hwd'⟩ := hw
    refine ⟨c + d, add_mem hc hd, ?_, ?_⟩
    · rw [star_add, add_add_add_comm]
      exact add_le_add hzc hwd
    · rw [star_add, add_add_add_comm, neg_add]
      exact add_le_add hzc' hwd'
  | neg z _ hz =>
    obtain ⟨c, hc, hzc, hzc'⟩ := hz
    exact ⟨c, hc, by rwa [star_neg, ← neg_add], by rwa [star_neg, ← neg_add, neg_neg]⟩

/-- If `c` is a finite sum of elements `y y⋆` for which `y` has a right unit in the Pedersen ideal,
then `x⋆ x` lies in the Pedersen ideal whenever `x x⋆ ≤ c`. By the noncommutative Riesz
decomposition, `x⋆ x = ∑ₖ tₖ tₖ⋆` with `tₖ⋆ tₖ ≤ yₖ⋆ yₖ`, so the right unit of `yₖ` is one of
`tₖ`. -/
private theorem star_mul_self_mem_pedersenIdeal_of_le {c : A}
    (hc : c ∈ AddSubmonoid.closure (unitSquares (A := A))) :
    0 ≤ c ∧ ∀ x : A, x * star x ≤ c → star x * x ∈ pedersenIdeal A := by
  induction hc using AddSubmonoid.closure_induction with
  | mem w hw =>
    obtain ⟨y, e, he, hye, rfl⟩ := hw
    refine ⟨mul_star_self_nonneg y, fun x hx ↦ ?_⟩
    obtain ⟨t, ht, htle⟩ := exists_star_mul_self_eq_sum_of_mul_star_self_le_sum {()}
      (y := fun _ ↦ y) (by simpa using hx)
    have hte := StarOrderedRing.mul_eq_self_of_star_mul_self_le
      (htle () (Finset.mem_singleton_self _)) (by rw [mul_assoc, hye])
    rw [ht, Finset.sum_singleton, ← hte]
    exact (pedersenIdeal A).mul_mem_right _ _ ((pedersenIdeal A).mul_mem_left _ _ he)
  | zero =>
    refine ⟨le_rfl, fun x hx ↦ ?_⟩
    rw [mul_star_self_eq_zero.mp (le_antisymm hx (mul_star_self_nonneg x)), star_zero, mul_zero]
    exact zero_mem _
  | add c d _ _ hc hd =>
    refine ⟨add_nonneg hc.1 hd.1, fun x hx ↦ ?_⟩
    -- Decompose along `c + d = √c √c⋆ + √d √d⋆`.
    set y : Fin 2 → A := ![CFC.sqrt c, CFC.sqrt d]
    have hsc : star (CFC.sqrt c) = CFC.sqrt c := (CFC.sqrt_nonneg c).isSelfAdjoint.star_eq
    have hsd : star (CFC.sqrt d) = CFC.sqrt d := (CFC.sqrt_nonneg d).isSelfAdjoint.star_eq
    have hsum : ∑ k, y k * star (y k) = c + d := by
      simp [y, Fin.sum_univ_two, hsc, hsd, CFC.sqrt_mul_sqrt_self c hc.1,
        CFC.sqrt_mul_sqrt_self d hd.1]
    obtain ⟨t, ht, htle⟩ := exists_star_mul_self_eq_sum_of_mul_star_self_le_sum Finset.univ
      (y := y) (hsum ▸ hx)
    have hk (k : Fin 2) : star (t k) * t k ≤ ![c, d] k := by
      have := htle k (Finset.mem_univ k)
      fin_cases k <;> simpa [y, hsc, hsd, CFC.sqrt_mul_sqrt_self c hc.1,
        CFC.sqrt_mul_sqrt_self d hd.1] using this
    rw [ht, Fin.sum_univ_two]
    refine add_mem ?_ ?_
    · simpa using hc.2 (star (t 0)) (by simpa using hk 0)
    · simpa using hd.2 (star (t 1)) (by simpa using hk 1)

/-- **The Pedersen ideal is hereditary**: if `0 ≤ b ≤ a` and `a` lies in the Pedersen ideal, then
so does `b`. -/
theorem isHereditary_pedersenIdeal : IsHereditary (pedersenIdeal A) := by
  refine isHereditary_def.mpr fun b a hb hba ha ↦ ?_
  obtain ⟨c, hc, hac, -⟩ := exists_le_of_mem_pedersenIdeal ha
  have ha0 : 0 ≤ a := hb.trans hba
  have hbc : b ≤ c := hba.trans <| (le_add_of_nonneg_right (star_nonneg_iff.mpr ha0)).trans hac
  have hsqrt : star (CFC.sqrt b) = CFC.sqrt b := (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq
  simpa [hsqrt, CFC.sqrt_mul_sqrt_self b hb] using
    (star_mul_self_mem_pedersenIdeal_of_le hc).2 (CFC.sqrt b)
      (by rwa [hsqrt, CFC.sqrt_mul_sqrt_self b hb])

end Hereditary

variable {B F : Type*} [NonUnitalCStarAlgebra B] [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B]
  [StarHomClass F A B]

/-- A `⋆`-homomorphism maps the Pedersen ideal into the Pedersen ideal. -/
theorem pedersenIdeal_le_comap (φ : F) :
    pedersenIdeal A ≤ (pedersenIdeal B).comap φ := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  rw [pedersenIdeal_eq_span, TwoSidedIdeal.span_le]
  rintro _ ⟨f, a, ha, hf, rfl⟩
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
  by_cases hfc : ContinuousOn f (quasispectrum ℝ a)
  · rw [NonUnitalStarAlgHomClass.map_cfcₙ φ f a hfc hf.self_of_nhds (map_continuous φ)
      ha.isSelfAdjoint (ha.isSelfAdjoint.map φ)]
    exact cfcₙ_mem_pedersenIdeal hf (φ a)
  · rw [cfcₙ_apply_of_not_continuousOn a hfc, map_zero]
    exact (pedersenIdeal B).zero_mem

/-- A `⋆`-homomorphism with dense range, such as the quotient map by a closed ideal, maps the
Pedersen ideal onto the Pedersen ideal. -/
theorem map_pedersenIdeal {φ : F} (hφ : DenseRange φ) :
    (pedersenIdeal A).map φ = pedersenIdeal B := by
  refine le_antisymm (TwoSidedIdeal.map_le_iff_le_comap.mpr (pedersenIdeal_le_comap φ))
    (pedersenIdeal_le_of_dense ?_)
  rw [TwoSidedIdeal.map]
  exact (hφ.dense_image (map_continuous φ) dense_pedersenIdeal).mono TwoSidedIdeal.subset_span

/-- The quotient map by a closed two-sided ideal `J` maps the Pedersen ideal of `A` onto the
Pedersen ideal of `A ⧸ J`. -/
theorem map_mk_pedersenIdeal (J : TwoSidedIdeal A) [IsClosed (J : Set A)] :
    (pedersenIdeal A).map (TwoSidedIdeal.Quotient.mkStarAlgHom J) = pedersenIdeal (A ⧸ J) :=
  map_pedersenIdeal (TwoSidedIdeal.Quotient.mkStarAlgHom_surjective J).denseRange

/-- The Pedersen ideal of a closed `⋆`-subalgebra `s` of `A` is contained in the Pedersen ideal
of `A`: `Ped(s) ⊆ Ped(A) ∩ s`. -/
theorem pedersenIdeal_le_comap_subtype {S : Type*} [SetLike S A] [NonUnitalSubringClass S A]
    [SMulMemClass S ℂ A] [StarMemClass S A] (s : S) [IsClosed (s : Set A)] :
    pedersenIdeal s ≤ (pedersenIdeal A).comap (NonUnitalStarSubalgebraClass.subtype s) :=
  pedersenIdeal_le_comap _

end NonUnital

/-- The Pedersen ideal of a unital C⋆-algebra is the whole algebra. -/
@[simp]
theorem pedersenIdeal_eq_top (A : Type*) [CStarAlgebra A] : pedersenIdeal A = ⊤ := by
  by_contra h
  refine TwoSidedIdeal.topologicalClosure_ne_top_of_isOpen_isUnit Units.isOpen h ?_
  ext x
  simp [dense_pedersenIdeal.closure_eq]

end TauCeti
