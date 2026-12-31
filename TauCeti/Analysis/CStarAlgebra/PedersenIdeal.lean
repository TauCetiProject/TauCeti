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
import TauCeti.Algebra.Star.Polarization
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
(`IsStarProjection.mem_pedersenIdeal`). In a unital C⋆-algebra it is the whole algebra
(`TauCeti.pedersenIdeal_eq_top`).

The Pedersen ideal is hereditary: if `0 ≤ a ≤ b` and `b` lies in it, so does `a`
(`TauCeti.isHereditary_pedersenIdeal`). The proof identifies its positive elements with the
positive `x` satisfying `x ≤ ∑ i, star (w i) * w i` for finitely many `w i` with left units
`e i * w i = w i` in the Pedersen ideal. Such an `x` lies in the Pedersen ideal by the Riesz
decomposition (`TauCeti.CStarAlgebra.exists_eq_sum_star_mul_self_of_le`), which writes it as
`∑ i, star (v i) * v i` with `e i * v i = v i`. Conversely, the complex span of these elements is
a two-sided ideal, by polarization, and contains the generators `cfcₙ f a`.

The key step is that every dense two-sided ideal `I` contains `cfcₙ f a` whenever `f` vanishes on
`{t | ‖t‖ < ε}` (`TwoSidedIdeal.cfcₙ_mem_of_dense`). With `ψ t = star t / max (‖t‖², ε²)` one has
`f t * (ψ t * t) = f t` and `‖ψ t‖ ≤ ε⁻¹`. Choose `b ∈ I` with `‖a - b‖ < ε` and put
`z = ψ(a) (b - a)`, so that `‖z‖ < 1` and `f(a) + f(a) z = f(a) ψ(a) b ∈ I`. Since `z` is
quasiregular, `f(a)` lies in `I`.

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
* `TauCeti.pedersenIdeal_eq_top`: the unital case.
* `TauCeti.isHereditary_pedersenIdeal`: heredity.
* `TauCeti.mem_closure_pedersenIdeal_inter_Icc`: every positive `a` is a norm limit of elements
  `0 ≤ x ≤ a` of the Pedersen ideal.
* `LowerSemicontinuousWithinAt.exists_mem_pedersenIdeal_inter_Icc_lt`: every value below `σ(x)` of
  a function `σ` that is lower semicontinuous on the positive cone at a positive `x` is exceeded by
  `σ(y)` for some `0 ≤ y ≤ x` in the Pedersen ideal.
* `LowerSemicontinuousWithinAt.le_of_forall_mem_pedersenIdeal`,
  `LowerSemicontinuousWithinAt.eq_iSup_pedersenIdeal`: comparison of such a function with a monotone
  one on the Pedersen ideal, and a monotone such function as a supremum of its values there.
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

/-- Every positive element `a` of a C⋆-algebra is a norm limit of elements `0 ≤ x ≤ a` of the
Pedersen ideal. -/
theorem mem_closure_pedersenIdeal_inter_Icc [PartialOrder A] [StarOrderedRing A] {a : A}
    (ha : 0 ≤ a) : a ∈ closure ((pedersenIdeal A : Set A) ∩ Set.Icc 0 a) :=
  closure_mono (by rintro _ ⟨_, hx, hf, rfl⟩; exact ⟨cfcₙ_mem_pedersenIdeal hf a, hx⟩)
    (mem_closure_cutdown ha)

/-- If `σ` is lower semicontinuous on the positive cone at a positive `x`, then every `t < σ x` is
less than `σ y` for some `0 ≤ y ≤ x` in the Pedersen ideal. -/
theorem _root_.LowerSemicontinuousWithinAt.exists_mem_pedersenIdeal_inter_Icc_lt [PartialOrder A]
    [StarOrderedRing A] {α : Type*} [Preorder α] {σ : A → α} {x : A} {t : α}
    (hσ : LowerSemicontinuousWithinAt σ {z | 0 ≤ z} x) (hx : 0 ≤ x) (ht : t < σ x) :
    ∃ y ∈ (pedersenIdeal A : Set A) ∩ Set.Icc 0 x, t < σ y := by
  have hcl := mem_closure_pedersenIdeal_inter_Icc hx
  rw [mem_closure_iff_nhdsWithin_neBot] at hcl
  have hev : ∀ᶠ y in 𝓝[(pedersenIdeal A : Set A) ∩ Set.Icc 0 x] x, t < σ y :=
    (hσ t ht).filter_mono <| nhdsWithin_mono _ <|
      Set.inter_subset_right.trans Set.Icc_subset_Ici_self
  exact (eventually_mem_nhdsWithin.and hev).exists

/-- Let `σ` be lower semicontinuous on the positive cone at a positive `x`, and let `τ` be monotone
on the positive cone. If `σ y ≤ τ y` for all `0 ≤ y ≤ x` in the Pedersen ideal, then
`σ x ≤ τ x`. -/
theorem _root_.LowerSemicontinuousWithinAt.le_of_forall_mem_pedersenIdeal [PartialOrder A]
    [StarOrderedRing A] {α : Type*} [LinearOrder α] {σ τ : A → α} {x : A}
    (hσ : LowerSemicontinuousWithinAt σ {z | 0 ≤ z} x) (hτ : MonotoneOn τ {z | 0 ≤ z})
    (h : ∀ y ∈ (pedersenIdeal A : Set A) ∩ Set.Icc 0 x, σ y ≤ τ y) (hx : 0 ≤ x) : σ x ≤ τ x := by
  refine le_of_forall_lt fun t ht ↦ ?_
  obtain ⟨y, hy, hty⟩ := hσ.exists_mem_pedersenIdeal_inter_Icc_lt hx ht
  exact hty.trans_le ((h y hy).trans (hτ hy.2.1 hx hy.2.2))

/-- If `τ` is monotone on the positive cone and lower semicontinuous on it at a positive `x`, then
`τ x` is the supremum of `τ y` over the `0 ≤ y ≤ x` in the Pedersen ideal. -/
theorem _root_.LowerSemicontinuousWithinAt.eq_iSup_pedersenIdeal [PartialOrder A]
    [StarOrderedRing A] {α : Type*} [CompleteLinearOrder α] {τ : A → α} {x : A}
    (hlsc : LowerSemicontinuousWithinAt τ {z | 0 ≤ z} x) (hτ : MonotoneOn τ {z | 0 ≤ z})
    (hx : 0 ≤ x) : τ x = ⨆ y ∈ (pedersenIdeal A : Set A) ∩ Set.Icc 0 x, τ y :=
  le_antisymm
    (hlsc.le_of_forall_mem_pedersenIdeal monotoneOn_const (fun y hy ↦ le_iSup₂ (f := fun y _ ↦ τ y)
      y hy) hx)
    (iSup₂_le fun _ hy ↦ hτ hy.2.1 hx hy.2.2)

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
  have hpos {a : A} (ha : 0 ≤ a) : a ∈ J :=
    TwoSidedIdeal.mem_topologicalClosure.mpr <| closure_mono
      (by rintro _ ⟨_, _, hf, rfl⟩; exact TwoSidedIdeal.subset_span ⟨_, a, ha, hf, rfl⟩)
      (mem_closure_cutdown ha)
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

/-! ### Heredity

The positive part of the Pedersen ideal is the cone `pedersenCone A` of positive elements
dominated by a finite sum `∑ i, star (w i) * w i` in which each `w i` has a left unit in the
Pedersen ideal. By the Riesz decomposition such an element is itself a sum
`∑ i, star (v i) * v i` with `e i * v i = v i` for some `e i` in the Pedersen ideal, so it lies in
the Pedersen ideal. Conversely, the complex span of `pedersenCone A` is a two-sided ideal
containing the generators `cfcₙ f a`, hence the Pedersen ideal, and its positive elements lie in
`pedersenCone A`. Since `pedersenCone A` is hereditary by construction, so is the Pedersen ideal.
This follows Pedersen, *C⋆-Algebras and their Automorphism Groups*, Theorem 5.6.1. -/

section Hereditary

/-- `w` has a left unit in the Pedersen ideal. -/
private def HasPedersenLeftUnit (w : A) : Prop :=
  ∃ e ∈ pedersenIdeal A, e * w = w

private theorem HasPedersenLeftUnit.mul_right {w : A} (hw : HasPedersenLeftUnit w) (c : A) :
    HasPedersenLeftUnit (w * c) := by
  obtain ⟨e, he, hew⟩ := hw
  exact ⟨e, he, by rw [← mul_assoc, hew]⟩

private theorem HasPedersenLeftUnit.smul {w : A} (hw : HasPedersenLeftUnit w) (r : ℂ) :
    HasPedersenLeftUnit (r • w) := by
  obtain ⟨e, he, hew⟩ := hw
  exact ⟨e, he, by rw [mul_smul_comm, hew]⟩

variable [PartialOrder A]

variable (A) in
/-- The positive elements below a finite sum `∑ i, star (w i) * w i` of elements `w i` with left
units in the Pedersen ideal. This is the positive part of the Pedersen ideal. -/
private def pedersenCone : Set A :=
  {x | 0 ≤ x ∧ ∃ (n : ℕ) (w : Fin n → A), (∀ i, HasPedersenLeftUnit (w i)) ∧
    x ≤ ∑ i, star (w i) * w i}

private theorem mem_pedersenCone_of_le {x y : A} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx : x ∈ pedersenCone A) : y ∈ pedersenCone A := by
  obtain ⟨-, n, w, hw, hle⟩ := hx
  exact ⟨hy, n, w, hw, hyx.trans hle⟩

private theorem zero_mem_pedersenCone : (0 : A) ∈ pedersenCone A :=
  ⟨le_rfl, 0, Fin.elim0, fun i => i.elim0, by simp⟩

variable [StarOrderedRing A]

private theorem pedersenCone_subset {x : A} (hx : x ∈ pedersenCone A) : x ∈ pedersenIdeal A := by
  obtain ⟨hx, n, w, hw, hle⟩ := hx
  obtain ⟨v, rfl, hv⟩ := CStarAlgebra.exists_eq_sum_star_mul_self_of_le hx hle
  refine sum_mem fun i _ => ?_
  obtain ⟨e, he, hew⟩ := hw i
  -- `v i` lies in the closure of `w i * A`, on which left multiplication by `e` is the identity.
  have hev : e * v i = v i := by
    refine closure_minimal ?_ (isClosed_eq (continuous_const.mul continuous_id) continuous_id)
      (hv i)
    rintro _ ⟨b, rfl⟩
    simp [← mul_assoc, hew]
  have : star (v i) * v i = star (v i) * (e * v i) := by rw [hev]
  rw [this]
  exact (pedersenIdeal A).mul_mem_left _ _ ((pedersenIdeal A).mul_mem_right _ _ he)

private theorem add_mem_pedersenCone {x y : A} (hx : x ∈ pedersenCone A)
    (hy : y ∈ pedersenCone A) : x + y ∈ pedersenCone A := by
  obtain ⟨hx, n, w, hw, hxw⟩ := hx
  obtain ⟨hy, m, w', hw', hyw⟩ := hy
  refine ⟨add_nonneg hx hy, n + m, Fin.append w w', fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hw j
    · simpa only [Fin.append_right] using hw' j
  · simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using add_le_add hxw hyw

private theorem smul_mem_pedersenCone {r : ℝ} (hr : 0 ≤ r) {x : A} (hx : x ∈ pedersenCone A) :
    r • x ∈ pedersenCone A := by
  obtain ⟨hx, n, w, hw, hle⟩ := hx
  refine ⟨smul_nonneg hr hx, n, fun i => (√r : ℂ) • w i, fun i => (hw i).smul _, ?_⟩
  have hterm (i : Fin n) : star ((√r : ℂ) • w i) * ((√r : ℂ) • w i) = r • (star (w i) * w i) := by
    simp [smul_mul_smul_comm, Real.mul_self_sqrt hr, Complex.coe_smul]
  simp only [hterm, ← Finset.smul_sum]
  exact smul_le_smul_of_nonneg_left hle hr

private theorem sum_mem_pedersenCone {ι : Type*} (s : Finset ι) {f : ι → A}
    (hf : ∀ i ∈ s, f i ∈ pedersenCone A) : ∑ i ∈ s, f i ∈ pedersenCone A :=
  Finset.sum_induction f (· ∈ pedersenCone A) (fun _ _ => add_mem_pedersenCone)
    zero_mem_pedersenCone hf

private theorem star_mul_mul_mem_pedersenCone {x : A} (hx : x ∈ pedersenCone A) (c : A) :
    star c * x * c ∈ pedersenCone A := by
  obtain ⟨hx, n, w, hw, hle⟩ := hx
  refine ⟨star_left_conjugate_nonneg hx c, n, fun i => w i * c, fun i => (hw i).mul_right c, ?_⟩
  refine (star_left_conjugate_le_conjugate hle c).trans_eq ?_
  simp only [Finset.mul_sum, Finset.sum_mul, star_mul, mul_assoc]

/-- If `star p * p` and `star q * q` lie in `pedersenCone A`, then `star p * q` lies in its
complex span. -/
private theorem star_mul_mem_span_pedersenCone {p q : A} (hp : star p * p ∈ pedersenCone A)
    (hq : star q * q ∈ pedersenCone A) :
    star p * q ∈ Submodule.span ℂ (pedersenCone A) := by
  -- Each `star (q ± μ • p) * (q ± μ • p)` with `μ ∈ {1, I}` is below
  -- `2 • (star q * q + star p * p)`; polarization expresses `star p * q` through these.
  have hX : (2 : ℕ) • (star q * q + star p * p) ∈ pedersenCone A := by
    rw [two_nsmul]
    exact add_mem_pedersenCone (add_mem_pedersenCone hq hp) (add_mem_pedersenCone hq hp)
  have key {u : A} (hu : star u * u = star p * p) :
      star (q + u) * (q + u) ∈ Submodule.span ℂ (pedersenCone A) ∧
        star (q - u) * (q - u) ∈ Submodule.span ℂ (pedersenCone A) := by
    have h := TauCeti.star_add_mul_add_add_star_sub_mul_sub q u
    rw [hu] at h
    refine ⟨Submodule.subset_span (mem_pedersenCone_of_le (star_mul_self_nonneg _) ?_ hX),
      Submodule.subset_span (mem_pedersenCone_of_le (star_mul_self_nonneg _) ?_ hX)⟩
    · rw [← h]
      exact le_add_of_nonneg_right (star_mul_self_nonneg _)
    · rw [← h]
      exact le_add_of_nonneg_left (star_mul_self_nonneg _)
  have hI : star (Complex.I • p) * (Complex.I • p) = star p * p := by
    simp [smul_mul_smul_comm]
  obtain ⟨h₁, h₂⟩ := key (u := p) rfl
  obtain ⟨h₃, h₄⟩ := key hI
  rw [← inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0) (star p * q), TauCeti.star_mul_polarization]
  exact Submodule.smul_mem _ _ (sub_mem (sub_mem (add_mem h₁ (Submodule.smul_mem _ _ h₃)) h₂)
    (Submodule.smul_mem _ _ h₄))

/-- The complex span of `pedersenCone A` is closed under `star`, since its generators are
self-adjoint. -/
private theorem star_mem_span_pedersenCone {x : A} (hx : x ∈ Submodule.span ℂ (pedersenCone A)) :
    star x ∈ Submodule.span ℂ (pedersenCone A) := by
  induction hx using Submodule.span_induction with
  | mem m hm => rw [hm.1.isSelfAdjoint.star_eq]; exact Submodule.subset_span hm
  | zero => simp
  | add a b _ _ ha hb => simpa only [star_add] using add_mem ha hb
  | smul r a _ ha => simpa only [star_smul] using Submodule.smul_mem _ (star r) ha

/-- The complex span of `pedersenCone A` is closed under left multiplication. -/
private theorem mul_mem_span_pedersenCone_left (x : A) {y : A}
    (hy : y ∈ Submodule.span ℂ (pedersenCone A)) : x * y ∈ Submodule.span ℂ (pedersenCone A) := by
  induction hy using Submodule.span_induction with
  | mem m hm =>
    -- `x * m = star p * q` with `p = √m * star x` and `q = √m`.
    have hsa := (CFC.sqrt_nonneg m).isSelfAdjoint
    have hmm := CFC.sqrt_mul_sqrt_self m hm.1
    have hp : star (CFC.sqrt m * star x) * (CFC.sqrt m * star x) = star (star x) * m * star x := by
      conv_rhs => rw [← hmm]
      rw [star_mul, star_star, hsa.star_eq]
      noncomm_ring
    have hpq : star (CFC.sqrt m * star x) * CFC.sqrt m = x * m := by
      conv_rhs => rw [← hmm]
      rw [star_mul, star_star, hsa.star_eq]
      noncomm_ring
    rw [← hpq]
    exact star_mul_mem_span_pedersenCone (hp ▸ star_mul_mul_mem_pedersenCone hm (star x))
      (by rwa [hsa.star_eq, hmm])
  | zero => simp
  | add a b _ _ ha hb => simpa only [mul_add] using add_mem ha hb
  | smul r a _ ha => simpa only [mul_smul_comm] using Submodule.smul_mem _ r ha

/-- The complex span of `pedersenCone A` is closed under right multiplication: take adjoints in
`mul_mem_span_pedersenCone_left`. -/
private theorem mul_mem_span_pedersenCone_right {x : A}
    (hx : x ∈ Submodule.span ℂ (pedersenCone A)) (y : A) :
    x * y ∈ Submodule.span ℂ (pedersenCone A) := by
  simpa only [star_mul, star_star] using star_mem_span_pedersenCone
    (mul_mem_span_pedersenCone_left (star y) (star_mem_span_pedersenCone hx))

variable (A) in
/-- The complex span of `pedersenCone A`, as a two-sided ideal. -/
private def pedersenConeIdeal : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' (Submodule.span ℂ (pedersenCone A) : Set A) (zero_mem _) add_mem neg_mem
    (fun hy => mul_mem_span_pedersenCone_left _ hy) (fun hx => mul_mem_span_pedersenCone_right hx _)

private theorem mem_pedersenConeIdeal {x : A} :
    x ∈ pedersenConeIdeal A ↔ x ∈ Submodule.span ℂ (pedersenCone A) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- For a function `g ≥ 0` vanishing near `0`, `cfcₙ g a` lies in
`pedersenCone A`: it is `star w * w` for `w = cfcₙ (√g) a`, which has the left unit `cfcₙ h a`
for a cutoff `h` vanishing near `0` and equal to `1` off the zero set of `g`. -/
private theorem cfcₙ_mem_pedersenCone {g : ℝ → ℝ} (hg : g =ᶠ[𝓝 0] 0) (hg0 : ∀ t, 0 ≤ g t)
    (a : A) : cfcₙ g a ∈ pedersenCone A := by
  by_cases hgc : ContinuousOn g (quasispectrum ℝ a)
  swap
  · rw [cfcₙ_apply_of_not_continuousOn a hgc]
    exact zero_mem_pedersenCone
  obtain ⟨ε, hε, hgε⟩ := Metric.eventually_nhds_iff.mp hg
  set r : ℝ → ℝ := fun t => √(g t)
  have hrc : ContinuousOn r (quasispectrum ℝ a) := Real.continuous_sqrt.comp_continuousOn hgc
  have hr0 : r 0 = 0 := by simp [r, hg.self_of_nhds]
  set h : ℝ → ℝ := fun t => min 1 (max 0 (2 * |t| / ε - 1))
  have hhc : Continuous h := by fun_prop
  have hh : h =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have : 2 * |t| / ε - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hε]
      linarith
    simp [h, max_eq_left this]
  have hhr (t : ℝ) : h t * r t = r t := by
    by_cases ht : |t| < ε
    · have : g t = 0 := hgε (by rwa [Real.dist_eq, sub_zero])
      simp [r, this]
    · have : 1 ≤ 2 * |t| / ε - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hε]
        linarith [not_lt.mp ht]
      simp [h, max_eq_right (zero_le_one.trans this), min_eq_left this]
  have hw : IsSelfAdjoint (cfcₙ r a) := cfcₙ_predicate _ _
  refine ⟨cfcₙ_nonneg fun t _ => hg0 t, 1, fun _ => cfcₙ r a,
    fun _ => ⟨cfcₙ h a, cfcₙ_mem_pedersenIdeal hh a, ?_⟩, le_of_eq ?_⟩
  · rw [← cfcₙ_mul h r a hhc.continuousOn hh.self_of_nhds hrc hr0]
    exact cfcₙ_congr fun t _ => hhr t
  · rw [Fin.sum_univ_one, hw.star_eq, ← cfcₙ_mul r r a hrc hr0 hrc hr0]
    exact cfcₙ_congr fun t _ => (Real.mul_self_sqrt (hg0 t)).symm

private theorem pedersenIdeal_le_pedersenConeIdeal : pedersenIdeal A ≤ pedersenConeIdeal A := by
  rw [pedersenIdeal_eq_span, TwoSidedIdeal.span_le]
  rintro _ ⟨f, a, -, hf, rfl⟩
  rw [SetLike.mem_coe, mem_pedersenConeIdeal]
  by_cases hfc : ContinuousOn f (quasispectrum ℝ a)
  swap
  · rw [cfcₙ_apply_of_not_continuousOn a hfc]
    exact zero_mem _
  -- Split `f` into its positive and negative parts.
  have hpos : (fun t => max (f t) 0) =ᶠ[𝓝 0] 0 := hf.mono fun t ht => by simp [ht]
  have hneg : (fun t => max (-f t) 0) =ᶠ[𝓝 0] 0 := hf.mono fun t ht => by simp [ht]
  have hsplit : cfcₙ f a = cfcₙ (fun t => max (f t) 0) a - cfcₙ (fun t => max (-f t) 0) a := by
    rw [← cfcₙ_sub (fun t => max (f t) 0) (fun t => max (-f t) 0) a (by fun_prop)
      hpos.self_of_nhds (by fun_prop) hneg.self_of_nhds]
    exact cfcₙ_congr fun t _ => (max_zero_sub_max_neg_zero_eq_self (f t)).symm
  rw [hsplit]
  exact sub_mem
    (Submodule.subset_span (cfcₙ_mem_pedersenCone hpos (fun _ => le_max_right _ _) a))
    (Submodule.subset_span (cfcₙ_mem_pedersenCone hneg (fun _ => le_max_right _ _) a))

/-- A positive element of the complex span of `pedersenCone A` lies in `pedersenCone A`. -/
private theorem mem_pedersenCone_of_mem_span {x : A} (hx : x ∈ Submodule.span ℂ (pedersenCone A))
    (hx0 : 0 ≤ x) : x ∈ pedersenCone A := by
  obtain ⟨n, c, m, rfl⟩ := Submodule.mem_span_set'.mp hx
  have hm (i : Fin n) : IsSelfAdjoint (m i : A) := (m i).property.1.isSelfAdjoint
  -- A self-adjoint combination `∑ i, c i • m i` equals `∑ i, (c i).re • m i`.
  have hre : ∑ i, c i • (m i : A) = ∑ i, (c i).re • (m i : A) := by
    rw [← hx0.isSelfAdjoint.coe_realPart]
    simp [map_sum, realPart_smul, (hm _).coe_realPart, (hm _).imaginaryPart]
  rw [hre] at hx0 ⊢
  refine mem_pedersenCone_of_le hx0 (Finset.sum_le_sum fun i _ =>
    smul_le_smul_of_nonneg_right (Complex.re_le_norm (c i)) (m i).property.1) ?_
  exact sum_mem_pedersenCone _ fun i _ => smul_mem_pedersenCone (norm_nonneg _) (m i).property

/-- **The Pedersen ideal is hereditary**: if `0 ≤ a ≤ b` and `b` lies in the Pedersen ideal,
then so does `a`. -/
theorem isHereditary_pedersenIdeal : IsHereditary (pedersenIdeal A) := by
  rw [isHereditary_def]
  intro a b ha hab hb
  have hb' := mem_pedersenConeIdeal.mp (pedersenIdeal_le_pedersenConeIdeal hb)
  exact pedersenCone_subset
    (mem_pedersenCone_of_le ha hab (mem_pedersenCone_of_mem_span hb' (ha.trans hab)))

end Hereditary

end NonUnital

/-- The Pedersen ideal of a unital C⋆-algebra is the whole algebra. -/
@[simp]
theorem pedersenIdeal_eq_top (A : Type*) [CStarAlgebra A] : pedersenIdeal A = ⊤ := by
  by_contra h
  refine TwoSidedIdeal.topologicalClosure_ne_top_of_isOpen_isUnit Units.isOpen h ?_
  ext x
  simp [dense_pedersenIdeal.closure_eq]

end TauCeti
