/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Algebra.Group.Subgroup.BiInvariant
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.MeasureTheory.Measure.Haar.Iterate
import TauCeti.Topology.Algebra.Group.AntiInvolution

/-!
# Gel'fand pairs of topological groups and Gel'fand's criterion

Let `G` be a topological group with a Haar measure `μ`, and let `K` be a subgroup. The pair
`(G, K)` is a **Gel'fand pair** for `μ` (`MeasureTheory.Measure.IsGelfandPair`) if the convolution
`(f ⋆ₘ[μ] h) x = ∫ y, f y * h (y⁻¹ * x) ∂μ` of continuous compactly supported functions `G → ℂ`
that are invariant under left and right translation by `K` (`Subgroup.BiInvariant`) is
commutative. Such convolutions are again bi-invariant (`Subgroup.BiInvariant.mconvolution`).
For a compact `K` this is the setting of spherical functions and of the spherical transform.

**Gel'fand's criterion** (`MeasureTheory.Measure.isGelfandPair_of_antiAut`): if `σ` is a
continuous involutive anti-automorphism of `G` that maps every `x` into its double coset `K x K`,
then `(G, K)` is a Gel'fand pair. Indeed, `σ` reverses convolutions,
`(f ⋆ₘ[μ] h) (σ x) = ((h ∘ σ) ⋆ₘ[μ] (f ∘ σ)) x` (`MeasureTheory.mconvolution_comp_antiAut_apply`),
while it fixes every bi-invariant function. The change of variables behind the first identity
is through the automorphism `z ↦ σ z⁻¹` (`TauCeti.ContinuousMulEquiv.ofAntiInvolution`), which is
its own inverse and therefore preserves the integrals of continuous compactly supported functions
(`MeasureTheory.integral_comp_mulEquiv_of_iterate_eq_id`). In particular neither unimodularity of
`G`, nor compactness of `K`, nor regularity of `μ` is assumed. For **symmetric pairs**
(`MeasureTheory.Measure.isGelfandPair_of_involution`), `G = K P` for a continuous involutive
automorphism `θ` fixing `K` pointwise and `P = {p | θ p = p⁻¹}`, and `σ x = θ x⁻¹` satisfies the
criterion. For a commutative group `σ` can be the identity
(`MeasureTheory.Measure.isGelfandPair_of_commGroup`). For the trivial subgroup of a locally compact
Hausdorff group, commutativity of `G` is also necessary
(`MeasureTheory.Measure.isGelfandPair_bot_iff`).

## Main definitions

* `MeasureTheory.Measure.IsGelfandPair μ K`: convolution of continuous compactly supported
  bi-`K`-invariant functions is commutative.

## Main results

* `Subgroup.BiInvariant.mconvolution`: for a left invariant measure, convolution preserves
  bi-invariance.
* `MeasureTheory.mconvolution_comm_of_forall_inv_mem_doubleCoset`: if `x⁻¹ ∈ K x K` for every
  `x`, then bi-invariant functions commute under convolution, for every left invariant measure.
* `MeasureTheory.mconvolution_comp_antiAut_apply`: a continuous involutive anti-automorphism
  reverses convolutions.
* `MeasureTheory.mconvolution_comm_of_antiAut`: under Gel'fand's criterion, bi-invariant
  functions commute under convolution as soon as one of them is continuous and compactly
  supported and the other continuous.
* `MeasureTheory.Measure.isGelfandPair_of_antiAut`: Gel'fand's criterion.
* `MeasureTheory.Measure.isGelfandPair_of_involution`: symmetric pairs are Gel'fand pairs.
* `MeasureTheory.Measure.isGelfandPair_bot_iff`: for a Haar measure on a locally compact Hausdorff
  group `G`, `(G, ⊥)` is a Gel'fand pair exactly when `G` is commutative;
  `MeasureTheory.Measure.IsGelfandPair.mul_comm_of_bot` is the direct implication, for measures
  finite on compact sets and positive on nonempty open sets.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §8, pp. 25–27.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.3,
  Theorem 5.3.3, pp. 220–225.
-/

public section

open MeasureTheory

variable {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [RCLike 𝕜] {μ : MeasureTheory.Measure G}
  {K : Subgroup G}

/-- For a left invariant measure, the convolution of two `K`-bi-invariant functions is
`K`-bi-invariant. -/
theorem Subgroup.BiInvariant.mconvolution [MeasurableMul G] [μ.IsMulLeftInvariant]
    {f h : G → 𝕜} (hf : K.BiInvariant f) (hh : K.BiInvariant h) :
    K.BiInvariant (f ⋆ₘ[μ] h) := Subgroup.biInvariant_iff.2 fun a b x ↦ by
  rw [congrFun (mconvolution_comp_mul_right (b : G)) (a * x),
    congrFun (mconvolution_comp_mul_left (a : G)) x, funext (hh.mul_right · b.property),
    funext (hf.mul_left · a.property)]

namespace MeasureTheory

/-- **Gel'fand's criterion for the inversion.** If every `x⁻¹` lies in the double coset `K x K`,
then two `K`-bi-invariant functions commute under convolution, `f ⋆ₘ[μ] h = h ⋆ₘ[μ] f`, for every
left invariant measure `μ`. The functions need not be continuous or integrable. -/
theorem mconvolution_comm_of_forall_inv_mem_doubleCoset [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hK : ∀ x : G, ∃ k₁ ∈ K, ∃ k₂ ∈ K, x⁻¹ = k₁ * x * k₂) {f h : G → 𝕜} (hfK : K.BiInvariant f)
    (hhK : K.BiInvariant h) : f ⋆ₘ[μ] h = h ⋆ₘ[μ] f := by
  ext x
  -- the inversion fixes the bi-invariant functions `f`, `h` and `f ⋆ₘ[μ] h`, and it reverses
  -- the convolution
  rw [← congrFun ((hfK.mconvolution (μ := μ) hhK).comp_eq_of_forall_mem_doubleCoset hK) x,
    mconvolution_apply_inv, hfK.comp_eq_of_forall_mem_doubleCoset hK,
    hhK.comp_eq_of_forall_mem_doubleCoset hK]

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

/-- **A continuous involutive anti-automorphism reverses convolutions.** If `σ (x * y) = σ y * σ x`
and `σ (σ x) = x`, then for a Haar measure `μ`, a continuous compactly supported `f` and a
continuous `h`, `(f ⋆ₘ[μ] h) (σ x) = ((h ∘ σ) ⋆ₘ[μ] (f ∘ σ)) x`. -/
theorem mconvolution_comp_antiAut_apply [μ.IsHaarMeasure] {σ : G → G} (hσc : Continuous σ)
    (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x) {f h : G → 𝕜}
    (hf : Continuous f) (h'f : HasCompactSupport f) (hh : Continuous h) (x : G) :
    (f ⋆ₘ[μ] h) (σ x) = ((fun y ↦ h (σ y)) ⋆ₘ[μ] fun y ↦ f (σ y)) x := by
  set φ := TauCeti.ContinuousMulEquiv.ofAntiInvolution hσc hσmul hσσ
  have hφ : (φ : G → G)^[2] = id := funext fun z ↦ by
    simp [φ, TauCeti.map_inv_of_map_mul_rev hσmul, hσσ]
  -- The integrand of the left side, translated by `σ x`, is continuous with compact support.
  have hF : Continuous fun z ↦ f (σ x * z) * h ((σ x * z)⁻¹ * σ x) := by fun_prop
  have h'F : HasCompactSupport fun z ↦ f (σ x * z) * h ((σ x * z)⁻¹ * σ x) := by
    simpa [Function.comp_def] using
      (h'f.mul_right (f' := fun y ↦ h (y⁻¹ * σ x))).comp_homeomorph (Homeomorph.mulLeft (σ x))
  rw [mconvolution_def, ← integral_mul_left_eq_self _ (σ x),
    ← integral_comp_mulEquiv_of_iterate_eq_id μ φ two_ne_zero hφ hF h'F, mconvolution_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  -- With `σ x * σ z⁻¹ = σ (z⁻¹ * x)`, the integrand is `h (σ z) * f (σ (z⁻¹ * x))`.
  have hx : σ x * φ z = σ (z⁻¹ * x) := by
    rw [TauCeti.ContinuousMulEquiv.ofAntiInvolution_apply, hσmul]
  have hz : (σ (z⁻¹ * x))⁻¹ * σ x = σ z := by
    rw [← TauCeti.map_inv_of_map_mul_rev hσmul, ← hσmul, mul_inv_rev, inv_inv,
      mul_inv_cancel_left]
  simp only [hx, hz, mul_comm]

/-- **Gel'fand's criterion, for functions.** Let `σ` be a continuous involutive
anti-automorphism of `G` with `σ x ∈ K x K` for every `x`, and let `μ` be a Haar measure. Then
two `K`-bi-invariant functions commute under convolution, `f ⋆ₘ[μ] h = h ⋆ₘ[μ] f`, as soon as
`f` is continuous with compact support and `h` is continuous. -/
theorem mconvolution_comm_of_antiAut [μ.IsHaarMeasure] {σ : G → G} (hσc : Continuous σ)
    (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x)
    (hσK : ∀ x, ∃ k₁ ∈ K, ∃ k₂ ∈ K, σ x = k₁ * x * k₂) {f h : G → 𝕜} (hf : Continuous f)
    (h'f : HasCompactSupport f) (hfK : K.BiInvariant f) (hh : Continuous h)
    (hhK : K.BiInvariant h) : f ⋆ₘ[μ] h = h ⋆ₘ[μ] f := by
  ext x
  -- `σ` fixes the bi-invariant function `f ⋆ₘ[μ] h`, and reverses the convolution.
  rw [← congrFun ((hfK.mconvolution (μ := μ) hhK).comp_eq_of_forall_mem_doubleCoset hσK) x,
    mconvolution_comp_antiAut_apply hσc hσmul hσσ hf h'f hh,
    hfK.comp_eq_of_forall_mem_doubleCoset hσK, hhK.comp_eq_of_forall_mem_doubleCoset hσK]

namespace Measure

/-- `(G, K)` is a **Gel'fand pair** for the measure `μ` if the convolution
`(f ⋆ₘ[μ] h) x = ∫ y, f y * h (y⁻¹ * x) ∂μ` of continuous compactly supported functions
`G → ℂ` that are invariant under left and right translation by `K` is commutative. It is meant
for a Haar measure `μ` and a compact subgroup `K`. -/
def IsGelfandPair (μ : Measure G) (K : Subgroup G) : Prop :=
  ∀ f h : G → ℂ, Continuous f → HasCompactSupport f → K.BiInvariant f →
    Continuous h → HasCompactSupport h → K.BiInvariant h → f ⋆ₘ[μ] h = h ⋆ₘ[μ] f

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- The defining property of `MeasureTheory.Measure.IsGelfandPair`. -/
theorem isGelfandPair_iff : μ.IsGelfandPair K ↔
    ∀ f h : G → ℂ, Continuous f → HasCompactSupport f → K.BiInvariant f →
      Continuous h → HasCompactSupport h → K.BiInvariant h → f ⋆ₘ[μ] h = h ⋆ₘ[μ] f :=
  Iff.rfl

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- In a Gel'fand pair, continuous compactly supported bi-invariant functions commute under
convolution. -/
theorem IsGelfandPair.mconvolution_comm (hμK : μ.IsGelfandPair K) {f h : G → ℂ}
    (hf : Continuous f) (h'f : HasCompactSupport f) (hfK : K.BiInvariant f) (hh : Continuous h)
    (h'h : HasCompactSupport h) (hhK : K.BiInvariant h) : f ⋆ₘ[μ] h = h ⋆ₘ[μ] f :=
  hμK f h hf h'f hfK hh h'h hhK

/-- **Gel'fand's criterion.** If a continuous involutive anti-automorphism `σ` of `G` maps every
`x` into its double coset `K x K`, then `(G, K)` is a Gel'fand pair for every Haar measure. -/
theorem isGelfandPair_of_antiAut (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) {σ : G → G}
    (hσc : Continuous σ) (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσσ : ∀ x, σ (σ x) = x)
    (hσK : ∀ x, ∃ k₁ ∈ K, ∃ k₂ ∈ K, σ x = k₁ * x * k₂) : μ.IsGelfandPair K :=
  fun _ _ hf h'f hfK hh _ hhK ↦ mconvolution_comm_of_antiAut hσc hσmul hσσ hσK hf h'f hfK hh hhK

/-- **Symmetric pairs are Gel'fand pairs.** Let `θ` be a continuous involutive automorphism of
`G` that fixes `K` pointwise, such that every element is `k * p` with `k ∈ K` and `θ p = p⁻¹`.
Then `(G, K)` is a Gel'fand pair for every Haar measure, by Gel'fand's criterion for
`σ x = θ x⁻¹`, which maps `k * p` to `k⁻¹ * (k * p) * k⁻¹`. -/
theorem isGelfandPair_of_involution (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G)
    {θ : G →* G} (hθc : Continuous θ) (hθθ : ∀ x, θ (θ x) = x) (hθK : ∀ k ∈ K, θ k = k)
    (hKP : ∀ x, ∃ k ∈ K, ∃ p, θ p = p⁻¹ ∧ x = k * p) : μ.IsGelfandPair K := by
  refine isGelfandPair_of_antiAut μ K (σ := fun x ↦ θ x⁻¹) (hθc.comp continuous_inv)
    (fun x y ↦ by simp) (fun x ↦ by simp [hθθ]) fun x ↦ ?_
  obtain ⟨k, hk, p, hp, rfl⟩ := hKP x
  refine ⟨k⁻¹, inv_mem hk, k⁻¹, inv_mem hk, ?_⟩
  simp [hp, hθK k hk]

/-- On a commutative group every subgroup gives a Gel'fand pair, by Gel'fand's criterion for
`σ = id`. -/
theorem isGelfandPair_of_commGroup {G : Type*} [CommGroup G] [MeasurableSpace G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : Subgroup G) : μ.IsGelfandPair K :=
  isGelfandPair_of_antiAut μ K continuous_id (fun x y ↦ mul_comm x y) (fun _ ↦ rfl)
    fun x ↦ ⟨1, one_mem K, 1, one_mem K, by simp⟩

/-- If the convolution of continuous compactly supported functions on a locally compact Hausdorff
group `G` is commutative, that is, if `(G, ⊥)` is a Gel'fand pair, then `G` is commutative. The
measure need only be finite on compact sets and positive on nonempty open sets. -/
theorem IsGelfandPair.mul_comm_of_bot [LocallyCompactSpace G] [T0Space G]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (h : μ.IsGelfandPair ⊥) (a b : G) :
    a * b = b * a := by
  by_contra hab
  -- neighbourhoods `V` of `b` and `U` of `a` with `a * b ∉ V * U`
  obtain ⟨V, U, hV, hU, hbV, haU, hVU⟩ := isOpen_prod_iff.mp
    ((isOpen_compl_singleton (x := a * b)).preimage continuous_mul) b a (Ne.symm hab)
  -- bump functions `f` at `a` and `g` at `b`, supported in `U` and in `V`
  obtain ⟨f, hfa, hfU, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := a)) hU.isClosed_compl
    (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr haU))
  obtain ⟨g, hgb, hgV, hgc, hg⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := b)) hV.isClosed_compl
    (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr hbV))
  have hfa' : f a = 1 := hfa rfl
  have hgb' : g b = 1 := hgb rfl
  have hfg := congrFun (h.mconvolution_comm (f := fun x ↦ (f x : ℂ)) (h := fun x ↦ (g x : ℂ))
    (by fun_prop) (hfc.comp_left Complex.ofReal_zero) (Subgroup.biInvariant_bot _)
    (by fun_prop) (hgc.comp_left Complex.ofReal_zero) (Subgroup.biInvariant_bot _)) (a * b)
  -- the integrand of `(g ⋆ₘ[μ] f) (a * b)` vanishes, that of `(f ⋆ₘ[μ] g) (a * b)` is `1` at `a`
  have hzero (y : G) : g y * f (y⁻¹ * (a * b)) = 0 := by
    by_contra hy
    obtain ⟨hgy, hfy⟩ := mul_ne_zero_iff.mp hy
    exact hVU (Set.mk_mem_prod (not_not.mp fun hyV ↦ hgy (hgV hyV))
      (not_not.mp fun hyU ↦ hfy (hfU hyU))) (mul_inv_cancel_left y (a * b))
  have hpos : 0 < ∫ y, f y * g (y⁻¹ * (a * b)) ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := a) (by fun_prop)
      hfc.mul_right (fun y ↦ mul_nonneg (hf y).1 (hg _).1) (by simp [hfa', hgb'])
  simp only [mconvolution_def, ← Complex.ofReal_mul, integral_complex_ofReal, hzero,
    integral_zero, Complex.ofReal_zero, Complex.ofReal_eq_zero] at hfg
  exact hpos.ne' hfg

/-- For a Haar measure on a locally compact Hausdorff group, the trivial subgroup gives a
Gel'fand pair exactly when the group is commutative. -/
@[simp]
theorem isGelfandPair_bot_iff [LocallyCompactSpace G] [T0Space G] [μ.IsHaarMeasure] :
    μ.IsGelfandPair ⊥ ↔ ∀ a b : G, a * b = b * a :=
  ⟨fun h ↦ h.mul_comm_of_bot, fun h ↦ isGelfandPair_of_antiAut μ ⊥ continuous_id h (fun _ ↦ rfl)
    fun x ↦ ⟨1, one_mem _, 1, one_mem _, by simp⟩⟩

end Measure

end MeasureTheory
