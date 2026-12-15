/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Fintype.Powerset
public import TauCeti.RepresentationTheory.Automorphic.ArthurFamily
public import TauCeti.RepresentationTheory.Automorphic.CorootDenominator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.Hadamard.Faces
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.Topology.Algebra.Module.Baire

/-!
# The chamber expansion in Arthur's splitting formula

Fix one chamber `P` and index its simple coroots by `ι`. A parabolic `Q` containing `P`
corresponds to a face with free coordinates `t`. Its Levi has simple coroots indexed by
`tᶜ`. Write `π t` for projection of the spectral parameter to the face. With the conventions
of `ArthurFamily.theta`, the partial denominator `θ_P^Q` is `theta ℓ tᶜ (a t)`. In particular,
`a ∅` normalizes the full denominator. For imaginary parameters evaluated as `I * ℓ i x`,
take `a t` equal to `I ^ #(tᶜ)` divided by the corresponding coroot lattice covolume.

We solve Arthur's (17.9) for the smooth functions `q t x = d'_Q(π t x)` directly by
division on successive faces. After clearing the full denominator, the multiplier of
`q t` is the product over *free* coordinates times the ratio of the two normalizations.
This construction also gives uniqueness among continuous coefficients. Agreement of the
members and these multipliers on a common face suffices to match its coefficients across
chambers, after identifying the indices and projections of their common subfaces.

`LinearIndependent.existsUnique_arthurTheta_expansion` gives the formula for a family of
independent coroots with fixed Haar measures on their spans. It uses
`Module.Basis.arthurTheta` and orthogonal projection in the given inner product.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.4, (17.8)–(17.9), pp. 97–98.
-/

public section

open Finset
open scoped ContDiff

namespace TauCeti.ArthurFamily

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype ι]

/-- Continuous face coefficients for one chamber member, specified by the identity
obtained by clearing denominators in Arthur's (17.9). -/
structure IsChamberExpansion (ℓ : ι → E →L[ℝ] ℝ) (a : Finset ι → ℂˣ)
    (π : Finset ι → E →L[ℝ] E) (d : E → F) (q : Finset ι → E → F) : Prop where
  /-- Each coefficient is continuous even at wall intersections. -/
  continuous : ∀ t, Continuous (q t)
  /-- Each coefficient factors through projection to its own face. -/
  proj : ∀ t x, q t (π t x) = q t x
  /-- The member is recovered everywhere by the cleared identity. -/
  eq_sum : ∀ x, d x = ∑ t, theta ℓ t ((a ∅ : ℂ) / a t) x • q t x

variable {ℓ ℓ' : ι → E →L[ℝ] ℝ} {a b : Finset ι → ℂˣ} {π π' : Finset ι → E →L[ℝ] E}
  {d d' : E → F} {q r : Finset ι → E → F}

namespace IsChamberExpansion

/-- Restricting the cleared identity to a face drops every term except its subfaces. -/
theorem eq_sum_powerset (h : IsChamberExpansion ℓ a π d q) {t : Finset ι} {x : E}
    (hx : ∀ i ∉ t, ℓ i x = 0) :
    d x = ∑ u ∈ t.powerset, theta ℓ u ((a ∅ : ℂ) / a u) x • q u x := by
  rw [h.eq_sum]
  refine (sum_subset (subset_univ _) fun u _ hu ↦ ?_).symm
  obtain ⟨i, hi, hit⟩ := not_subset.mp (mt mem_powerset.mpr hu)
  rw [theta_def, prod_eq_zero hi (by simp [hx i hit]), mul_zero, zero_smul]

/-- The coefficient at the common kernel is the original member restricted there. -/
theorem empty_apply (h : IsChamberExpansion ℓ a π d q) (x : E)
    (hx : ∀ i, ℓ i (π ∅ x) = 0) : q ∅ x = d (π ∅ x) := by
  simpa [h.proj] using (h.eq_sum_powerset (t := ∅) (x := π ∅ x) fun i _ ↦ hx i).symm

section Regular

variable [DecidableEq ι]

private theorem inv_theta_smul_eq_sum_iff {x : E} (hx : ∀ i, ℓ i x ≠ 0) :
    (theta ℓ univ (a ∅) x)⁻¹ • d x = ∑ t, (theta ℓ tᶜ (a t) x)⁻¹ • q t x ↔
      d x = ∑ t, theta ℓ t ((a ∅ : ℂ) / a t) x • q t x := by
  have hn (t : Finset ι) : (∏ i ∈ t, (ℓ i x : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hx i)
  rw [inv_smul_eq_iff₀ (by rw [theta_def]; exact mul_ne_zero (a ∅).ne_zero (hn _)), smul_sum]
  refine iff_of_eq (congrArg (d x = ·) (sum_congr rfl fun t _ ↦ ?_))
  rw [smul_smul, theta_def, theta_def, theta_def, ← prod_mul_prod_compl t]
  congr 1
  field_simp [hn tᶜ]

/-- Arthur's (17.9) on the complement of the coroot walls. -/
theorem inv_theta_smul_eq_sum (h : IsChamberExpansion ℓ a π d q) {x : E}
    (hx : ∀ i, ℓ i x ≠ 0) :
    (theta ℓ univ (a ∅) x)⁻¹ • d x = ∑ t, (theta ℓ tᶜ (a t) x)⁻¹ • q t x :=
  (inv_theta_smul_eq_sum_iff hx).mpr (h.eq_sum x)

/-- A continuous solution of (17.9) off the walls satisfies the cleared formula everywhere.
In particular the uniqueness theorem applies to coefficients obtained by other methods. -/
theorem of_inv_theta_smul_eq_sum (hℓ : ∀ i, ℓ i ≠ 0) (hd : Continuous d)
    (hq : ∀ t, Continuous (q t)) (hp : ∀ t x, q t (π t x) = q t x)
    (he : ∀ x, (∀ i, ℓ i x ≠ 0) →
      (theta ℓ univ (a ∅) x)⁻¹ • d x = ∑ t, (theta ℓ tᶜ (a t) x)⁻¹ • q t x) :
    IsChamberExpansion ℓ a π d q := by
  refine ⟨hq, hp, congrFun (Continuous.ext_on
    (ContinuousLinearMap.dense_setOf_forall_apply_ne_zero hℓ) hd ?_ ?_)⟩
  · simp only [theta_def]
    exact continuous_finsetSum _ fun t _ ↦ (continuous_const.mul (continuous_finsetProd t
      fun i _ ↦ Complex.continuous_ofReal.comp (ℓ i).continuous)).smul (hq t)
  · exact fun x hx ↦ (inv_theta_smul_eq_sum_iff hx).mp (he x hx)

end Regular

/-- Compare two chambers along a face after labelling their common subfaces alike.
Only the cleared multipliers on this face need to match. In particular the individual
coroot equations and covolumes may differ. -/
theorem eq_of_eqOn (h : IsChamberExpansion ℓ a π d q) (h' : IsChamberExpansion ℓ' b π' d' r)
    {t : Finset ι} (hπ : ∀ u ⊆ t, ∀ i, (ℓ i).comp (π u) = 0 ↔ i ∉ u)
    (hp : ∀ u ⊆ t, π u = π' u)
    (hface : ∀ x, (∀ i ∉ t, ℓ i x = 0) → ∀ i ∉ t, ℓ' i x = 0)
    (hθ : ∀ x, (∀ i ∉ t, ℓ i x = 0) → ∀ u ⊆ t,
      theta ℓ u ((a ∅ : ℂ) / a u) x = theta ℓ' u ((b ∅ : ℂ) / b u) x)
    (hd : Set.EqOn d d' {x | ∀ i ∉ t, ℓ i x = 0}) :
    ∀ u ⊆ t, q u = r u := by
  let scale := fun (f : Finset ι → E → F) u x ↦ ((a ∅ : ℂ) / a u) • f u x
  have hs (f : Finset ι → E → F) (u : Finset ι) (x : E) :
      (∏ i ∈ u, ℓ i x) • scale f u x = theta ℓ u ((a ∅ : ℂ) / a u) x • f u x := by
    rw [← Complex.coe_smul, Complex.ofReal_prod, theta_def, mul_comm, mul_smul]
  have he (x : E) (hx : ∀ i ∉ t, ℓ i x = 0) :
      ∑ u ∈ t.powerset, (∏ i ∈ u, ℓ i x) • scale q u x =
        ∑ u ∈ t.powerset, (∏ i ∈ u, ℓ i x) • scale r u x := by
    simp_rw [hs]
    rw [← h.eq_sum_powerset hx, hd hx, h'.eq_sum_powerset (hface x hx)]
    exact sum_congr rfl fun u hu ↦ by rw [hθ x hx u (mem_powerset.mp hu)]
  have hqr := eq_of_sum_prod_smul_eq_on_face hπ
    (q := scale q) (r := scale r)
    (fun u _ ↦ ⟨(h.continuous u).const_smul _, fun x ↦ by simp only [scale, h.proj]⟩)
    (fun u hu ↦ ⟨(h'.continuous u).const_smul _, fun x ↦ by simp only [scale, hp u hu, h'.proj]⟩)
    he
  intro u hu
  funext x
  exact MulAction.injective₀ (div_ne_zero (a ∅).ne_zero (a u).ne_zero) (congrFun (hqr u hu) x)

/-- The continuous coefficients for fixed projections and denominators are unique. -/
theorem unique (h : IsChamberExpansion ℓ a π d q) (h' : IsChamberExpansion ℓ a π d r)
    (hπ : ∀ t i, (ℓ i).comp (π t) = 0 ↔ i ∉ t) : q = r := by
  funext t
  exact h.eq_of_eqOn h' (fun u _ ↦ hπ u) (fun _ _ ↦ rfl) (fun _ hx ↦ hx)
    (fun _ _ _ _ ↦ rfl) (Set.eqOn_refl _ _) t (subset_univ t)

end IsChamberExpansion

/-- Every smooth chamber member has smooth coefficients in (17.9), unique even among
continuous coefficients. The projection hypotheses hold for orthogonal projections
to the common kernels of the omitted coordinates. -/
theorem _root_.ContDiff.exists_contDiff_isChamberExpansion (hd : ContDiff ℝ ∞ d)
    (a : Finset ι → ℂˣ) (hπ : ∀ t i, (ℓ i).comp (π t) = 0 ↔ i ∉ t)
    (hfix : ∀ t x, (∀ i ∉ t, ℓ i x = 0) → π t x = x) :
    ∃ q, (∀ t, ContDiff ℝ ∞ (q t)) ∧ IsChamberExpansion ℓ a π d q ∧
      ∀ r, IsChamberExpansion ℓ a π d r → r = q := by
  obtain ⟨f, ⟨hf, hp, he⟩, _⟩ := hd.existsUnique_sum_prod_smul_of_projection hπ hfix
  let q := fun t x ↦ ((a t : ℂ) / a ∅) • f t x
  have hq (t) : ContDiff ℝ ∞ (q t) := (hf t).const_smul _
  have h : IsChamberExpansion ℓ a π d q := by
    refine ⟨fun t ↦ (hq t).continuous, fun t x ↦ by simp only [q, hp], fun x ↦ ?_⟩
    rw [he]
    refine sum_congr rfl fun t _ ↦ ?_
    dsimp only [q]
    rw [← Complex.coe_smul, Complex.ofReal_prod, theta_def, smul_smul]
    congr 1
    field_simp
  exact ⟨q, hq, h, fun r hr ↦ hr.unique h hπ⟩

end TauCeti.ArthurFamily

namespace LinearIndependent

open MeasureTheory Module Submodule ZLattice TauCeti.ArthurFamily
open scoped RealInnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {v : ι → E}

/-- On the span of a subset of the coroots, evaluation of the imaginary parameter
`I * ⟪x, ·⟫` gives the chamber denominator with one factor of `I` per coroot and
the covolume computed inside that span. -/
theorem arthurTheta_span_eq_theta {s : Finset ι}
    (hs : LinearIndependent ℝ (v ∘ (Subtype.val : ↥s → ι)))
    (μ : Measure (span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))))
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (x : E) :
    let V := span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))
    let ξ := Complex.I • Complex.ofRealCLM.toLinearMap.comp (innerₗ E x)
    (Basis.span hs).arthurTheta μ (ξ.comp V.subtype) =
      theta (fun i ↦ _root_.innerSL ℝ (v i)) s
        (Complex.I ^ #s / (covolume (span ℤ (Set.range (Basis.span hs))) μ : ℂ)) x := by
  dsimp only
  rw [Basis.arthurTheta_eq_prod_div_covolume, theta_def]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    Complex.ofRealCLM_apply, smul_eq_mul, innerₗ_apply_apply, Submodule.subtype_apply,
    Basis.coe_span_apply, Function.comp_apply, innerSL_apply_apply,
    real_inner_comm x, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe,
    Complex.coe_algebraMap]
  rw [prod_coe_sort s (fun i ↦ (⟪x, v i⟫ : ℂ)), div_mul_eq_mul_div]

/-- The chamber expansion with the actual coroot denominators. For each subset `s` of
simple coroots, `μ s` is a fixed Haar measure on their real span. The term with free
coordinates `t` uses the complementary coroots and the orthogonal projection away from
their span. Independent coroots need not span the entire parameter space. -/
theorem existsUnique_arthurTheta_expansion [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (hv : LinearIndependent ℝ v)
    (μ : ∀ s : Finset ι, Measure (span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))))
    [∀ s, (μ s).IsAddHaarMeasure] {d : E → F} (hd : ContDiff ℝ ∞ d) :
    let V := fun s : Finset ι ↦ span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))
    let b := fun s : Finset ι ↦ Basis.span (hv.comp (Subtype.val : ↥s → ι) Subtype.val_injective)
    haveI : ∀ s, FiniteDimensional ℝ (V s) := fun s ↦ (b s).finiteDimensional_of_finite
    let ξ := fun x ↦ Complex.I • Complex.ofRealCLM.toLinearMap.comp (innerₗ E x)
    ∃! q : Finset ι → E → F, (∀ t, ContDiff ℝ ∞ (q t)) ∧
      (∀ t x, q t ((V tᶜ)ᗮ.starProjection x) = q t x) ∧
      ∀ x, (∀ i, ⟪v i, x⟫ ≠ 0) →
        ((b univ).arthurTheta (μ univ) ((ξ x).comp (V univ).subtype))⁻¹ • d x =
          ∑ t, ((b tᶜ).arthurTheta (μ tᶜ) ((ξ x).comp (V tᶜ).subtype))⁻¹ • q t x := by
  intro V b ξ
  have : ∀ s, FiniteDimensional ℝ (V s) := fun s ↦ (b s).finiteDimensional_of_finite
  let ℓ := fun i ↦ _root_.innerSL ℝ (v i)
  let π := fun t : Finset ι ↦ (V tᶜ)ᗮ.starProjection
  let a := fun t : Finset ι ↦ Units.mk0
    (Complex.I ^ #(tᶜ) / (covolume (span ℤ (Set.range (b tᶜ))) (μ tᶜ) : ℂ))
    (div_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (covolume_ne_zero _ _)))
  have hmem (t : Finset ι) (x : E) : x ∈ (V tᶜ)ᗮ ↔ ∀ i ∉ t, ℓ i x = 0 := by
    simp [V, mem_orthogonal_span_range_iff, ℓ]
  -- A coroot pairs trivially with the whole face exactly when it lies in
  -- the span of the complementary coroots.
  have hπ (t : Finset ι) (i : ι) : (ℓ i).comp (π t) = 0 ↔ i ∉ t := by
    refine ⟨fun hi hit ↦ ?_, fun hi ↦ ContinuousLinearMap.ext fun x ↦
      (hmem t _).mp (starProjection_apply_mem _ x) i hi⟩
    have hnot := hv.notMem_span_image (s := (tᶜ : Finset ι)) (x := i) (by simp [hit])
    rw [Set.image_eq_range] at hnot
    suffices v i ∈ V tᶜ from hnot this
    rw [← orthogonal_orthogonal (V tᶜ), mem_orthogonal']
    intro y hy
    have hz : ℓ i ((V tᶜ)ᗮ.starProjection y) = 0 := DFunLike.congr_fun hi y
    rw [starProjection_eq_self_iff.mpr hy] at hz
    exact hz
  obtain ⟨q, hq, h, hu⟩ := hd.exists_contDiff_isChamberExpansion a hπ
    (fun t x hx ↦ starProjection_eq_self_iff.mpr ((hmem t x).mpr hx))
  have hθ (t : Finset ι) (x : E) :
      (b tᶜ).arthurTheta (μ tᶜ) ((ξ x).comp (V tᶜ).subtype) = theta ℓ tᶜ (a t) x :=
    arthurTheta_span_eq_theta _ _ _
  have hfull (x : E) :
      (b univ).arthurTheta (μ univ) ((ξ x).comp (V univ).subtype) = theta ℓ univ (a ∅) x := by
    rw [← compl_empty]
    exact hθ ∅ x
  refine ⟨q, ⟨hq, h.proj, fun x hx ↦ ?_⟩, fun r hr ↦ hu r ?_⟩
  · simp_rw [hfull, hθ]
    exact h.inv_theta_smul_eq_sum hx
  · refine IsChamberExpansion.of_inv_theta_smul_eq_sum
      (fun i hi ↦ (hπ univ i).mp (by simp [hi]) (mem_univ _))
      hd.continuous (fun t ↦ (hr.1 t).continuous)
      hr.2.1 fun x hx ↦ ?_
    simpa only [hfull, hθ] using hr.2.2 x hx

end LinearIndependent
