/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.RealLine
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.Euclidean
import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Compactly supported cohomology of a cylinder in degree one

Let `N` be a compact connected nonempty manifold. This file computes the first compactly supported
de Rham cohomology of the cylinder `ℝ × N`: pullback along the projection `ℝ × N → ℝ` is an
isomorphism

`H¹_c(ℝ) ≅ H¹_c(ℝ × N)`

(`TauCeti.compactlySupportedDeRhamCohomology.bijective_map_fst`), and for every `x₀ ∈ N` its
inverse is pullback along the line `r ↦ (r, x₀)`
(`TauCeti.compactlySupportedDeRhamCohomology.bijective_map_prodMk`). Since integration identifies
`H¹_c(ℝ)` with `ℝ`, a compactly supported closed one-form `α` on `ℝ × N` is the differential of a
compactly supported function exactly when its integral along one line vanishes,

`∫ α_(r, x₀)(∂_r) dr = 0`

(`TauCeti.compactlySupportedDeRhamCohomology.mk_eq_zero_iff_integral_eq_zero`), and `H¹_c(ℝ × N)`
is a line (`TauCeti.finrank_compactlySupportedDeRhamCohomology_prod_real`). For the circle
`N = ℝ / pℤ` this is `H¹_c(ℝ × S¹) ≅ ℝ`, in which the compactly supported flux of symplectic
isotopies of the cylinder `ℝ × S¹` takes its values. Neither compactness nor connectedness of `N`
can be dropped: `H¹_c(ℝ²) = 0`, and the cylinder over two points has a two-dimensional `H¹_c`.

The proof shows that pullback along `r ↦ (r, x₀)` is injective. Let `α` be compactly supported and
closed, supported in `[-R, R] × N`, with compactly supported exact pullback to the line.

* **`α` is exact.** The identity of `ℝ × N` is homotopic to `(r, x) ↦ (R + 1, x)`, which factors
  through the slice `x ↦ (R + 1, x)`, along which `α` pulls back to zero. So the de Rham class of
  `α` vanishes, and `α = df` for a smooth function `f`.
* **`f` is constant at both ends.** Its differential vanishes on the two connected ends
  `(R, ∞) × N` and `(-∞, -R) × N`, so `f` is constant on each of them.
* **The two constants agree.** By the fundamental theorem of calculus along the line, their
  difference is the integral of the pullback of `α`, which vanishes because that pullback is the
  differential of a compactly supported function. Subtracting the common constant from `f` gives a
  compactly supported primitive of `α`.

## Main results

* `TauCeti.mem_exactCompactlySupportedForms_of_mpullback_prodMk`: a compactly supported closed
  one-form whose pullback to a line `r ↦ (r, x₀)` is compactly supported exact is itself
  compactly supported exact.
* `TauCeti.compactlySupportedDeRhamCohomology.bijective_map_prodMk`,
  `TauCeti.compactlySupportedDeRhamCohomology.bijective_map_fst`: pullback along a line and along
  the projection are mutually inverse isomorphisms between `H¹_c(ℝ × N)` and `H¹_c(ℝ)`.
* `TauCeti.compactlySupportedDeRhamCohomology.mk_eq_zero_iff_integral_eq_zero`: a compactly
  supported closed one-form on `ℝ × N` is compactly supported exact exactly when its integral
  along a line vanishes.
* `TauCeti.finrank_compactlySupportedDeRhamCohomology_prod_real`: `H¹_c(ℝ × N)` is a line.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4 (compactly
  supported cohomology and the Poincaré lemma for compact supports,
  `H^•_c(M × ℝ) ≅ H^(• - 1)_c(M)`).
-/

public section

noncomputable section

open Set Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The homotopy `((r, x), t) ↦ ((1 - t) r + t a, x)` from the identity of `ℝ × N` to the map
`(r, x) ↦ (a, x)` is smooth. -/
private theorem contMDiff_homotopy_const_fst (a : ℝ) :
    ContMDiff ((𝓘(ℝ).prod I).prod (𝓡∂ 1)) (𝓘(ℝ).prod I) ∞
      fun p : (ℝ × N) × Icc (0 : ℝ) 1 ↦ ((1 - (p.2 : ℝ)) * p.1.1 + (p.2 : ℝ) * a, p.1.2) := by
  have ht : ContMDiff ((𝓘(ℝ).prod I).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun p : (ℝ × N) × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hr : ContMDiff ((𝓘(ℝ).prod I).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      fun p : (ℝ × N) × Icc (0 : ℝ) 1 ↦ p.1.1 :=
    contMDiff_fst.comp contMDiff_fst
  exact (((contMDiff_const.sub ht).mul hr).add (ht.mul contMDiff_const)).prodMk
    (contMDiff_snd.comp contMDiff_fst)

variable [IsManifold I ∞ N]

/-- A smooth one-form on `ℝ × N` vanishing at every point of the slice `{a} × N` pulls back to zero
along the slice `x ↦ (a, x)`. -/
private theorem mpullback_prodMk_left_eq_zero {α : SmoothForm (𝓘(ℝ).prod I) (ℝ × N) ℝ 1} {a : ℝ}
    (ha : ∀ x : N, α.val (a, x) = 0) :
    SmoothForm.mpullback (fun x : N ↦ (a, x)) (contMDiff_const.prodMk contMDiff_id) α = 0 := by
  ext x v
  rw [SmoothForm.coe_mpullback, mpullback_apply, ha]
  rfl

/-- A compactly supported one-form on `ℝ × N` is supported in `[-R, R] × N` for some `R`. -/
private theorem exists_forall_lt_abs_imp_eq_zero {α : SmoothForm (𝓘(ℝ).prod I) (ℝ × N) ℝ 1}
    (hα : α ∈ compactlySupportedForms (𝓘(ℝ).prod I) (ℝ × N) 1) :
    ∃ R : ℝ, ∀ y : ℝ × N, R < |y.1| → α.val y = 0 := by
  obtain ⟨R, hR⟩ := ((mem_compactlySupportedForms _).mp hα).exists_bound_of_continuousOn
    continuous_fst.continuousOn
  exact ⟨R, fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦
    (hR y h).not_gt (by rwa [Real.norm_eq_abs])⟩

/-- A smooth function on `ℝ × N` whose differential vanishes outside `[-R, R] × N` is constant on
`s × N` for every preconnected open set `s` of reals of absolute value greater than `R`. -/
private theorem apply_eq_of_mextDeriv_eq_zero [PreconnectedSpace N] {f : ℝ × N → ℝ}
    (hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f) {R : ℝ}
    (hR : ∀ y : ℝ × N, R < |y.1| → mextDeriv (RoughForm.ofFunction (𝓘(ℝ).prod I) f) y = 0)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) (hsR : ∀ r ∈ s, R < |r|) {y z : ℝ × N}
    (hy : y.1 ∈ s) (hz : z.1 ∈ s) : f y = f z := by
  refine (hf.mdifferentiable (by simp)).mdifferentiableOn.apply_eq_of_mfderiv_eq_zero
    (hs.prod isOpen_univ) (hs'.prod isPreconnected_univ) (fun w hw ↦ ?_) ⟨hy, trivial⟩
    ⟨hz, trivial⟩
  ext v
  rw [← mextDeriv_ofFunction_apply, hR w (hsR _ hw.1)]
  rfl

/-- Along the line `r ↦ (r, x₀)`, a primitive `f` of a one-form `α` on `ℝ × N` changes as a
primitive `G` of the pullback of `α` to the line does, by the fundamental theorem of calculus. -/
private theorem apply_sub_apply_eq_of_mpullback {α : SmoothForm (𝓘(ℝ).prod I) (ℝ × N) ℝ 1}
    {f : ℝ × N → ℝ} (hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f)
    (hdf : mextDeriv (RoughForm.ofFunction (𝓘(ℝ).prod I) f) = α.val) (x₀ : N) {G : ℝ → ℝ}
    (hG : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ G)
    (hdG : mextDeriv (RoughForm.ofFunction 𝓘(ℝ) G) =
      (SmoothForm.mpullback (fun r : ℝ ↦ (r, x₀)) (contMDiff_id.prodMk contMDiff_const) α).val)
    (a b : ℝ) : f (b, x₀) - f (a, x₀) = G b - G a := by
  have hι : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ fun r : ℝ ↦ (r, x₀) :=
    contMDiff_id.prodMk contMDiff_const
  have hline := pathIntegral_comp_eq_sub_of_mpullback_eq (c := id) (hι.mdifferentiable (by simp))
    (hG.of_le (by simp)) ((SmoothForm.coe_mpullback _ _ α).symm.trans hdG.symm) contMDiff_id a b
  simp only [Function.comp_id, id] at hline
  rw [← hline, ← hdf]
  exact (pathIntegral_mextDeriv_ofFunction (hf.of_le (by simp)) (hι.of_le (by simp)) a b).symm

/-- **A closed one-form on `ℝ × N` vanishing outside a band is exact.** If it vanishes outside
`[-R, R] × N`, the identity of `ℝ × N` is homotopic to a map through a slice `{a} × N` on which it
vanishes. -/
private theorem mem_exactForms_of_forall_lt_abs_imp_eq_zero
    {α : SmoothForm (𝓘(ℝ).prod I) (ℝ × N) ℝ 1} (hcl : α ∈ closedForms (𝓘(ℝ).prod I) (ℝ × N) 1)
    {R : ℝ} (hR : ∀ y : ℝ × N, R < |y.1| → α.val y = 0) :
    α ∈ exactForms (𝓘(ℝ).prod I) (ℝ × N) 1 := by
  set a := |R| + 1
  have haR : R < |a| := by rw [abs_of_pos (by positivity)]; linarith [le_abs_self R]
  -- The identity is homotopic to `(r, x) ↦ (a, x)`, the composite of the projection to `N` with the
  -- slice `j x = (a, x)`, along which `α` pulls back to zero.
  have hj : ContMDiff I (𝓘(ℝ).prod I) ∞ fun x : N ↦ (a, x) := contMDiff_const.prodMk contMDiff_id
  have hmap := deRhamCohomology.map_eq_of_homotopy contMDiff_id (hj.comp contMDiff_snd)
    (contMDiff_homotopy_const_fst a) (fun y ↦ by simp) (fun y ↦ by simp) 1
  rw [deRhamCohomology.map_comp _ _ contMDiff_snd hj] at hmap
  have hzero : closedForms.mpullback (fun x : N ↦ (a, x)) hj 1 ⟨α, hcl⟩ = 0 :=
    Subtype.ext ((closedForms.coe_mpullback _ _ _ _).trans
      (mpullback_prodMk_left_eq_zero fun x ↦ hR _ haR))
  have hclass := LinearMap.congr_fun hmap (deRhamCohomology.mk _ 1 ⟨α, hcl⟩)
  rw [deRhamCohomology.map_id, LinearMap.id_apply, LinearMap.comp_apply,
    deRhamCohomology.map_mk _ hj, hzero, map_zero, map_zero, deRhamCohomology.mk_eq_zero_iff]
    at hclass
  exact hclass

/-- A smooth `0`-form on `ℝ × N`, `N` compact, equal to a constant `c` outside `[-R, R] × N`
differs from `c` by a compactly supported form, so its differential is compactly supported exact. -/
private theorem mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const [CompactSpace N]
    (g : SmoothForm (𝓘(ℝ).prod I) (ℝ × N) ℝ 0) {R c : ℝ}
    (hg : ∀ y : ℝ × N, R < |y.1| → g.val y 0 = c) :
    mextDerivₗ (𝓘(ℝ).prod I) 0 g ∈ exactCompactlySupportedForms (𝓘(ℝ).prod I) (ℝ × N) 1 := by
  let κ := (closedFormsZeroEquiv (𝓘(ℝ).prod I) (ℝ × N)).symm (LocallyConstant.const _ c)
  rw [exactCompactlySupportedForms_succ]
  refine Submodule.mem_map.mpr ⟨g - κ.val, ?_, ?_⟩
  · rw [mem_compactlySupportedForms]
    refine ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun y hy ↦ ?_) (isClosed_Icc.prod isClosed_univ))
    refine ⟨abs_le.mp (not_lt.mp fun hyR ↦ RoughForm.mem_support_iff.mp hy ?_), trivial⟩
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hβ : (g - κ.val).val y 0 = g.val y 0 - c := by simp [κ]
    rw [Subsingleton.elim v 0, hβ, hg y hyR, sub_self, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply]
  · rw [map_sub, (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).mp κ.property, sub_zero]

variable [CompactSpace N] [PreconnectedSpace N]

/-- **Compactly supported primitives on a cylinder.** Let `N` be a compact connected manifold and
`x₀ ∈ N`. A compactly supported closed one-form on `ℝ × N` whose pullback along the line
`r ↦ (r, x₀)` is the differential of a compactly supported function on `ℝ` is itself the
differential of a compactly supported function on `ℝ × N`. -/
theorem mem_exactCompactlySupportedForms_of_mpullback_prodMk
    {α : SmoothForm (𝓘(ℝ).prod I) (ℝ × N) ℝ 1}
    (hα : α ∈ compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1) (x₀ : N)
    (h : SmoothForm.mpullback (fun r : ℝ ↦ (r, x₀)) (contMDiff_id.prodMk contMDiff_const) α ∈
      exactCompactlySupportedForms 𝓘(ℝ) ℝ 1) :
    α ∈ exactCompactlySupportedForms (𝓘(ℝ).prod I) (ℝ × N) 1 := by
  -- A compactly supported primitive `G` of the pullback, and a bound `R` for both supports.
  obtain ⟨G, hG, hGc, hdG⟩ :=
    exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms _ h
  obtain ⟨R₁, hR₁⟩ := exists_forall_lt_abs_imp_eq_zero
    (compactlySupportedClosedForms_le_compactlySupportedForms _ 1 hα)
  obtain ⟨R₂, hR₂⟩ := hGc.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  set R := max R₁ R₂
  have hαR (y : ℝ × N) (hy : R < |y.1|) : α.val y = 0 := hR₁ y ((le_max_left _ _).trans_lt hy)
  have hGR (r : ℝ) (hr : R < |r|) : G r = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦
    (hR₂ r h').not_gt (by rw [Real.norm_eq_abs]; exact (le_max_right _ _).trans_lt hr)
  -- A primitive `g` of `α`, with function `f`.
  have hex := mem_exactForms_of_forall_lt_abs_imp_eq_zero
    (compactlySupportedClosedForms_le_closedForms _ 1 hα) hαR
  rw [exactForms_succ] at hex
  obtain ⟨g, hg⟩ := hex
  set f : ℝ × N → ℝ := fun y ↦ g.val y 0
  have hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f := by
    have hs := g.isSmoothForm
    rwa [RoughForm.eq_ofFunction g.val, isSmoothForm_ofFunction_iff] at hs
  have hdf : mextDeriv (RoughForm.ofFunction (𝓘(ℝ).prod I) f) = α.val := by
    rw [← RoughForm.eq_ofFunction g.val, ← mextDerivₗ_apply, hg]
  have hdf0 (y : ℝ × N) (hy : R < |y.1|) :
      mextDeriv (RoughForm.ofFunction (𝓘(ℝ).prod I) f) y = 0 := by
    rw [hdf, hαR y hy]
  -- `f` takes one value on each end, and the two values agree, by the fundamental theorem of
  -- calculus along the line through `x₀`.
  set a := |R| + 1
  have ha : R < a := by linarith [le_abs_self R]
  have hpos : ∀ r ∈ Ioi R, R < |r| := fun r hr ↦ hr.out.trans_le (le_abs_self r)
  have hneg : ∀ r ∈ Iio (-R), R < |r| := fun r hr ↦ lt_abs.mpr (Or.inr (by linarith [hr.out]))
  have hends : f (a, x₀) = f (-a, x₀) := by
    have h := apply_sub_apply_eq_of_mpullback hf hdf x₀ hG hdG (-a) a
    rwa [hGR a (by rwa [abs_of_pos (by positivity)]),
      hGR (-a) (by rwa [abs_neg, abs_of_pos (by positivity)]), sub_self, sub_eq_zero] at h
  have hconst (y : ℝ × N) (hy : R < |y.1|) : f y = f (a, x₀) := by
    rcases lt_abs.mp hy with hy | hy
    · exact apply_eq_of_mextDeriv_eq_zero hf hdf0 isOpen_Ioi isPreconnected_Ioi hpos hy ha
    · rw [hends]
      exact apply_eq_of_mextDeriv_eq_zero hf hdf0 isOpen_Iio isPreconnected_Iio hneg
        (show y.1 < -R by linarith) (show -a < -R by linarith)
  -- Subtracting the common constant from `g` gives a compactly supported primitive.
  rw [← hg]
  exact mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const g hconst

namespace compactlySupportedDeRhamCohomology

variable [T1Space N]

/-- **Pullback to a line is injective on `H¹_c` of a cylinder.** For a compact connected manifold
`N` and `x₀ ∈ N`, pullback along the line `r ↦ (r, x₀)` is injective on `H¹_c(ℝ × N)`. -/
theorem injective_map_prodMk (x₀ : N) :
    Function.Injective (map (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, x₀))
      (contMDiff_id.prodMk contMDiff_const)
      (isProperMap_of_isClosedMap_of_inj (continuous_id.prodMk continuous_const)
        (Prod.mk_left_injective x₀) (isClosedMap_prodMk_right x₀)) 1) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
  obtain ⟨α, rfl⟩ := mk_surjective _ 1 c
  rw [map_mk, mk_eq_zero_iff, compactlySupportedClosedForms.coe_mpullback] at hc
  exact (mk_eq_zero_iff _ 1 α).mpr
    (mem_exactCompactlySupportedForms_of_mpullback_prodMk α.property x₀ hc)

omit [IsManifold I ∞ N] [PreconnectedSpace N] in
/-- Pulling back along the projection `ℝ × N → ℝ` and then along a line `r ↦ (r, x₀)` is the
identity of `H^k_c(ℝ)`, since the line is a section of the projection. -/
@[simp]
theorem map_prodMk_map_fst [IsManifold I 2 N] (x₀ : N) {k : ℕ}
    (c : compactlySupportedDeRhamCohomology 𝓘(ℝ) ℝ k) :
    map (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, x₀))
        (contMDiff_id.prodMk contMDiff_const)
        (isProperMap_of_isClosedMap_of_inj (continuous_id.prodMk continuous_const)
          (Prod.mk_left_injective x₀) (isClosedMap_prodMk_right x₀)) k
      (map (I := 𝓘(ℝ).prod I) (I' := 𝓘(ℝ)) (Prod.fst : ℝ × N → ℝ) contMDiff_fst
        isProperMap_fst_of_compactSpace k c) = c := by
  rw [← LinearMap.comp_apply, ← map_comp]
  -- The composite `r ↦ (r, x₀).1` is the identity of `ℝ`.
  exact LinearMap.congr_fun (map_id (I := 𝓘(ℝ)) (M := ℝ) k) c

/-- Pulling back along a line `r ↦ (r, x₀)` and then along the projection `ℝ × N → ℝ` is the
identity of `H¹_c(ℝ × N)`. -/
@[simp]
theorem map_fst_map_prodMk (x₀ : N)
    (c : compactlySupportedDeRhamCohomology (𝓘(ℝ).prod I) (ℝ × N) 1) :
    map (I := 𝓘(ℝ).prod I) (I' := 𝓘(ℝ)) (Prod.fst : ℝ × N → ℝ) contMDiff_fst
        isProperMap_fst_of_compactSpace 1
      (map (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, x₀))
        (contMDiff_id.prodMk contMDiff_const)
        (isProperMap_of_isClosedMap_of_inj (continuous_id.prodMk continuous_const)
          (Prod.mk_left_injective x₀) (isClosedMap_prodMk_right x₀)) 1 c) = c :=
  injective_map_prodMk x₀ (map_prodMk_map_fst x₀ _)

/-- **`H¹_c` of a cylinder is `H¹_c` of the line.** For a compact connected manifold `N` and
`x₀ ∈ N`, pullback along the line `r ↦ (r, x₀)` is an isomorphism `H¹_c(ℝ × N) ≅ H¹_c(ℝ)`. -/
theorem bijective_map_prodMk (x₀ : N) :
    Function.Bijective (map (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, x₀))
      (contMDiff_id.prodMk contMDiff_const)
      (isProperMap_of_isClosedMap_of_inj (continuous_id.prodMk continuous_const)
        (Prod.mk_left_injective x₀) (isClosedMap_prodMk_right x₀)) 1) :=
  ⟨injective_map_prodMk x₀, fun c ↦ ⟨_, map_prodMk_map_fst x₀ c⟩⟩

/-- **`H¹_c` of a cylinder is `H¹_c` of the line.** For a compact connected nonempty manifold `N`,
pullback along the projection is an isomorphism `H¹_c(ℝ) ≅ H¹_c(ℝ × N)`. -/
theorem bijective_map_fst [Nonempty N] :
    Function.Bijective (map (I := 𝓘(ℝ).prod I) (I' := 𝓘(ℝ)) (Prod.fst : ℝ × N → ℝ) contMDiff_fst
      isProperMap_fst_of_compactSpace 1) := by
  obtain ⟨x₀⟩ := ‹Nonempty N›
  exact ⟨fun c d h ↦ by simpa using congrArg (map _ (contMDiff_id.prodMk contMDiff_const)
      (isProperMap_of_isClosedMap_of_inj (continuous_id.prodMk continuous_const)
        (Prod.mk_left_injective x₀) (isClosedMap_prodMk_right x₀)) 1) h,
    fun c ↦ ⟨_, map_fst_map_prodMk x₀ c⟩⟩

/-- Pullback along a line of the cylinder `ℝ × N` does not depend on the line: on `H¹_c(ℝ × N)`
both are inverse to pullback along the projection. -/
theorem map_prodMk_eq_map_prodMk (x₀ x₁ : N) :
    map (I := 𝓘(ℝ)) (I' := 𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, x₀))
        (contMDiff_id.prodMk contMDiff_const)
        (isProperMap_of_isClosedMap_of_inj (continuous_id.prodMk continuous_const)
          (Prod.mk_left_injective x₀) (isClosedMap_prodMk_right x₀)) 1 =
      map (fun r : ℝ ↦ (r, x₁)) (contMDiff_id.prodMk contMDiff_const)
        (isProperMap_of_isClosedMap_of_inj (continuous_id.prodMk continuous_const)
          (Prod.mk_left_injective x₁) (isClosedMap_prodMk_right x₁)) 1 := by
  refine LinearMap.ext fun c ↦ ?_
  conv_lhs => rw [← map_fst_map_prodMk x₁ c]
  exact map_prodMk_map_fst x₀ _

/-- **Compactly supported primitives on a cylinder, by a line integral.** Let `N` be a compact
connected manifold and `x₀ ∈ N`. A compactly supported closed one-form `α` on `ℝ × N` is the
differential of a compactly supported function exactly when its integral along the line through
`x₀` vanishes: `∫ α_(r, x₀)(∂_r) dr = 0`. -/
theorem mk_eq_zero_iff_integral_eq_zero
    (α : compactlySupportedClosedForms (𝓘(ℝ).prod I) (ℝ × N) 1) (x₀ : N) :
    mk _ 1 α = 0 ↔ ∫ r, α.val.val (r, x₀) (fun _ ↦ ((1 : ℝ), (0 : E))) = 0 := by
  rw [← (injective_map_prodMk x₀).eq_iff, map_zero,
    ← (bijective_integral_real Manifold.Orientation.real).injective.eq_iff, map_zero, map_mk,
    integral_mk, integralTopForm_real_eq_integral
      ((compactlySupportedClosedForms.mpullback _ _ _ 1 α).val.isSmoothForm.of_le (by simp))
      ((mem_compactlySupportedForms _).mp ((mem_compactlySupportedClosedForms _).mp
        (compactlySupportedClosedForms.mpullback _ _ _ 1 α).property).1)]
  simp only [compactlySupportedClosedForms.coe_mpullback, SmoothForm.coe_mpullback,
    mpullback_apply, mfderiv_prod_left]
  rfl

end compactlySupportedDeRhamCohomology

/-- **`H¹_c` of a cylinder is a line.** For a compact connected nonempty manifold `N`, the first
compactly supported de Rham cohomology of `ℝ × N` is one-dimensional. -/
theorem finrank_compactlySupportedDeRhamCohomology_prod_real [T1Space N] [Nonempty N] :
    finrank ℝ (compactlySupportedDeRhamCohomology (𝓘(ℝ).prod I) (ℝ × N) 1) = 1 := by
  rw [← (LinearEquiv.ofBijective _
      (compactlySupportedDeRhamCohomology.bijective_map_fst (I := I) (N := N))).finrank_eq]
  exact finrank_compactlySupportedDeRhamCohomology_normedSpace (E := ℝ) (finrank_self ℝ)

end TauCeti
