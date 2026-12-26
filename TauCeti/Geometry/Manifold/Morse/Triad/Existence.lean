/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Basic
public import TauCeti.Geometry.Manifold.Morse.Triad.Excellent
public import TauCeti.Geometry.Manifold.Morse.Interior
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.Morse.Generic.Relative
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Topology.Algebra.Support

/-!
# Existence of excellent Morse functions on compact triads

Every compact triad modelled on a Euclidean half-space carries an excellent Morse function.
The initial triad-function construction is available more generally on Hausdorff sigma-compact
manifolds. On a compact manifold, every triad function has an interior perturbation which is Morse
on the interior and whose difference from the original function has topological support contained
in the interior.

## Main results

* `TauCeti.exists_isTriadFunction_of_isClosed`: existence of a triad function on a sigma-compact
  manifold with a closed boundary partition.
* `TauCeti.IsTriadFunction.exists_isTriadFunction_isMorseOn_interior`: an interiorly supported
  Morse perturbation of a triad function on a compact manifold.
* `TauCeti.exists_isTriadFunction_isExcellent`: existence of an excellent Morse triad function on
  every compact triad.

The explicit interval witnesses are `TauCeti.isTriadFunction_Icc` and `TauCeti.isExcellent_Icc`.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 6, §1.
-/



public section

open Filter Function Set TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- A bounded smooth scalar height associated to a nonnegative boundary-defining function. -/
@[expose] noncomputable def boundaryHeight (ρ : W → ℝ) (x : W) : ℝ := 1 - Real.exp (-ρ x)

/-- Interpolate between the boundary height at one end and one minus it at the other. -/
@[expose] noncomputable def triadInterpolation (ρ χ : W → ℝ) (x : W) : ℝ :=
  (1 - χ x) * boundaryHeight ρ x + χ x * (1 - boundaryHeight ρ x)

omit [TopologicalSpace W] in
/-- The defining equation for `boundaryHeight`. -/
theorem boundaryHeight_apply (ρ : W → ℝ) (x : W) : boundaryHeight ρ x = 1 - Real.exp (-ρ x) := rfl

omit [TopologicalSpace W] in
/-- The defining equation for `triadInterpolation`. -/
theorem triadInterpolation_apply (ρ χ : W → ℝ) (x : W) : triadInterpolation ρ χ x =
    (1 - χ x) * boundaryHeight ρ x + χ x * (1 - boundaryHeight ρ x) := rfl

omit [TopologicalSpace W] in
/-- At a zero of the cutoff, triad interpolation is the boundary height. -/
@[simp] theorem triadInterpolation_of_eq_zero {ρ χ : W → ℝ} {x : W} (hx : χ x = 0) :
    triadInterpolation ρ χ x = boundaryHeight ρ x := by simp [triadInterpolation_apply, hx]

omit [TopologicalSpace W] in
/-- At a point where the cutoff is one, triad interpolation is one minus the boundary height. -/
@[simp] theorem triadInterpolation_of_eq_one {ρ χ : W → ℝ} {x : W} (hx : χ x = 1) :
    triadInterpolation ρ χ x = 1 - boundaryHeight ρ x := by simp [triadInterpolation_apply, hx]

theorem contMDiff_boundaryHeight {ρ : W → ℝ}
    (hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (boundaryHeight ρ) := by
  exact contMDiff_const.sub (Real.contDiff_exp.contMDiff.comp hρ.neg)

theorem mdifferentiable_boundaryHeight {ρ : W → ℝ}
    (hρ : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) ρ) :
    MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) (boundaryHeight ρ) := by
  have hφ : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 - Real.exp (-t)) :=
    contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
  exact (hφ.contMDiff.mdifferentiable (by simp)).comp hρ

theorem contMDiff_triadInterpolation {ρ χ : W → ℝ}
    (hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ)
    (hχ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (triadInterpolation ρ χ) := by
  exact (contMDiff_const.sub hχ).mul (contMDiff_boundaryHeight hρ) |>.add
    (hχ.mul (contMDiff_const.sub (contMDiff_boundaryHeight hρ)))

omit [TopologicalSpace W] in
theorem boundaryHeight_nonneg {ρ : W → ℝ} {x : W} (hx : 0 ≤ ρ x) :
    0 ≤ boundaryHeight ρ x := by
  rw [boundaryHeight, sub_nonneg, Real.exp_le_one_iff]
  exact neg_nonpos.mpr hx

omit [TopologicalSpace W] in
theorem boundaryHeight_lt_one (ρ : W → ℝ) (x : W) : boundaryHeight ρ x < 1 := by
  rw [boundaryHeight, sub_lt_self_iff]
  exact Real.exp_pos _

omit [TopologicalSpace W] in
theorem boundaryHeight_pos {ρ : W → ℝ} {x : W} (hx : 0 < ρ x) :
    0 < boundaryHeight ρ x := by
  rw [boundaryHeight, sub_pos, Real.exp_lt_one_iff]
  exact neg_neg_of_pos hx

omit [TopologicalSpace W] in
@[simp] theorem boundaryHeight_eq_zero {ρ : W → ℝ} {x : W} (hx : ρ x = 0) :
    boundaryHeight ρ x = 0 := by simp [boundaryHeight, hx]

omit [TopologicalSpace W] in
theorem boundaryHeight_eq_zero_iff {ρ : W → ℝ} {x : W} (hx : 0 ≤ ρ x) :
    boundaryHeight ρ x = 0 ↔ ρ x = 0 := by
  refine ⟨fun h ↦ ?_, boundaryHeight_eq_zero⟩
  by_contra hne
  exact (boundaryHeight_pos (lt_of_le_of_ne hx (Ne.symm hne))).ne' h

omit [TopologicalSpace W] in
theorem triadInterpolation_mem_Icc {ρ χ : W → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (x : W) : triadInterpolation ρ χ x ∈ Icc 0 1 := by
  have ha0 := hχ x |>.1
  have ha1 := hχ x |>.2
  have hr0 := boundaryHeight_nonneg (hρ x)
  have hr1 := boundaryHeight_lt_one ρ x
  have he : 0 < 1 - boundaryHeight ρ x := sub_pos.mpr hr1
  rw [triadInterpolation]
  constructor <;> nlinarith [mul_nonneg ha0 hr0, mul_nonneg (sub_nonneg.mpr ha1) he.le]

omit [TopologicalSpace W] in
theorem triadInterpolation_eq_zero_iff {ρ χ : W → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (x : W) :
    triadInterpolation ρ χ x = 0 ↔ χ x = 0 ∧ ρ x = 0 := by
  rw [triadInterpolation, one_sub_mul_add_mul_one_sub_eq_zero_iff (hχ x).1 (hχ x).2
    (boundaryHeight_nonneg (hρ x)) (boundaryHeight_lt_one ρ x)]
  exact and_congr_right fun _ ↦ boundaryHeight_eq_zero_iff (hρ x)

omit [TopologicalSpace W] in
theorem triadInterpolation_eq_one_iff {ρ χ : W → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (x : W) :
    triadInterpolation ρ χ x = 1 ↔ χ x = 1 ∧ ρ x = 0 := by
  rw [triadInterpolation, one_sub_mul_add_mul_one_sub_eq_one_iff (hχ x).1 (hχ x).2
    (boundaryHeight_nonneg (hρ x)) (boundaryHeight_lt_one ρ x)]
  exact and_congr_right fun _ ↦ boundaryHeight_eq_zero_iff (hρ x)


theorem notMem_criticalPoints_boundaryHeight {ρ : W → ℝ} {x : W}
    (hρ : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) ρ x)
    (hd : mvfderiv (𝓡∂ (n + 1)) ρ x ≠ 0) : x ∉ criticalPoints (𝓡∂ (n + 1)) (boundaryHeight ρ) := by
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hφ : deriv φ (ρ x) ≠ 0 := by simp [φ, deriv_comp_neg]
  have heq : boundaryHeight ρ = φ ∘ ρ := rfl
  rw [heq, mem_criticalPoints_scalar_comp_iff hρ hφ,
    mem_criticalPoints]
  exact hd

theorem criticalPoints_one_sub_boundaryHeight {ρ : W → ℝ}
    (hρ : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) ρ) :
    criticalPoints (𝓡∂ (n + 1)) (fun x ↦ 1 - boundaryHeight ρ x) =
      criticalPoints (𝓡∂ (n + 1)) (boundaryHeight ρ) := by
  ext x
  rw [show (fun x ↦ 1 - boundaryHeight ρ x) =
      (fun _ : W ↦ (1 : ℝ)) - boundaryHeight ρ from rfl,
    mem_criticalPoints, mem_criticalPoints, mvfderiv_sub
    ((contMDiff_const (n := ∞)).mdifferentiableAt (by simp))
    ((mdifferentiable_boundaryHeight hρ x)), mvfderiv_const, zero_sub,
    neg_eq_zero]


theorem triadInterpolation_apply_eq_zero_iff {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχ₀ : ∀ᶠ x in 𝓝ˢ V₀, χ x = 0)
    (hχ₁ : ∀ᶠ x in 𝓝ˢ V₁, χ x = 1) (x : W) :
    triadInterpolation ρ χ x = 0 ↔ x ∈ V₀ := by
  have hρn (y : W) : 0 ≤ ρ y := hρ.nonneg (mem_univ y)
  rw [triadInterpolation_eq_zero_iff hρn hχ]
  constructor
  · rintro ⟨hxχ, hxρ⟩
    have hb := (hρ.eq_zero_iff (mem_univ x)).1 hxρ
    rw [hV] at hb
    rcases hb with hx₀ | hx₁
    · exact hx₀
    · have heq := hχ₁.self_of_nhdsSet x hx₁
      rw [hxχ] at heq
      exact (zero_ne_one heq).elim
  · intro hx₀
    have hb : x ∈ (𝓡∂ (n + 1)).boundary W := by rw [hV]; exact Or.inl hx₀
    exact ⟨hχ₀.self_of_nhdsSet x hx₀, hρ.eq_zero x (mem_univ x) hb⟩

theorem triadInterpolation_apply_eq_one_iff {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ)
    (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχ₀ : ∀ᶠ x in 𝓝ˢ V₀, χ x = 0)
    (hχ₁ : ∀ᶠ x in 𝓝ˢ V₁, χ x = 1) (x : W) :
    triadInterpolation ρ χ x = 1 ↔ x ∈ V₁ := by
  have hρn (y : W) : 0 ≤ ρ y := hρ.nonneg (mem_univ y)
  rw [triadInterpolation_eq_one_iff hρn hχ]
  constructor
  · rintro ⟨hxχ, hxρ⟩
    have hb := (hρ.eq_zero_iff (mem_univ x)).1 hxρ
    rw [hV] at hb
    rcases hb with hx₀ | hx₁
    · have heq := hχ₀.self_of_nhdsSet x hx₀
      rw [hxχ] at heq
      exact (one_ne_zero heq).elim
    · exact hx₁
  · intro hx₁
    have hb : x ∈ (𝓡∂ (n + 1)).boundary W := by rw [hV]; exact Or.inr hx₁
    exact ⟨hχ₁.self_of_nhdsSet x hx₁, hρ.eq_zero x (mem_univ x) hb⟩

/-- The explicit interpolation associated to a boundary-defining function and an endpoint cutoff
is a triad function. -/
-- The direct endpoint-fibre argument avoids `isTriadFunction_iff_mapsTo_criticalPoints_Ioo`,
-- whose range characterization needs `CompactSpace W`; the seed thus supports sigma-compact `W`.
theorem isTriadFunction_triadInterpolation {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ)
    (hχ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ)
    (hχ₀ : ∀ᶠ x in 𝓝ˢ V₀, χ x = 0) (hχ₁ : ∀ᶠ x in 𝓝ˢ V₁, χ x = 1)
    (hχr : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ (triadInterpolation ρ χ) where
  contMDiff := contMDiff_triadInterpolation (contMDiffOn_univ.1 hρ.contMDiffOn) hχ
  mem_Icc := triadInterpolation_mem_Icc (fun x ↦ hρ.nonneg (mem_univ x)) hχr
  preimage_zero := Set.ext <| triadInterpolation_apply_eq_zero_iff hV hρ hχr hχ₀ hχ₁
  preimage_one := Set.ext <| triadInterpolation_apply_eq_one_iff hV hρ hχr hχ₀ hχ₁
  disjoint_criticalPoints_boundary := by
    rw [disjoint_left]
    intro x hxc hxb
    have hρs := contMDiffOn_univ.1 hρ.contMDiffOn
    have hn := notMem_criticalPoints_boundaryHeight (hρs.mdifferentiableAt (by simp))
      (hρ.mvfderiv_ne_zero x (mem_univ x) hxb)
    rw [hV] at hxb
    rcases hxb with hx₀ | hx₁
    · have heq : triadInterpolation ρ χ =ᶠ[𝓝 x] boundaryHeight ρ := by
        filter_upwards [hχ₀.filter_mono (nhds_le_nhdsSet hx₀)] with y hy
        simp [triadInterpolation, hy]
      exact hn (heq.mem_criticalPoints_iff.1 hxc)
    · have heq : triadInterpolation ρ χ =ᶠ[𝓝 x] fun y ↦ 1 - boundaryHeight ρ y := by
        filter_upwards [hχ₁.filter_mono (nhds_le_nhdsSet hx₁)] with y hy
        simp [triadInterpolation, hy]
      rw [← criticalPoints_one_sub_boundaryHeight (hρs.mdifferentiable (by simp))] at hn
      exact hn (heq.mem_criticalPoints_iff.1 hxc)

section InteriorApproximation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]



/-- Construct the protected interior approximation, preserving a closed neighbourhood of the
boundary and controlling its values on the complementary compact set. -/
private theorem exists_relative_approximation
    {V₀ V₁ : Set M} (hV : I.boundary M = V₀ ∪ V₁)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsTriadFunction I V₀ V₁ f₀) :
    ∃ (U : Set M) (K C : Set (I.interior M))
      (g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯),
      IsOpen U ∧ I.boundary M ⊆ U ∧ closure U ⊆ (criticalPoints I f₀)ᶜ ∧
      C = Subtype.val ⁻¹' closure U ∧ K ∪ C = univ ∧ HasCompactSupport (fun y ↦ g y - f₀ y) ∧
      tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ ∧ IsMorseOn 𝓘(ℝ, E) g K ∧
      ∀ x ∈ K, dist (g x) (f₀ x) < min (f₀ x) (1 - f₀ x) / 2 := by
  let N : Set M := (criticalPoints I f₀)ᶜ
  have hN : IsOpen N := hf.isClosed_criticalPoints.isOpen_compl
  have hbN : I.boundary M ⊆ N := hN.mem_nhdsSet.1 hf.compl_criticalPoints_mem_nhdsSet_boundary
  obtain ⟨U, hU, hbU, hclU⟩ := normal_exists_closure_subset
    (I.isClosed_boundary (n := ∞) (by simp)) hN hbN
  have hKint : Uᶜ ⊆ I.interior M := by rw [← I.compl_boundary]; exact compl_subset_compl.mpr hbU
  let K : Set (I.interior M) := Subtype.val ⁻¹' Uᶜ
  let C : Set (I.interior M) := Subtype.val ⁻¹' closure U
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage'
    hU.isClosed_compl.isCompact (by simpa only [Subtype.range_coe] using hKint)
  have hC : IsClosed C := isClosed_closure.preimage continuous_subtypeVal
  let F₀ : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯ :=
    ⟨f₀ ∘ Subtype.val, f₀.contMDiff.comp I.contMDiff_subtypeVal_interior⟩
  have hfKC : IsMorseOn 𝓘(ℝ, E) F₀ (K ∩ C) := by
    rw [isMorseOn_iff_criticalPoints]
    refine ⟨F₀.contMDiff.contMDiffOn, fun x hx hxc ↦ ?_⟩
    exact ((hclU hx.2) ((criticalPoints_comp_subtypeVal_interior f₀).le hxc)).elim
  let ε : I.interior M → ℝ := fun x ↦ min (F₀ x) (1 - F₀ x) / 2
  have hεc : Continuous ε :=
    (F₀.contMDiff.continuous.min (continuous_const.sub F₀.contMDiff.continuous)).div_const 2
  have hε0 (x : I.interior M) : 0 < ε x := half_pos
    (lt_min (hf.mem_Ioo_of_mem_interior hV x.property).1
      (sub_pos.mpr (hf.mem_Ioo_of_mem_interior hV x.property).2))
  let 𝒰 : Set C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯ :=
    {g | ∀ x ∈ K, dist (g x) (F₀ x) < ε x}
  have h𝒰 : 𝒰 ∈ 𝓝 F₀ := F₀.eventually_forall_dist_lt hK hεc fun x _ ↦ hε0 x
  obtain ⟨g, hg𝒰, hgK, hgc, hgs⟩ :=
    F₀.exists_isMorseOn_hasCompactSupport_sub_compl hK hC hfKC h𝒰
  have hcover : K ∪ C = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · exact Or.inr (subset_closure (not_not.mp hx))
  refine ⟨U, K, C, g, hU, hbU, hclU, rfl, hcover, ?_, ?_, hgK, ?_⟩
  · simpa only [F₀, ContMDiffMap.coeFn_mk, Function.comp_apply] using hgc
  · simpa only [F₀, ContMDiffMap.coeFn_mk, Function.comp_apply] using hgs
  · simpa only [ε, F₀, 𝒰, ContMDiffMap.coeFn_mk, Function.comp_apply, Set.mem_ofPred_eq] using hg𝒰

omit [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- The pointwise tolerance and local agreement with the seed force all approximant values into
`(0, 1)`. -/
private theorem mem_Ioo_of_approximation
    {V₀ V₁ : Set M} (hV : I.boundary M = V₀ ∪ V₁)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} {g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯}
    (hf : IsTriadFunction I V₀ V₁ f₀)
    {K C : Set (I.interior M)}
    (hcover : K ∪ C = univ) (hgs : tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ)
    (hgdist : ∀ x ∈ K, dist (g x) (f₀ x) < min (f₀ x) (1 - f₀ x) / 2)
    (x : I.interior M) : g x ∈ Ioo 0 1 := by
  by_cases hxK : x ∈ K
  · have hd := abs_lt.1 (hgdist x hxK)
    have _hf₀x := hf.mem_Ioo_of_mem_interior hV x.property
    have hm₀ := min_le_left (f₀ x) (1 - f₀ x)
    have hm₁ := min_le_right (f₀ x) (1 - f₀ x)
    constructor <;> nlinarith
  · have hxC : x ∈ C := (show x ∈ K ∪ C from hcover.symm ▸ mem_univ x).resolve_left hxK
    rw [(eventuallyEq_of_tsupport_sub_subset_compl hgs hxC).self_of_nhds]
    exact hf.mem_Ioo_of_mem_interior hV x.property

omit [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- The interior approximant is globally Morse. -/
private theorem isMorse_of_approximation {U : Set M} {K C : Set (I.interior M)}
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} {g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯}
    (hclU : closure U ⊆ (criticalPoints I f₀)ᶜ)
    (hC : C = Subtype.val ⁻¹' closure U) (hcover : K ∪ C = univ)
    (hgs : tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ) (hgK : IsMorseOn 𝓘(ℝ, E) g K) :
    IsMorse 𝓘(ℝ, E) g := by
  have hgC : IsMorseOn 𝓘(ℝ, E) g C := by
    rw [isMorseOn_iff_criticalPoints]
    refine ⟨g.contMDiff.contMDiffOn, fun x hx hxc ↦ ?_⟩
    have hc₀ : x ∈ criticalPoints 𝓘(ℝ, E) (f₀ ∘ Subtype.val) :=
      (eventuallyEq_of_tsupport_sub_subset_compl hgs hx).mem_criticalPoints_iff.1 hxc
    exact ((hclU (hC.le hx)) ((criticalPoints_comp_subtypeVal_interior f₀).le hc₀)).elim
  rw [← isMorseOn_univ, ← hcover, isMorseOn_iff_criticalPoints]
  refine ⟨g.contMDiff.contMDiffOn, fun x hx hxc ↦ ?_⟩
  exact hx.elim (fun hxK ↦ hgK.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hxK hxc)
    (fun hxC ↦ hgC.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hxC hxc)

/-- The interior approximation extends to an interiorly supported perturbation which is a triad
function and is Morse on the interior. -/
private theorem exists_extended_of_approximation
    {V₀ V₁ : Set M} (hV : I.boundary M = V₀ ∪ V₁)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} {g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯}
    (hf : IsTriadFunction I V₀ V₁ f₀)
    {U : Set M} {K C : Set (I.interior M)} (hU : IsOpen U) (hbU : I.boundary M ⊆ U)
    (hclU : closure U ⊆ (criticalPoints I f₀)ᶜ) (hC : C = Subtype.val ⁻¹' closure U)
    (hcover : K ∪ C = univ) (hgc : HasCompactSupport (fun y ↦ g y - f₀ y))
    (hgs : tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ) (hgK : IsMorseOn 𝓘(ℝ, E) g K)
    (hgdist : ∀ x ∈ K, dist (g x) (f₀ x) < min (f₀ x) (1 - f₀ x) / 2) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction I V₀ V₁ f ∧ IsMorseOn I f (I.interior M) ∧
        tsupport (fun y ↦ f y - f₀ y) ⊆ I.interior M := by
  have hKint : Uᶜ ⊆ I.interior M := by rw [← I.compl_boundary]; exact compl_subset_compl.mpr hbU
  let δ : M → ℝ := Subtype.val.extend (fun x ↦ g x - f₀ x) 0
  have hδsupp : tsupport δ ⊆ Uᶜ := by
    refine (hgc.tsupport_extend_zero_subset continuous_subtypeVal).trans ?_
    rintro y ⟨x, hxT, rfl⟩
    exact fun hxU ↦ hgs hxT (hC.ge (subset_closure hxU))
  have hδsmooth : ContMDiff I 𝓘(ℝ) ∞ δ :=
    ContMDiff.extend_zero_of_tsupport_subset_interior I
      (g.contMDiff.sub (f₀.contMDiff.comp I.contMDiff_subtypeVal_interior))
      (hδsupp.trans hKint)
  let f : M → ℝ := f₀ + δ
  have hfs : ContMDiff I 𝓘(ℝ) ∞ f := f₀.contMDiff.add hδsmooth
  have hf_int (x : I.interior M) : f (x : M) = g x := by
    simp only [f, δ, Pi.add_apply, Subtype.val_injective.extend_apply]
    ring
  have hfU : EqOn f f₀ U := by
    intro x hxU
    have hδx : δ x = 0 := image_eq_zero_of_notMem_tsupport fun hxT ↦ hδsupp hxT hxU
    simp [f, hδx]
  have hfm : IsMorseOn I f (I.interior M) := by
    apply (isMorse_comp_subtypeVal_interior_iff hfs.contMDiffOn).1
    rw [show f ∘ (Subtype.val : I.interior M → M) = g from funext hf_int]
    exact isMorse_of_approximation hclU hC hcover hgs hgK
  refine ⟨⟨f, hfs⟩, isTriadFunction_of_eqOn_boundary_of_mem_Ioo hV hf hfs hU hbU hfU
    hf_int (mem_Ioo_of_approximation hV hf hcover hgs hgdist), hfm, ?_⟩
  have hfd : (fun y ↦ f y - f₀ y) = δ := by
    funext y
    simp [f]
  have hs : tsupport δ ⊆ I.interior M := hδsupp.trans hKint
  rw [← hfd] at hs
  simpa only [ContMDiffMap.coeFn_mk] using hs

/-- A triad function has an interior perturbation which is again a triad function and is Morse on
the interior, with the difference supported topologically in the interior. -/
theorem IsTriadFunction.exists_isTriadFunction_isMorseOn_interior
    {V₀ V₁ : Set M} (hV : I.boundary M = V₀ ∪ V₁)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsTriadFunction I V₀ V₁ f₀) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction I V₀ V₁ f ∧ IsMorseOn I f (I.interior M) ∧
        tsupport (fun y ↦ f y - f₀ y) ⊆ I.interior M := by
  obtain ⟨U, K, C, g, hU, hbU, hclU, hC, hcover, hgc, hgs, hgK, hgdist⟩ :=
    exists_relative_approximation hV hf
  exact exists_extended_of_approximation hV hf hU hbU hclU hC hcover hgc hgs hgK hgdist


end InteriorApproximation


section ExplicitSeed

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
  [T2Space W] [SigmaCompactSpace W]

/-- Every Hausdorff sigma-compact triad modelled on a Euclidean half-space carries a triad
function. -/
theorem exists_isTriadFunction_of_isClosed {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯, IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f := by
  let _ : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  let _ : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) W
  obtain ⟨ρ, hρ⟩ := exists_isBoundaryDefiningFunctionOn_univ (n := n) (M := W)
  obtain ⟨χ, hχ₀, hχ₁, hχr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡∂ (n + 1)) (n := ⊤) hV₀ hV₁ hd
  exact ⟨⟨triadInterpolation ρ χ,
    contMDiff_triadInterpolation (contMDiffOn_univ.1 hρ.contMDiffOn) χ.contMDiff⟩,
    isTriadFunction_triadInterpolation hV hρ χ.contMDiff hχ₀ hχ₁ hχr⟩

end ExplicitSeed

section Excellent

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
  [T2Space W] [CompactSpace W]

/-- **Excellent Morse functions exist on every compact triad.** -/
theorem exists_isTriadFunction_isExcellent {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f := by
  obtain ⟨f₀, hf₀⟩ := exists_isTriadFunction_of_isClosed hV₀ hV₁ hd hV
  obtain ⟨f, hf, hfm, -⟩ := hf₀.exists_isTriadFunction_isMorseOn_interior hV
  obtain ⟨g, -, hg, hge, -⟩ := hf.exists_isTriadFunction_isExcellent hV hfm univ_mem
  exact ⟨g, hg, hge⟩

end Excellent

end TauCeti
