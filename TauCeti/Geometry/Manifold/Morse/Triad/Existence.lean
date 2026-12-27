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
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Manifold.Morse.Generic.Relative
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Topology.Algebra.Support

/-!
# Existence of excellent Morse functions on compact triads

Every compact triad modelled on a Euclidean half-space carries an excellent Morse function.
The initial triad-function construction is available more generally on Hausdorff sigma-compact
manifolds. On a compact manifold, every triad function whose two prescribed ends lie in the
boundary has an interior perturbation which is Morse on the interior and whose difference from the
original function has topological support contained in the interior.

## Main results

* `IsClosed.exists_isTriadFunction`: existence of a triad function on a sigma-compact
  manifold with a closed boundary partition.
* `TauCeti.IsTriadFunction.exists_isTriadFunction_isMorseOn_interior`: an interiorly supported
  Morse perturbation of a triad function on a compact manifold.
* `IsClosed.exists_isTriadFunction_isExcellent`: existence of an excellent Morse triad
  function on every compact triad.

The explicit interval witnesses are `TauCeti.isTriadFunction_Icc` and `TauCeti.isExcellent_Icc`.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 6, §1.
-/



public section

open Filter Function Set TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]
  {k : WithTop ℕ∞}

/-- A bounded scalar height associated to a boundary-defining function. -/
@[expose] noncomputable def boundaryHeight (ρ : W → ℝ) (x : W) : ℝ := 1 - Real.exp (-ρ x)

/-- Interpolate between the boundary height at one end and one minus it at the other. -/
@[expose] noncomputable def triadInterpolation (ρ χ : W → ℝ) (x : W) : ℝ :=
  AffineMap.lineMap (boundaryHeight ρ x) (1 - boundaryHeight ρ x) (χ x)

omit [TopologicalSpace W] in
/-- The defining equation for `boundaryHeight`. -/
theorem boundaryHeight_apply (ρ : W → ℝ) (x : W) : boundaryHeight ρ x = 1 - Real.exp (-ρ x) := rfl

omit [TopologicalSpace W] in
/-- The expanded evaluation equation for `triadInterpolation`. -/
theorem triadInterpolation_apply (ρ χ : W → ℝ) (x : W) : triadInterpolation ρ χ x =
    (1 - χ x) * boundaryHeight ρ x + χ x * (1 - boundaryHeight ρ x) := by
  rw [triadInterpolation, AffineMap.lineMap_apply_ring]

omit [TopologicalSpace W] in
/-- At a zero of the cutoff, triad interpolation is the boundary height. -/
@[simp] theorem triadInterpolation_of_eq_zero {ρ χ : W → ℝ} {x : W} (hx : χ x = 0) :
    triadInterpolation ρ χ x = boundaryHeight ρ x := by simp [triadInterpolation_apply, hx]

omit [TopologicalSpace W] in
/-- At a point where the cutoff is one, triad interpolation is one minus the boundary height. -/
@[simp] theorem triadInterpolation_of_eq_one {ρ χ : W → ℝ} {x : W} (hx : χ x = 1) :
    triadInterpolation ρ χ x = 1 - boundaryHeight ρ x := by simp [triadInterpolation_apply, hx]

/-- The boundary height has the same regularity as the original function. -/
theorem _root_.ContMDiff.boundaryHeight {ρ : W → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) k ρ) :
    ContMDiff I 𝓘(ℝ) k (boundaryHeight ρ) := by
  exact contMDiff_const.sub (Real.contDiff_exp.contMDiff.comp hρ.neg)

/-- Triad interpolation has the common regularity of its two inputs. -/
theorem _root_.ContMDiff.triadInterpolation {ρ χ : W → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) k ρ)
    (hχ : ContMDiff I 𝓘(ℝ) k χ) :
    ContMDiff I 𝓘(ℝ) k (triadInterpolation ρ χ) := by
  exact (ContMDiff.boundaryHeight hρ).lineMap
    (contMDiff_const.sub (ContMDiff.boundaryHeight hρ)) hχ

omit [TopologicalSpace W] in
/-- The boundary height is nonnegative at a nonnegative point of the original function. -/
theorem boundaryHeight_nonneg {ρ : W → ℝ} {x : W} (hx : 0 ≤ ρ x) :
    0 ≤ boundaryHeight ρ x := by
  rw [boundaryHeight_apply, sub_nonneg, Real.exp_le_one_iff]
  exact neg_nonpos.mpr hx

omit [TopologicalSpace W] in
/-- The boundary height is strictly below one everywhere. -/
theorem boundaryHeight_lt_one (ρ : W → ℝ) (x : W) : boundaryHeight ρ x < 1 := by
  rw [boundaryHeight_apply, sub_lt_self_iff]
  exact Real.exp_pos _

omit [TopologicalSpace W] in
/-- The boundary height is positive at a positive point of the original function. -/
theorem boundaryHeight_pos {ρ : W → ℝ} {x : W} (hx : 0 < ρ x) :
    0 < boundaryHeight ρ x := by
  rw [boundaryHeight_apply, sub_pos, Real.exp_lt_one_iff]
  exact neg_neg_of_pos hx

omit [TopologicalSpace W] in
/-- The boundary height vanishes at a zero of the original function. -/
@[simp] theorem boundaryHeight_eq_zero {ρ : W → ℝ} {x : W} (hx : ρ x = 0) :
    boundaryHeight ρ x = 0 := by simp [boundaryHeight_apply, hx]

omit [TopologicalSpace W] in
/-- The boundary height vanishes exactly when the original function vanishes. -/
@[simp] theorem boundaryHeight_eq_zero_iff {ρ : W → ℝ} {x : W} :
    boundaryHeight ρ x = 0 ↔ ρ x = 0 := by
  rw [boundaryHeight_apply, sub_eq_zero]
  constructor
  · intro h
    exact neg_eq_zero.1 ((Real.exp_eq_one_iff _).1 h.symm)
  · intro h
    rw [h]
    simp

omit [TopologicalSpace W] in
/-- Triad interpolation lies in the unit interval at a point where both inputs are bounded. -/
theorem triadInterpolation_mem_Icc {ρ χ : W → ℝ} {x : W} (hρ : 0 ≤ ρ x)
    (hχ : χ x ∈ Icc (0 : ℝ) 1) : triadInterpolation ρ χ x ∈ Icc 0 1 := by
  have hr : boundaryHeight ρ x ∈ Icc (0 : ℝ) 1 :=
    ⟨boundaryHeight_nonneg hρ, (boundaryHeight_lt_one ρ x).le⟩
  exact (convex_Icc (0 : ℝ) 1).lineMap_mem hr (Set.Icc.one_sub_mem hr) hχ

omit [TopologicalSpace W] in
/-- At a point with local bounds, the interpolation vanishes exactly when both inputs vanish. -/
theorem triadInterpolation_eq_zero_iff {ρ χ : W → ℝ} {x : W} (hρ : 0 ≤ ρ x)
    (hχ : χ x ∈ Icc (0 : ℝ) 1) :
    triadInterpolation ρ χ x = 0 ↔ χ x = 0 ∧ ρ x = 0 := by
  rw [triadInterpolation_apply, one_sub_mul_add_mul_one_sub_eq_zero_iff hχ.1 hχ.2
    (boundaryHeight_nonneg hρ) (boundaryHeight_lt_one ρ x)]
  exact and_congr_right fun _ ↦ boundaryHeight_eq_zero_iff

omit [TopologicalSpace W] in
/-- At a point with local bounds, the interpolation is one exactly when the cutoff is one and the
original function vanishes. -/
theorem triadInterpolation_eq_one_iff {ρ χ : W → ℝ} {x : W} (hρ : 0 ≤ ρ x)
    (hχ : χ x ∈ Icc (0 : ℝ) 1) :
    triadInterpolation ρ χ x = 1 ↔ χ x = 1 ∧ ρ x = 0 := by
  rw [triadInterpolation_apply, one_sub_mul_add_mul_one_sub_eq_one_iff hχ.1 hχ.2
    (boundaryHeight_nonneg hρ) (boundaryHeight_lt_one ρ x)]
  exact and_congr_right fun _ ↦ boundaryHeight_eq_zero_iff

/-- A nonzero derivative of the original function rules out criticality of the boundary height. -/
theorem _root_.MDifferentiableAt.notMem_criticalPoints_boundaryHeight {ρ : W → ℝ} {x : W}
    (hd : mvfderiv I ρ x ≠ 0) : x ∉ criticalPoints I (boundaryHeight ρ) := by
  have hρ : MDifferentiableAt I 𝓘(ℝ) ρ x := by
    by_contra h
    exact hd (mvfderiv_zero_of_not_mdifferentiableAt h)
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hφ : deriv φ (ρ x) ≠ 0 := by simp [φ, deriv_comp_neg]
  have heq : boundaryHeight ρ = φ ∘ ρ := rfl
  rw [heq, mem_criticalPoints_scalar_comp_iff (f := ρ) (φ := φ) hρ hφ, mem_criticalPoints]
  exact hd

/-- Constant subtraction does not change the critical points of a real function. -/
theorem criticalPoints_const_sub (c : ℝ) (f : W → ℝ) :
    criticalPoints I (fun x ↦ c - f x) = criticalPoints I f := by
  ext x
  simp only [mem_criticalPoints, sub_eq_add_neg, TauCeti.mvfderiv_const_add,
    mvfderiv_fun_neg, neg_eq_zero]

section EuclideanSeed

variable {n : ℕ} [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- If `χ = a` on the first end and `χ = b` on the second, with `a ≠ b`, then `χ = a` and
`ρ = 0` force membership in the first end. -/
private theorem mem_first_end_of_chi_eq_and_rho_eq_zero
    {V₀ V₁ : Set W} (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ) {a b : ℝ} (hab : a ≠ b)
    (hχ₁ : ∀ x ∈ V₁, χ x = b)
    {x : W} (hχx : χ x = a) (hρx : ρ x = 0) : x ∈ V₀ := by
  have hb := (hρ.eq_zero_iff (mem_univ x)).1 hρx
  rw [hV] at hb
  rcases hb with hx₀ | hx₁
  · exact hx₀
  · have heq := hχ₁ x hx₁
    rw [hχx] at heq
    exact (hab heq).elim

/-- The zero fibre of triad interpolation is exactly the end where the cutoff is zero. -/
theorem triadInterpolation_apply_eq_zero_iff {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ) {x : W} (hχ : χ x ∈ Icc (0 : ℝ) 1)
    (hχ₀ : ∀ y ∈ V₀, χ y = 0) (hχ₁ : ∀ y ∈ V₁, χ y = 1) :
    triadInterpolation ρ χ x = 0 ↔ x ∈ V₀ := by
  rw [triadInterpolation_eq_zero_iff (hρ.nonneg (mem_univ x)) hχ]
  constructor
  · rintro ⟨hxχ, hxρ⟩
    exact mem_first_end_of_chi_eq_and_rho_eq_zero hV hρ zero_ne_one hχ₁ hxχ hxρ
  · intro hx₀
    have hb : x ∈ (𝓡∂ (n + 1)).boundary W := by rw [hV]; exact Or.inl hx₀
    exact ⟨hχ₀ x hx₀, hρ.eq_zero x (mem_univ x) hb⟩

/-- The one fibre of triad interpolation is exactly the end where the cutoff is one. -/
theorem triadInterpolation_apply_eq_one_iff {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ) {x : W} (hχ : χ x ∈ Icc (0 : ℝ) 1)
    (hχ₀ : ∀ y ∈ V₀, χ y = 0) (hχ₁ : ∀ y ∈ V₁, χ y = 1) :
    triadInterpolation ρ χ x = 1 ↔ x ∈ V₁ := by
  rw [triadInterpolation_eq_one_iff (hρ.nonneg (mem_univ x)) hχ]
  constructor
  · rintro ⟨hxχ, hxρ⟩
    have hswap : (𝓡∂ (n + 1)).boundary W = V₁ ∪ V₀ := hV.trans (union_comm _ _)
    exact mem_first_end_of_chi_eq_and_rho_eq_zero hswap hρ one_ne_zero hχ₀ hxχ hxρ
  · intro hx₁
    have hb : x ∈ (𝓡∂ (n + 1)).boundary W := by rw [hV]; exact Or.inr hx₁
    exact ⟨hχ₁ x hx₁, hρ.eq_zero x (mem_univ x) hb⟩

/-- The explicit interpolation associated to a boundary-defining function and an endpoint cutoff
is a triad function. -/
-- Local cutoff agreement is needed for the boundary critical-point argument; the fibre
-- characterizations themselves use only endpoint values.
theorem isTriadFunction_triadInterpolation {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ)
    (hχ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ)
    (hχ₀ : ∀ᶠ x in 𝓝ˢ V₀, χ x = 0) (hχ₁ : ∀ᶠ x in 𝓝ˢ V₁, χ x = 1)
    (hχr : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ (triadInterpolation ρ χ) where
  contMDiff := ContMDiff.triadInterpolation (contMDiffOn_univ.1 hρ.contMDiffOn) hχ
  mem_Icc := fun x ↦ triadInterpolation_mem_Icc (hρ.nonneg (mem_univ x)) (hχr x)
  preimage_zero := Set.ext fun x ↦ triadInterpolation_apply_eq_zero_iff hV hρ (hχr x)
    (fun y hy ↦ hχ₀.self_of_nhdsSet y hy) (fun y hy ↦ hχ₁.self_of_nhdsSet y hy)
  preimage_one := Set.ext fun x ↦ triadInterpolation_apply_eq_one_iff hV hρ (hχr x)
    (fun y hy ↦ hχ₀.self_of_nhdsSet y hy) (fun y hy ↦ hχ₁.self_of_nhdsSet y hy)
  disjoint_criticalPoints_boundary := by
    rw [disjoint_left]
    intro x hxc hxb
    have hρs := contMDiffOn_univ.1 hρ.contMDiffOn
    have hn := MDifferentiableAt.notMem_criticalPoints_boundaryHeight
      (hρ.mvfderiv_ne_zero x (mem_univ x) hxb)
    rw [hV] at hxb
    rcases hxb with hx₀ | hx₁
    · have heq : triadInterpolation ρ χ =ᶠ[𝓝 x] boundaryHeight ρ := by
        filter_upwards [hχ₀.filter_mono (nhds_le_nhdsSet hx₀)] with y hy
        simp [hy]
      exact hn (heq.mem_criticalPoints_iff.1 hxc)
    · have heq : triadInterpolation ρ χ =ᶠ[𝓝 x] fun y ↦ 1 - boundaryHeight ρ y := by
        filter_upwards [hχ₁.filter_mono (nhds_le_nhdsSet hx₁)] with y hy
        simp [hy]
      rw [← criticalPoints_const_sub (I := 𝓡∂ (n + 1)) (c := 1) (f := boundaryHeight ρ)] at hn
      exact hn (heq.mem_criticalPoints_iff.1 hxc)

end EuclideanSeed

section InteriorApproximation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]



/-- Construct the protected interior approximation, preserving a closed neighbourhood of the
boundary and controlling its values on the complementary compact set. -/
private theorem exists_relative_approximation
    {V₀ V₁ : Set M} (hV : V₀ ∪ V₁ ⊆ I.boundary M)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsTriadFunction I V₀ V₁ f₀) :
    ∃ (U : Set M) (K C : Set (I.interior M))
      (g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯),
      IsOpen U ∧ I.boundary M ⊆ U ∧ closure U ⊆ (criticalPoints I f₀)ᶜ ∧
      C = Subtype.val ⁻¹' closure U ∧ K ∪ C = univ ∧ HasCompactSupport (fun y ↦ g y - f₀ y) ∧
      tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ ∧ IsMorseOn 𝓘(ℝ, E) g K ∧
      MapsTo g K (Ioo 0 1) := by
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
  let 𝒰 : Set C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯ :=
    {g | MapsTo g K (Ioo 0 1)}
  have h𝒰 : 𝒰 ∈ 𝓝 F₀ := ContMDiffMap.eventually_mapsTo (f₀ := F₀) hK isOpen_Ioo
    (fun x _ ↦ hf.mem_Ioo_of_mem_interior hV x.property)
  obtain ⟨g, hg𝒰, hgK, hgc, hgs⟩ :=
    F₀.exists_isMorseOn_hasCompactSupport_sub_compl hK hC hfKC h𝒰
  have hcover : K ∪ C = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · exact Or.inr (subset_closure (not_not.mp hx))
  refine ⟨U, K, C, g, hU, hbU, hclU, rfl, hcover, ?_, ?_, hgK, ?_⟩
  · simpa only [F₀, ContMDiffMap.coeFn_mk, Function.comp_apply] using hgc
  · simpa only [F₀, ContMDiffMap.coeFn_mk, Function.comp_apply] using hgs
  · simpa only [F₀, 𝒰, ContMDiffMap.coeFn_mk, Function.comp_apply, Set.mem_ofPred_eq] using hg𝒰

omit [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- The prescribed values on `K` and local agreement with the seed force all approximant values
into `(0, 1)`. -/
private theorem mem_Ioo_of_approximation
    {V₀ V₁ : Set M} (hV : V₀ ∪ V₁ ⊆ I.boundary M)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} {g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯}
    (hf : IsTriadFunction I V₀ V₁ f₀)
    {K C : Set (I.interior M)}
    (hcover : K ∪ C = univ) (hgs : tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ)
    (hgval : MapsTo g K (Ioo 0 1))
    (x : I.interior M) : g x ∈ Ioo 0 1 := by
  by_cases hxK : x ∈ K
  · exact hgval hxK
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

omit [CompactSpace M] in
/-- The interior approximation extends to an interiorly supported perturbation which is a triad
function and is Morse on the interior. -/
private theorem exists_extended_of_approximation
    {V₀ V₁ : Set M} (hV : V₀ ∪ V₁ ⊆ I.boundary M)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} {g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯}
    (hf : IsTriadFunction I V₀ V₁ f₀)
    {U : Set M} {K C : Set (I.interior M)} (hU : IsOpen U) (hbU : I.boundary M ⊆ U)
    (hclU : closure U ⊆ (criticalPoints I f₀)ᶜ) (hC : C = Subtype.val ⁻¹' closure U)
    (hcover : K ∪ C = univ) (hgc : HasCompactSupport (fun y ↦ g y - f₀ y))
    (hgs : tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ) (hgK : IsMorseOn 𝓘(ℝ, E) g K)
    (hgval : MapsTo g K (Ioo 0 1)) :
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
    apply (ContMDiffOn.isMorse_comp_subtypeVal_interior_iff).1
    rw [show f ∘ (Subtype.val : I.interior M → M) = g from funext hf_int]
    exact isMorse_of_approximation hclU hC hcover hgs hgK
  have hgval' : MapsTo f (I.interior M) (Ioo 0 1) := fun x hx ↦ by
    rw [hf_int ⟨x, hx⟩]
    exact mem_Ioo_of_approximation hV hf hcover hgs hgval ⟨x, hx⟩
  refine ⟨⟨f, hfs⟩, isTriadFunction_of_eqOn_nhdsSet_boundary_of_mem_Ioo
    hV hf hfs hU hbU hfU hgval', hfm, ?_⟩
  have hfd : (fun y ↦ f y - f₀ y) = δ := by
    funext y
    simp [f]
  have hs : tsupport δ ⊆ I.interior M := hδsupp.trans hKint
  rw [← hfd] at hs
  simpa only [ContMDiffMap.coeFn_mk] using hs

/-- A triad function on a compact manifold, with both prescribed ends contained in the boundary,
has an interior perturbation which is again a triad function and is Morse on the interior, with the
difference supported topologically in the interior. -/
theorem IsTriadFunction.exists_isTriadFunction_isMorseOn_interior
    {V₀ V₁ : Set M} (hV : V₀ ∪ V₁ ⊆ I.boundary M)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsTriadFunction I V₀ V₁ f₀) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction I V₀ V₁ f ∧ IsMorseOn I f (I.interior M) ∧
        tsupport (fun y ↦ f y - f₀ y) ⊆ I.interior M := by
  obtain ⟨U, K, C, g, hU, hbU, hclU, hC, hcover, hgc, hgs, hgK, hgval⟩ :=
    exists_relative_approximation hV hf
  exact exists_extended_of_approximation hV hf hU hbU hclU hC hcover hgc hgs hgK hgval


end InteriorApproximation


section ExplicitSeed

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
  [T2Space W] [SigmaCompactSpace W]

/-- Every Hausdorff sigma-compact triad modelled on a Euclidean half-space carries a triad
function. -/
theorem _root_.IsClosed.exists_isTriadFunction {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯, IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f := by
  let _ : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  let _ : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (n + 1)) W
  obtain ⟨ρ, hρ⟩ := exists_isBoundaryDefiningFunctionOn_univ (n := n) (M := W)
  obtain ⟨χ, hχ₀, hχ₁, hχr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡∂ (n + 1)) (n := ⊤) hV₀ hV₁ hd
  exact ⟨⟨triadInterpolation ρ χ,
    ContMDiff.triadInterpolation (contMDiffOn_univ.1 hρ.contMDiffOn) χ.contMDiff⟩,
    isTriadFunction_triadInterpolation hV hρ χ.contMDiff hχ₀ hχ₁ hχr⟩

end ExplicitSeed

section Excellent

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
  [T2Space W] [CompactSpace W]

/-- **Excellent Morse functions exist on every compact triad.** -/
theorem _root_.IsClosed.exists_isTriadFunction_isExcellent {V₀ V₁ : Set W}
    (hV₀ : IsClosed V₀) (hV₁ : IsClosed V₁) (hd : Disjoint V₀ V₁)
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ f ∧ IsExcellent (𝓡∂ (n + 1)) f := by
  obtain ⟨f₀, hf₀⟩ := IsClosed.exists_isTriadFunction hV₀ hV₁ hd hV
  obtain ⟨f, hf, hfm, -⟩ := hf₀.exists_isTriadFunction_isMorseOn_interior hV.ge
  obtain ⟨g, -, hg, hge, -⟩ := hf.exists_isTriadFunction_isExcellent hV hfm univ_mem
  exact ⟨g, hg, hge⟩

end Excellent

end TauCeti
