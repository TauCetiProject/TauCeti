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
import TauCeti.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.Morse.Generic.Strong
import TauCeti.Geometry.Manifold.Morse.ScalarComposition

/-!
# Existence of excellent Morse functions on compact triads

Every compact triad modelled on a Euclidean half-space carries an excellent Morse function.
The initial triad-function construction is available more generally on Hausdorff sigma-compact
manifolds. On a compact manifold, every triad function whose two prescribed ends lie in the
boundary has an interior perturbation which is Morse on the interior and whose difference from the
original function has topological support contained in the interior. The initial function
interpolates between `1 - exp (-ρ)` and its complement, where `ρ` defines the boundary and a
cutoff is `0` near `V₀` and `1` near `V₁`.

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

/-- `boundaryHeight ρ` is `1 - exp (-ρ)`. It is always strictly less than `1`, and lies in
`[0, 1)` where `ρ` is nonnegative. -/
private noncomputable def boundaryHeight (ρ : W → ℝ) (x : W) : ℝ := 1 - Real.exp (-ρ x)

/-- Interpolate between `1 - exp (-ρ)` and its complement, where `ρ` is a boundary-defining
function and `χ` is a cutoff that is `0` near the first end and `1` near the second. -/
private noncomputable def triadInterpolation (ρ χ : W → ℝ) (x : W) : ℝ :=
  AffineMap.lineMap (boundaryHeight ρ x) (1 - boundaryHeight ρ x) (χ x)

omit [TopologicalSpace W] in
/-- The defining equation for `boundaryHeight`. -/
private theorem boundaryHeight_apply (ρ : W → ℝ) (x : W) :
    boundaryHeight ρ x = 1 - Real.exp (-ρ x) :=
  (rfl)

omit [TopologicalSpace W] in
/-- The expanded evaluation equation for `triadInterpolation`. -/
private theorem triadInterpolation_apply (ρ χ : W → ℝ) (x : W) : triadInterpolation ρ χ x =
    (1 - χ x) * boundaryHeight ρ x + χ x * (1 - boundaryHeight ρ x) := by
  rw [triadInterpolation, AffineMap.lineMap_apply_ring]

omit [TopologicalSpace W] in
/-- At a zero of the cutoff, triad interpolation is the boundary height. -/
@[simp] private theorem triadInterpolation_of_eq_zero {ρ χ : W → ℝ} {x : W} (hx : χ x = 0) :
    triadInterpolation ρ χ x = boundaryHeight ρ x := by simp [triadInterpolation_apply, hx]

omit [TopologicalSpace W] in
/-- At a point where the cutoff is one, triad interpolation is one minus the boundary height. -/
@[simp] private theorem triadInterpolation_of_eq_one {ρ χ : W → ℝ} {x : W} (hx : χ x = 1) :
    triadInterpolation ρ χ x = 1 - boundaryHeight ρ x := by simp [triadInterpolation_apply, hx]

/-- The boundary height has the same regularity as the original function. -/
private theorem _root_.ContMDiff.boundaryHeight {ρ : W → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) k ρ) :
    ContMDiff I 𝓘(ℝ) k (boundaryHeight ρ) := by
  rw [show TauCeti.boundaryHeight ρ = fun x ↦ 1 - Real.exp (-ρ x) from
    funext fun x ↦ boundaryHeight_apply ρ x]
  exact contMDiff_const.sub (Real.contDiff_exp.contMDiff.comp hρ.neg)

/-- Triad interpolation has the common regularity of its two inputs. -/
private theorem _root_.ContMDiff.triadInterpolation {ρ χ : W → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) k ρ)
    (hχ : ContMDiff I 𝓘(ℝ) k χ) :
    ContMDiff I 𝓘(ℝ) k (triadInterpolation ρ χ) :=
  (ContMDiff.boundaryHeight hρ).lineMap
    (contMDiff_const.sub (ContMDiff.boundaryHeight hρ)) hχ

omit [TopologicalSpace W] in
/-- The boundary height is nonnegative at a nonnegative point of the original function. -/
private theorem boundaryHeight_nonneg {ρ : W → ℝ} {x : W} (hx : 0 ≤ ρ x) :
    0 ≤ boundaryHeight ρ x := by
  rw [boundaryHeight_apply, sub_nonneg, Real.exp_le_one_iff]
  exact neg_nonpos.mpr hx

omit [TopologicalSpace W] in
/-- The boundary height is strictly below one everywhere. -/
private theorem boundaryHeight_lt_one (ρ : W → ℝ) (x : W) : boundaryHeight ρ x < 1 := by
  rw [boundaryHeight_apply, sub_lt_self_iff]
  exact Real.exp_pos _

omit [TopologicalSpace W] in
/-- The boundary height vanishes exactly when the original function vanishes. -/
@[simp] private theorem boundaryHeight_eq_zero_iff {ρ : W → ℝ} {x : W} :
    boundaryHeight ρ x = 0 ↔ ρ x = 0 := by
  rw [boundaryHeight_apply, sub_eq_zero]
  constructor
  · intro h
    exact neg_eq_zero.1 ((Real.exp_eq_one_iff _).1 h.symm)
  · intro h
    rw [h]
    simp

omit [TopologicalSpace W] in
/-- Triad interpolation lies in `[0, 1]` where `ρ` is nonnegative and `χ` lies in `[0, 1]`. -/
private theorem triadInterpolation_mem_Icc {ρ χ : W → ℝ} {x : W} (hρ : 0 ≤ ρ x)
    (hχ : χ x ∈ Icc (0 : ℝ) 1) : triadInterpolation ρ χ x ∈ Icc 0 1 := by
  have hr : boundaryHeight ρ x ∈ Icc (0 : ℝ) 1 :=
    ⟨boundaryHeight_nonneg hρ, (boundaryHeight_lt_one ρ x).le⟩
  exact (convex_Icc (0 : ℝ) 1).lineMap_mem hr (Set.Icc.one_sub_mem hr) hχ

omit [TopologicalSpace W] in
/-- Where `ρ` is nonnegative and `χ` lies in `[0, 1]`, the interpolation vanishes exactly
when `χ` and `ρ` both vanish. -/
private theorem triadInterpolation_eq_zero_iff {ρ χ : W → ℝ} {x : W} (hρ : 0 ≤ ρ x)
    (hχ : χ x ∈ Icc (0 : ℝ) 1) :
    triadInterpolation ρ χ x = 0 ↔ χ x = 0 ∧ ρ x = 0 := by
  rw [triadInterpolation_apply, one_sub_mul_add_mul_eq_zero_iff hχ.1 hχ.2
    (boundaryHeight_nonneg hρ) (sub_pos.mpr (boundaryHeight_lt_one ρ x))]
  exact and_congr_right fun _ ↦ boundaryHeight_eq_zero_iff

omit [TopologicalSpace W] in
/-- Where `ρ` is nonnegative and `χ` lies in `[0, 1]`, the interpolation is one exactly
when `χ` is one and `ρ` vanishes. -/
private theorem triadInterpolation_eq_one_iff {ρ χ : W → ℝ} {x : W} (hρ : 0 ≤ ρ x)
    (hχ : χ x ∈ Icc (0 : ℝ) 1) :
    triadInterpolation ρ χ x = 1 ↔ χ x = 1 ∧ ρ x = 0 := by
  rw [triadInterpolation_apply]
  have h := one_sub_mul_add_mul_eq_zero_iff (a := 1 - χ x) (r := boundaryHeight ρ x)
    (s := 1 - boundaryHeight ρ x) (sub_nonneg.mpr hχ.2) (sub_le_self 1 hχ.1)
    (boundaryHeight_nonneg hρ) (sub_pos.mpr (boundaryHeight_lt_one ρ x))
  rw [show (1 - χ x) * boundaryHeight ρ x + χ x * (1 - boundaryHeight ρ x) = 1 ↔
      χ x * boundaryHeight ρ x + (1 - χ x) * (1 - boundaryHeight ρ x) = 0 by
    constructor <;> intro hx <;> nlinarith]
  have h' : χ x * boundaryHeight ρ x + (1 - χ x) * (1 - boundaryHeight ρ x) = 0 ↔
      1 - χ x = 0 ∧ boundaryHeight ρ x = 0 := by
    simpa only [sub_sub_cancel] using h
  exact h'.trans (and_congr (sub_eq_zero.trans eq_comm) boundaryHeight_eq_zero_iff)

/-- A nonzero derivative of the original function rules out criticality of the boundary height. -/
private theorem notMem_criticalPoints_boundaryHeight {ρ : W → ℝ} {x : W}
    (hd : mvfderiv I ρ x ≠ 0) : x ∉ criticalPoints I (boundaryHeight ρ) := by
  have hρ : MDifferentiableAt I 𝓘(ℝ) ρ x := by
    by_contra h
    exact hd (mvfderiv_zero_of_not_mdifferentiableAt h)
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hφ : deriv φ (ρ x) ≠ 0 := by simp [φ, deriv_comp_neg]
  have heq : boundaryHeight ρ = φ ∘ ρ := funext fun y ↦ boundaryHeight_apply ρ y
  rw [heq, mem_criticalPoints_scalar_comp_iff (f := ρ) (φ := φ) hρ hφ, mem_criticalPoints]
  exact hd

section EuclideanSeed

variable {n : ℕ} [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- Let `ρ` be a boundary defining function, let the boundary be `V₀ ∪ V₁`, and suppose `χ = b`
on `V₁` and `a ≠ b`. Then a point with `χ = a` and `ρ = 0` lies in `V₀`. Nothing is assumed on
`V₀`. -/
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
private theorem triadInterpolation_eq_zero_iff_mem {V₀ V₁ : Set W}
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
private theorem triadInterpolation_eq_one_iff_mem {V₀ V₁ : Set W}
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

/-- If `ρ` defines the boundary, `χ` is smooth with values in `[0, 1]`, `χ` is `0` near `V₀`
and `1` near `V₁`, and `V₀`, `V₁` partition the boundary, then `triadInterpolation ρ χ` is a
triad function. -/
private theorem isTriadFunction_triadInterpolation {V₀ V₁ : Set W}
    (hV : (𝓡∂ (n + 1)).boundary W = V₀ ∪ V₁) {ρ χ : W → ℝ}
    (hρ : IsBoundaryDefiningFunctionOn n ρ univ)
    (hχ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ)
    (hχ₀ : ∀ᶠ x in 𝓝ˢ V₀, χ x = 0) (hχ₁ : ∀ᶠ x in 𝓝ˢ V₁, χ x = 1)
    (hχr : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    IsTriadFunction (𝓡∂ (n + 1)) V₀ V₁ (triadInterpolation ρ χ) where
  contMDiff := ContMDiff.triadInterpolation (contMDiffOn_univ.1 hρ.contMDiffOn) hχ
  mem_Icc := fun x ↦ triadInterpolation_mem_Icc (hρ.nonneg (mem_univ x)) (hχr x)
  preimage_zero := Set.ext fun x ↦ triadInterpolation_eq_zero_iff_mem hV hρ (hχr x)
    (fun y hy ↦ hχ₀.self_of_nhdsSet y hy) (fun y hy ↦ hχ₁.self_of_nhdsSet y hy)
  preimage_one := Set.ext fun x ↦ triadInterpolation_eq_one_iff_mem hV hρ (hχr x)
    (fun y hy ↦ hχ₀.self_of_nhdsSet y hy) (fun y hy ↦ hχ₁.self_of_nhdsSet y hy)
  disjoint_criticalPoints_boundary := by
    rw [disjoint_left]
    intro x hxc hxb
    have hρs := contMDiffOn_univ.1 hρ.contMDiffOn
    have hn := notMem_criticalPoints_boundaryHeight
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
boundary and controlling its values everywhere. -/
private theorem exists_relative_approximation
    {V₀ V₁ : Set M} (hV : V₀ ∪ V₁ ⊆ I.boundary M)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsTriadFunction I V₀ V₁ f₀) :
    ∃ (U : Set M) (C : Set (I.interior M))
      (g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯),
      IsOpen U ∧ I.boundary M ⊆ U ∧ C = Subtype.val ⁻¹' closure U ∧
      IsMorse 𝓘(ℝ, E) g ∧ (∀ x, g x ∈ Ioo 0 1) ∧
      tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ := by
  let N : Set M := (criticalPoints I f₀)ᶜ
  have hN : IsOpen N := hf.isClosed_criticalPoints.isOpen_compl
  have hbN : I.boundary M ⊆ N := hN.mem_nhdsSet.1 hf.compl_criticalPoints_mem_nhdsSet_boundary
  obtain ⟨U, hU, hbU, hclU⟩ := normal_exists_closure_subset
    (I.isClosed_boundary (n := ∞) (by simp)) hN hbN
  let C : Set (I.interior M) := Subtype.val ⁻¹' closure U
  have hC : IsClosed C := isClosed_closure.preimage continuous_subtypeVal
  let F₀ : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯ :=
    ⟨f₀ ∘ Subtype.val, f₀.contMDiff.comp I.contMDiff_subtypeVal_interior⟩
  have hfC : IsMorseOn 𝓘(ℝ, E) F₀ C := by
    rw [isMorseOn_iff_criticalPoints]
    refine ⟨F₀.contMDiff.contMDiffOn, fun x hx hxc ↦ ?_⟩
    exact ((hclU hx) ((criticalPoints_comp_subtypeVal_interior f₀).le hxc)).elim
  let _ : SigmaCompactSpace (I.interior M) :=
    Manifold.sigmaCompactSpace_opens I ⟨I.interior M, I.isOpen_interior_of_finiteDimensional M⟩
  let ε : I.interior M → ℝ := fun x ↦ min (F₀ x) (1 - F₀ x)
  have hε : Continuous ε :=
    F₀.contMDiff.continuous.min (continuous_const.sub F₀.contMDiff.continuous)
  have hε₀ (x : I.interior M) : 0 < ε x := by
    have hx := hf.mem_Ioo_of_mem_interior hV x.property
    exact lt_min hx.1 (sub_pos.mpr hx.2)
  obtain ⟨g, -, hgm, hgε, hgs⟩ := F₀.exists_isMorse_mem_ball_sub_compl
    ContMDiffMap.StrongCkControl.empty hε hε₀ hC hfC
  refine ⟨U, C, g, hU, hbU, rfl, hgm, ?_, ?_⟩
  · intro x
    have hx : |g x - f₀ (x : M)| < min (f₀ (x : M)) (1 - f₀ (x : M)) := by
      simpa only [ε, F₀, ContMDiffMap.coeFn_mk, Function.comp_apply] using hgε x
    rw [abs_lt] at hx
    have hmin₀ := min_le_left (f₀ (x : M)) (1 - f₀ (x : M))
    have hmin₁ := min_le_right (f₀ (x : M)) (1 - f₀ (x : M))
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simpa only [F₀, ContMDiffMap.coeFn_mk, Function.comp_apply] using hgs

omit [CompactSpace M] [IsManifold I ∞ M] [T2Space M] in
/-- The interior approximation extends to an interiorly supported perturbation which is a triad
function and is Morse on the interior. -/
private theorem exists_extended_of_approximation
    {V₀ V₁ : Set M} (hV : V₀ ∪ V₁ ⊆ I.boundary M)
    {f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} {g : C^∞⟮𝓘(ℝ, E), I.interior M; 𝓘(ℝ), ℝ⟯}
    (hf : IsTriadFunction I V₀ V₁ f₀)
    {U : Set M} {C : Set (I.interior M)} (hU : IsOpen U) (hbU : I.boundary M ⊆ U)
    (hC : C = Subtype.val ⁻¹' closure U) (hgs : tsupport (fun y ↦ g y - f₀ y) ⊆ Cᶜ)
    (hgm : IsMorse 𝓘(ℝ, E) g) (hgval : ∀ x, g x ∈ Ioo 0 1) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      IsTriadFunction I V₀ V₁ f ∧ IsMorseOn I f (I.interior M) ∧
        tsupport (fun y ↦ f y - f₀ y) ⊆ I.interior M := by
  have hKint : Uᶜ ⊆ I.interior M := by rw [← I.compl_boundary]; exact compl_subset_compl.mpr hbU
  let δ : M → ℝ := Subtype.val.extend (fun x ↦ g x - f₀ x) 0
  have hδsupp : tsupport δ ⊆ Uᶜ := by
    refine closure_minimal (fun x hx ↦ ?_) hU.isClosed_compl
    obtain ⟨y, hy, rfl⟩ := Function.support_extend_zero_subset hx
    intro hyU
    exact hgs (subset_tsupport _ hy) (hC.ge (subset_closure hyU))
  have hδsmooth : ContMDiff I 𝓘(ℝ) ∞ δ := ContMDiff.extend_zero_of_tsupport_subset_interior I
    (g.contMDiff.sub (f₀.contMDiff.comp I.contMDiff_subtypeVal_interior)) (hδsupp.trans hKint)
  let f : M → ℝ := f₀ + δ
  have hfs : ContMDiff I 𝓘(ℝ) ∞ f := f₀.contMDiff.add hδsmooth
  have hf_int (x : I.interior M) : f (x : M) = g x := by
    simp only [f, δ, Pi.add_apply, Subtype.val_injective.extend_apply]; ring
  have hfU : EqOn f f₀ U := by
    intro x hxU
    have hδx : δ x = 0 := image_eq_zero_of_notMem_tsupport fun hxT ↦ hδsupp hxT hxU
    simp [f, hδx]
  have hfm : IsMorseOn I f (I.interior M) := by
    apply (isMorse_comp_subtypeVal_interior_iff).1
    rw [show f ∘ (Subtype.val : I.interior M → M) = g from funext hf_int]
    exact hgm
  have hgval' : MapsTo f (I.interior M) (Ioo 0 1) := fun x hx ↦ by
    rw [hf_int ⟨x, hx⟩]
    exact hgval ⟨x, hx⟩
  have heq : f =ᶠ[𝓝ˢ (I.boundary M)] f₀ := by
    filter_upwards [(hU.mem_nhdsSet.2 hbU)] with x hxU
    exact hfU hxU
  refine ⟨⟨f, hfs⟩, hf.of_eventuallyEq_nhdsSet_boundary_of_mapsTo_interior_Ioo
    hV hfs heq hgval', hfm, ?_⟩
  have hfd : (fun y ↦ f y - f₀ y) = δ := by funext y; simp [f]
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
  obtain ⟨U, C, g, hU, hbU, hC, hgm, hgval, hgs⟩ := exists_relative_approximation hV hf
  exact exists_extended_of_approximation hV hf hU hbU hC hgs hgm hgval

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

/-- Every compact Hausdorff triad modelled on a Euclidean half-space carries an excellent triad
function. -/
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
