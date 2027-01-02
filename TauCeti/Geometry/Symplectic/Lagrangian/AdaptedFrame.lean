/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Frames of tame complex structures adapted to two Lagrangian subspaces

Let `(V, ω)` be a finite-dimensional symplectic vector space, `J₀` a compatible almost complex
structure, and `L₀`, `L₁` two Lagrangian subspaces, not necessarily transverse. This file constructs
a smooth path `P` of linear endomorphisms of `V` such that, for every almost complex structure `J`
tamed by `ω`, the maps

`Φ_J(t) = P(t) - J P(t) J₀`, `t ∈ ℝ`,

are isomorphisms from `(V, J₀)` to `(V, J)`, that is, they are invertible and `J Φ_J = Φ_J J₀`
(`2⁻¹ Φ_J(t)` is the complex-linear part of `P(t)`, see
`TauCeti.isComplexLinear_complexLinearPart`), and `Φ_J(0)` and `Φ_J(1)` are the
identity on `L₀` and on `L₁`
(`TauCeti.SymplecticForm.Compatible.exists_contDiff_forall_isInvertible_sub_comp`). So a
family of tame structures `J(s, t)` over the strip `ℝ × [0, 1]` is trivialized by the frame
`Φ_{J(s, t)}(t)`, which preserves the boundary conditions `L₀` at `t = 0` and `L₁` at `t = 1`. The
frame depends on `J` through an affine map, so it has the regularity of `J`, and it makes sense for
an arbitrary linear map in place of `J`, such as a smooth approximation of a continuous family of
structures.

## The construction

Let `L` be Lagrangian and `π` the projection onto `L` along `J₀ L`. For `a ∈ [0, 1]` let
`P_a = 1 - a (1 - π)`. Then `P_1 = π`, and `π - J π J₀` is the map `x + J₀ y ↦ x + J y`, for
`x, y ∈ L`, which is the identity on `L`. On the other hand `P_0 = 1`, and `1 - J J₀` does not
depend on `L`. The map `P_a - J P_a J₀` is injective for every `a ∈ [0, 1]`: put `c = 1 - a`. If
`v = x + J₀ y` is in its kernel, then `p = P_a v = x + c J₀ y` and `q = P_a J₀ v = c J₀ x - y`
satisfy `p = J q`, while `ω(q, p) = -c (ω(x, J₀ x) + ω(y, J₀ y)) ≤ 0`, so `q = 0` because `J` is
tame. The path `P` runs from the projection of `L₀` through the identity at `t = 1/2` to the
projection of `L₁`.

## References

* D. McDuff and D. Salamon, *Introduction to symplectic topology*, 3rd ed., Section 2.5 (compatible
  and tame complex structures, and Lagrangian subspaces).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix C
  (trivializations of bundle pairs).
-/

public section

namespace TauCeti

namespace SymplecticForm

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}
  {J₀ J : AlmostComplexStructure V} {L : Submodule ℝ V}

/-- The projection `π` onto a Lagrangian subspace `L` along `J₀ L`, for a tame `J₀`: it is the
identity on `L`, and `π J₀ = J₀ (1 - π)`. -/
private theorem exists_projection [FiniteDimensional ℝ V] (hJ₀ : ω.Tames J₀)
    (hL : ω.IsLagrangian L) :
    ∃ π : V →ₗ[ℝ] V, (∀ v, π v ∈ L) ∧ (∀ v ∈ L, π v = v) ∧ (∀ v, J₀ (v - π v) ∈ L) ∧
      ∀ v, π (J₀ v) = J₀ (v - π v) := by
  have hM := hL.isMaximalTotallyReal_of_tames hJ₀
  have hπJ (v : V) : L.projection _ hM.isCompl (J₀ v) =
      J₀ (v - L.projection _ hM.isCompl v) := by
    have hv : v - L.projection _ hM.isCompl v = -J₀ (L.projection _ hM.isCompl (J₀ v)) := by
      rw [sub_eq_iff_eq_add', ← sub_eq_add_neg]
      exact (hM.sub_map_projection_map J₀.square_neg v).symm
    rw [hv, ← J₀.neg_apply, J₀.neg_apply, map_neg, J₀.apply_apply, neg_neg]
  exact ⟨L.projection _ hM.isCompl, Submodule.projection_apply_mem hM.isCompl,
    fun v hv ↦ Submodule.projection_apply_of_mem_left hM.isCompl hv,
    fun v ↦ hπJ v ▸ Submodule.projection_apply_mem hM.isCompl _, hπJ⟩

/-- Let `J₀` be compatible with `ω`, `J` tame, `L` isotropic and `0 ≤ c`. If `x, y ∈ L` satisfy
`x + c J₀ y = J (c J₀ x - y)`, then `x + J₀ y = 0`. -/
private theorem add_apply_eq_zero (hJ₀ : ω.Compatible J₀) (hJ : ω.Tames J)
    (hL : ω.IsIsotropic L) {x y : V} (hx : x ∈ L) (hy : y ∈ L) {c : ℝ} (hc : 0 ≤ c)
    (h : x + c • J₀ y = J (c • J₀ x - y)) : x + J₀ y = 0 := by
  have hxy : ω x y = 0 := isIsotropic_iff.1 hL x hx y hy
  have hx₀ := hJ₀.symplecticForm_apply_apply_self_nonneg x
  have hy₀ := hJ₀.symplecticForm_apply_apply_self_nonneg y
  have hq : c • J₀ x - y = 0 := by
    by_contra hq
    have hpos := hJ _ hq
    have hyx : ω y x = 0 := isIsotropic_iff.1 hL y hy x hx
    have hflip : ω (J₀ x) x = -ω x (J₀ x) := (ω.neg_eq _ _).symm
    have hinv : ω (J₀ x) (J₀ y) = 0 := by rw [hJ₀.invariant_apply, hxy]
    have : ω (c • J₀ x - y) (x + c • J₀ y) = -(c * (ω x (J₀ x) + ω y (J₀ y))) := by
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hflip, hinv, hyx]
      ring
    rw [← h, this] at hpos
    nlinarith [mul_nonneg hc (add_nonneg hx₀ hy₀)]
  have hyc : y = c • J₀ x := (sub_eq_zero.1 hq).symm
  rw [hq, J.apply_zero] at h
  have hx0 : x = 0 := by
    by_contra hx0
    have hc0 : c = 0 := by
      beta_reduce at hxy
      rw [hyc, map_smul, smul_eq_mul] at hxy
      exact (mul_eq_zero.1 hxy).resolve_right (hJ₀.tames x hx0).ne'
    simp [hc0, hx0] at h
  rw [hyc, hx0, J₀.apply_zero, smul_zero, J₀.apply_zero, add_zero]

/-- The map `P - J P J₀` is injective for `P = 1 - a (1 - π)`, where `π` is the projection onto a
Lagrangian subspace and `a ≤ 1`. -/
private theorem eq_zero_of_sub_smul_eq (hJ₀ : ω.Compatible J₀) (hJ : ω.Tames J)
    (hL : ω.IsIsotropic L) {π : V →ₗ[ℝ] V} (hπL : ∀ v, π v ∈ L) (hπ' : ∀ v, J₀ (v - π v) ∈ L)
    (hπJ : ∀ v, π (J₀ v) = J₀ (v - π v)) {a : ℝ} (ha : a ≤ 1) {v : V}
    (h : v - a • (v - π v) = J (J₀ v - a • (J₀ v - π (J₀ v)))) : v = 0 := by
  have hy : J₀ (-J₀ (v - π v)) = v - π v := by
    rw [← J₀.neg_apply, J₀.neg_apply, map_neg, J₀.apply_apply, neg_neg]
  have := add_apply_eq_zero hJ₀ hJ hL (hπL v) (L.neg_mem (hπ' v)) (sub_nonneg.2 ha) (by
    rw [hy]
    convert h using 1
    · module
    · rw [hπJ, J₀.apply_sub]
      congr 1
      module)
  rwa [hy, add_sub_cancel] at this

end Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- **Frames of tame structures adapted to two Lagrangian subspaces.** Let `J₀` be compatible with
`ω` and let `L₀`, `L₁` be Lagrangian. There is a smooth path `P` of endomorphisms of `V` such that
`P 0` is the projection onto `L₀` along `J₀ L₀`, `P 1` is the projection onto `L₁` along `J₀ L₁`,
and `P t - J (P t) J₀` is invertible for every `t` and every almost complex structure `J` tamed by
`ω`.

The map `Φ = P t - J (P t) J₀` is complex linear from `J₀` to `J`, that is `J Φ = Φ J₀`, for every
endomorphism `P t`, being twice its complex-linear part
(`TauCeti.isComplexLinear_complexLinearPart`). The conditions at `t = 0` and `t = 1` make it the
identity on `L₀` and on `L₁` respectively, also when `J` is replaced by an arbitrary linear map. -/
theorem Compatible.exists_contDiff_forall_isInvertible_sub_comp (hJ₀ : ω.Compatible J₀)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) :
    ∃ P : ℝ → V →L[ℝ] V, (∀ n : ℕ∞, ContDiff ℝ n P) ∧
      (∀ v ∈ L₀, P 0 v = v ∧ P 0 (J₀ v) = 0) ∧ (∀ v ∈ L₁, P 1 v = v ∧ P 1 (J₀ v) = 0) ∧
      ∀ (t : ℝ) (J : AlmostComplexStructure V), ω.Tames J →
        (P t - J.toLinearMap.toContinuousLinearMap ∘L P t ∘L
          J₀.toLinearMap.toContinuousLinearMap).IsInvertible := by
  obtain ⟨π₀, hπ₀, hid₀, hπ₀', hπJ₀⟩ := exists_projection hJ₀.tames hL₀
  obtain ⟨π₁, hπ₁, hid₁, hπ₁', hπJ₁⟩ := exists_projection hJ₀.tames hL₁
  let D₀ : V →L[ℝ] V := (LinearMap.id - π₀).toContinuousLinearMap
  let D₁ : V →L[ℝ] V := (LinearMap.id - π₁).toContinuousLinearMap
  let P : ℝ → V →L[ℝ] V := fun t ↦ .id ℝ V - Real.smoothTransition (1 - 2 * t) • D₀ -
    Real.smoothTransition (2 * t - 1) • D₁
  have hP (t : ℝ) (v : V) : P t v = v - Real.smoothTransition (1 - 2 * t) • (v - π₀ v) -
    Real.smoothTransition (2 * t - 1) • (v - π₁ v) := by simp [P, D₀, D₁]
  refine ⟨P, fun n ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun t J hJ ↦ ?_⟩
  · have h₀ : ContDiff ℝ n fun t : ℝ ↦ Real.smoothTransition (1 - 2 * t) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have h₁ : ContDiff ℝ n fun t : ℝ ↦ Real.smoothTransition (2 * t - 1) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (contDiff_const.sub (h₀.smul contDiff_const)).sub (h₁.smul contDiff_const)
  · have h₁ : Real.smoothTransition (2 * 0 - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h₀ : Real.smoothTransition (1 - 2 * 0) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [hP, h₀, h₁, zero_smul, sub_zero, one_smul, hπJ₀, hid₀ v hv, sub_self,
      J₀.apply_zero, and_self]
  · have h₀ : Real.smoothTransition (1 - 2 * 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h₁ : Real.smoothTransition (2 * 1 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [hP, h₀, h₁, zero_smul, sub_zero, one_smul, hπJ₁, hid₁ v hv, sub_self,
      J₀.apply_zero, and_self]
  · refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2 <|
      (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    replace hv : P t v = J (P t (J₀ v)) := by simpa [sub_eq_zero] using hv
    rcases le_total t (1 / 2) with ht | ht
    · have h₁ : Real.smoothTransition (2 * t - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [hP, h₁, zero_smul, sub_zero] at hv
      exact eq_zero_of_sub_smul_eq hJ₀ hJ hL₀.isIsotropic hπ₀ hπ₀' hπJ₀
        (Real.smoothTransition.le_one _) hv
    · have h₀ : Real.smoothTransition (1 - 2 * t) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [hP, h₀, zero_smul, sub_zero] at hv
      exact eq_zero_of_sub_smul_eq hJ₀ hJ hL₁.isIsotropic hπ₁ hπ₁' hπJ₁
        (Real.smoothTransition.le_one _) hv

end SymplecticForm

end TauCeti
