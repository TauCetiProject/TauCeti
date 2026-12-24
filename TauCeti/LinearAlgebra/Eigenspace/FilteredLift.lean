/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Lifting eigenvectors through a finite filtration

Suppose an endomorphism acts by a scalar on each graded piece of a descending filtration.
A class at degree `s` lifts to an eigenvector modulo any deeper term if the differences
between its eigenvalue and the intervening eigenvalues are units. The lift is unique
modulo that term. No basis, field or finite generation hypothesis is needed.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {F : ℤ → Submodule R M} {T : Module.End R M} {μ : ℤ → R} {a b : ℤ}

/-- If an operator acts by units on the graded pieces from `a` through `b - 1`,
an element of `F a` whose image lies in `F b` already belongs to `F b`. -/
theorem mem_of_apply_mem_of_isUnit (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i)) {x : M}
    (hx : x ∈ F a) (hy : T x ∈ F b) : x ∈ F b := by
  suffices ∀ i, a ≤ i → i ≤ b → x ∈ F i from this b hab le_rfl
  intro i
  induction i using Int.inductionOn' (b := a) with
  | zero => exact fun _ _ ↦ hx
  | pred i hi _ => intro h; omega
  | succ i hi ih =>
    intro _ hj
    have hm : i ∈ Set.Ico a b := ⟨hi, by omega⟩
    apply ((F (i + 1)).smul_mem_iff_of_isUnit (hu i hm)).mp
    simpa only [sub_sub_cancel] using (F (i + 1)).sub_mem (hF hj hy)
      (hT i hm x (ih hi (by omega)))

/-- Correct an approximate eigenvector with error in `F a` to precision `F b`, preserving
its class modulo `F a`. Only the eigenvalue differences on this interval matter. -/
theorem exists_sub_mem_and_sub_smul_mem (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    {c : R} (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i - c))
    {x : M} (hx : T x - c • x ∈ F a) :
    ∃ y, y - x ∈ F a ∧ T y - c • y ∈ F b := by
  induction b using Int.inductionOn' (b := a) with
  | zero => exact ⟨x, by simp, hx⟩
  | pred i hi _ => omega
  | succ i hi ih =>
    have hs : Set.Ico a i ⊆ Set.Ico a (i + 1) := Set.Ico_subset_Ico_right (by omega)
    obtain ⟨y, hy, hd⟩ := ih hi (fun j hj ↦ hT j (hs hj)) (fun j hj ↦ hu j (hs hj))
    let d := T y - c • y
    have hm : i ∈ Set.Ico a (i + 1) := ⟨hi, by omega⟩
    obtain ⟨u, hunit⟩ := hu i hm
    let r : R := ↑u⁻¹
    have hr : r * (μ i - c) = 1 := by rw [← hunit]; exact u.inv_mul
    refine ⟨y - r • d, ?_, ?_⟩
    · rw [sub_right_comm]
      exact (F a).sub_mem hy (hF hi ((F i).smul_mem r hd))
    have he : T (y - r • d) - c • (y - r • d) = -(r • (T d - μ i • d)) := by
      have hh : r • (μ i • d - c • d) = d := by
        rw [← sub_smul, smul_smul, hr, one_smul]
      rw [map_sub, map_smul, smul_sub, smul_comm c r, sub_sub_sub_comm]
      change d - (r • T d - r • (c • d)) = _
      rw [smul_sub] at hh
      rw [smul_sub r (T d)]
      conv_lhs => lhs; rw [← hh]
      rw [sub_sub_sub_cancel_right, neg_sub]
    rw [he]
    exact (F (i + 1)).neg_mem ((F (i + 1)).smul_mem r (hT i hm d hd))

/-- Two lifts with the same leading class and eigenvalue agree modulo the last term. -/
theorem sub_mem_of_sub_smul_mem (hF : Antitone F) (hab : a ≤ b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    {c : R} (hu : ∀ i ∈ Set.Ico a b, IsUnit (μ i - c))
    {x y : M} (hxy : x - y ∈ F a) (hx : T x - c • x ∈ F b)
    (hy : T y - c • y ∈ F b) : x - y ∈ F b := by
  apply mem_of_apply_mem_of_isUnit (T := T - c • 1) (μ := fun i ↦ μ i - c)
    hF hab _ hu hxy
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, smul_sub,
      sub_sub_sub_comm]
    exact (F b).sub_mem hx hy
  · intro i hi z hz
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_smul,
      sub_sub_sub_cancel_right]
    exact hT i hi z hz

/-- A class in degree `a` has a unique lift to an eigenclass modulo `F b`. Only the
difference of its own eigenvalue from each later scalar must be a unit. -/
theorem existsUnique_eigenclass (hF : Antitone F) (hab : a < b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ioo a b, IsUnit (μ i - μ a)) {x : M} (hx : x ∈ F a) :
    ∃! z : M ⧸ F b, ∃ y : M, (F b).mkQ y = z ∧ y - x ∈ F (a + 1) ∧
      T y - μ a • y ∈ F b := by
  have ha : a + 1 ≤ b := by omega
  have hi : Set.Ico (a + 1) b ⊆ Set.Ico a b := Set.Ico_subset_Ico_left (by omega)
  have hv : ∀ i ∈ Set.Ico (a + 1) b, IsUnit (μ i - μ a) := by
    rintro i ⟨hl, hr⟩
    exact hu i ⟨by omega, hr⟩
  obtain ⟨y, hy, he⟩ := exists_sub_mem_and_sub_smul_mem hF ha
    (fun i h ↦ hT i (hi h)) hv (hT a ⟨le_rfl, hab⟩ x hx)
  refine ⟨_, ⟨y, rfl, hy, he⟩, ?_⟩
  rintro _ ⟨w, rfl, hw, hw'⟩
  apply (Submodule.Quotient.eq _).mpr
  apply sub_mem_of_sub_smul_mem hF ha (fun i h ↦ hT i (hi h)) hv _ hw' he
  simpa only [sub_sub_sub_cancel_right] using (F (a + 1)).sub_mem hw hy

/-- The eigenclass lift is linear. The formula determines it on every representative,
so that taking a larger upper cutoff and then reducing gives the same answer. -/
theorem exists_linearMap_eigenclass (hF : Antitone F) (hab : a < b)
    (hT : ∀ i ∈ Set.Ico a b, ∀ x ∈ F i, T x - μ i • x ∈ F (i + 1))
    (hu : ∀ i ∈ Set.Ioo a b, IsUnit (μ i - μ a)) :
    ∃! L : F a →ₗ[R] M ⧸ F b, ∀ (x : F a) (y : M), y - x.val ∈ F (a + 1) →
      T y - μ a • y ∈ F b → L x = (F b).mkQ y := by
  classical
  have H (x : F a) := existsUnique_eigenclass hF hab hT hu x.property
  choose z hz using fun x ↦ (H x).exists
  have he (x : F a) (y : M) (h : y - x.val ∈ F (a + 1)) (h' : T y - μ a • y ∈ F b) :
      z x = (F b).mkQ y := (H x).unique (hz x) ⟨y, rfl, h, h'⟩
  refine ⟨{ toFun := z, map_add' := ?_, map_smul' := ?_ }, he, ?_⟩
  · intro x x'
    obtain ⟨y, hy, hx, ht⟩ := hz x
    obtain ⟨y', hy', hx', ht'⟩ := hz x'
    rw [← hy, ← hy', ← map_add]
    apply he
    · rw [Submodule.coe_add, add_sub_add_comm]
      exact (F (a + 1)).add_mem hx hx'
    · rw [map_add, smul_add, add_sub_add_comm]
      exact (F b).add_mem ht ht'
  · intro r x
    obtain ⟨y, hy, hx, ht⟩ := hz x
    rw [RingHom.id_apply, ← hy, ← map_smul]
    apply he
    · rw [Submodule.coe_smul_of_tower, ← smul_sub]
      exact (F (a + 1)).smul_mem r hx
    · rw [map_smul, smul_comm (μ a) r, ← smul_sub]
      exact (F b).smul_mem r ht
  · intro L hL
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, hx, ht⟩ := hz x
    exact (hL x y hx ht).trans hy

end Module.End
