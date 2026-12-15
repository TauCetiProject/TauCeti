/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Limits of subspaces along polynomial curves

Form the space of all limits of convergent vector selections. Its
dimension cannot drop along a family given by polynomial frames.
Take a leading vector and use its nonzero coordinate to eliminate
one column. The remaining columns lie in a fixed hyperplane, so
induction supplies the other dimensions.
-/

@[expose] public section

open Filter Set Polynomial Module
open scoped Topology

namespace Polynomial

section General

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E]
  [Module ℝ E] [ContinuousConstSMul ℝ E] {V W : ℝ → Submodule ℝ E}

/-- Limits of all convergent choices of vectors in a family of subspaces. -/
noncomputable def selectionLimit (V : ℝ → Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | ∃ f : ℝ → E, (∀ᶠ t in atTop, f t ∈ V t) ∧ Tendsto f atTop (𝓝 x)}
  zero_mem' := ⟨fun _ ↦ 0, Eventually.of_forall fun t ↦ (V t).zero_mem, tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
    exact ⟨fun t ↦ f t + g t, (hf.and hg).mono fun t h ↦ (V t).add_mem h.1 h.2, hx.add hy⟩
  smul_mem' := by
    rintro r x ⟨f, hf, hx⟩
    exact ⟨fun t ↦ r • f t, hf.mono fun t h ↦ (V t).smul_mem r h, hx.const_smul r⟩

theorem selectionLimit_mono (h : ∀ᶠ t in atTop, W t ≤ V t) :
    selectionLimit W ≤ selectionLimit V := by
  rintro x ⟨f, hf, hx⟩
  exact ⟨f, (hf.and h).mono fun _ ht ↦ ht.2 ht.1, hx⟩

theorem selectionLimit_le_of_isClosed {A : Submodule ℝ E} (ha : IsClosed (A : Set E))
    (h : ∀ᶠ t in atTop, V t ≤ A) : selectionLimit V ≤ A := by
  rintro x ⟨f, hf, hx⟩
  exact ha.mem_of_tendsto hx ((hf.and h).mono fun _ ht ↦ ht.2 ht.1)

end General

variable {ι : Type*} [Finite ι] {d : ℕ}
  {V : ℝ → Submodule ℝ (Matrix ι ι ℝ)}

private theorem eliminate_linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : Fin (d + 1) → E} (hf : LinearIndependent ℝ f) (l : E →ₗ[ℝ] ℝ) (h : l (f 0) ≠ 0) :
    LinearIndependent ℝ (fun i : Fin d ↦ l (f 0) • f i.succ - l (f i.succ) • f 0) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let a : Fin (d + 1) → ℝ :=
    Fin.cons (-∑ j, c j * l (f j.succ)) fun j ↦ c j * l (f 0)
  have he : ∑ j, a j • f j = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [a, Fin.cons_zero, Fin.cons_succ, neg_smul, Finset.sum_smul]
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, sub_eq_zero] at hc
    rw [hc, neg_add_cancel]
  have hi : c i * l (f 0) = 0 := Fintype.linearIndependent_iff.mp hf a he i.succ
  exact (mul_eq_zero.mp hi).resolve_right h

private theorem exists_leading_of_nonzero {f : ℝ → Matrix ι ι ℝ}
    (hp : ∀ i j, ∃ p : ℝ[X], ∀ t, p.eval t = f t i j)
    (hn : ∀ᶠ t in atTop, f t ≠ 0) :
    ∃ (d : ℕ) (x : Matrix ι ι ℝ) (i j : ι), x i j ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ (t ^ d)⁻¹ • f t) atTop (𝓝 x) := by
  choose p he using hp
  let S := {a : ι × ι | p a.1 a.2 ≠ 0}
  have hs : S.Nonempty := by
    obtain ⟨t, ht⟩ := hn.exists
    by_contra h
    apply ht
    ext i j
    have hz : p i j = 0 := by
      by_contra hne
      exact h ⟨(i, j), hne⟩
    rw [← he, hz, eval_zero, Matrix.zero_apply]
  obtain ⟨⟨i, j⟩, hij, hm⟩ := Set.exists_max_image S
    (fun a ↦ (p a.1 a.2).natDegree) (Set.toFinite _) hs
  let d := (p i j).natDegree
  let x := Matrix.of fun a b ↦ (p a b).coeff d
  refine ⟨d, x, i, j, leadingCoeff_ne_zero.mpr hij, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro b
  have hle : (p a b).natDegree ≤ d := by
    by_cases hz : p a b = 0
    · simp [hz]
    · exact hm (a, b) hz
  have ht : Tendsto (fun t : ℝ ↦ (p a b).eval t / t ^ d) atTop (𝓝 ((p a b).coeff d)) := by
    have hdeg : (p a b).degree ≤ ((X : ℝ[X]) ^ d).degree := by
      rw [degree_X_pow]
      exact degree_le_natDegree.trans (by exact_mod_cast hle)
    rcases hdeg.eq_or_lt with heq | hlt
    · have hdn : (p a b).natDegree = d := by
        rw [degree_X_pow] at heq
        exact hle.antisymm (le_natDegree_of_coe_le_degree heq.ge)
      simpa only [eval_pow, eval_X, leadingCoeff_X_pow, div_one, ← hdn, coeff_natDegree] using
        div_tendsto_atTop_leadingCoeff_div_of_degree_eq heq
    · have hlt' := hlt
      rw [degree_X_pow] at hlt'
      rw [coeff_eq_zero_of_degree_lt hlt']
      simpa only [eval_pow, eval_X] using div_tendsto_atTop_zero_of_degree_lt hlt
  simpa only [x, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, he, div_eq_mul_inv,
    mul_comm] using ht

/-- Polynomially varying independent vectors cannot lose dimension
in the space of limits of convergent selections. -/
theorem le_finrank_selectionLimit_of_polynomial {f : ℝ → Fin d → Matrix ι ι ℝ}
    (hp : ∀ k i j, ∃ p : ℝ[X], ∀ t, p.eval t = f t k i j)
    (hi : ∀ᶠ t in atTop, LinearIndependent ℝ (f t))
    (hm : ∀ᶠ t in atTop, ∀ k, f t k ∈ V t) :
    d ≤ finrank ℝ (selectionLimit V) := by
  classical
  induction d generalizing V with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    obtain ⟨m, x, i, j, hx, ht⟩ := exists_leading_of_nonzero (f := fun t ↦ f t 0)
      (hp 0) (hi.mono fun _ h ↦ h.ne_zero 0)
    let l := Matrix.entryLinearMap ℝ ℝ i j
    have ht' := (l.continuous_of_finiteDimensional.tendsto x).comp ht
    have hne : ∀ᶠ t in atTop, l (f t 0) ≠ 0 := by
      filter_upwards [ht'.eventually_ne hx] with t h
      intro he
      exact h (by rw [Function.comp_apply, map_smul, he, smul_zero])
    let W := fun t ↦ V t ⊓ LinearMap.ker l
    have hlt : selectionLimit W < selectionLimit V := by
      refine lt_of_le_not_ge (selectionLimit_mono (.of_forall fun _ ↦ inf_le_left)) ?_
      intro hle
      have hx' : x ∈ selectionLimit V := ⟨_, hm.mono fun t h ↦ (V t).smul_mem _ (h 0), ht⟩
      have hk : selectionLimit W ≤ LinearMap.ker l :=
        selectionLimit_le_of_isClosed (LinearMap.ker l).isClosed_of_finiteDimensional
          (.of_forall fun _ ↦ inf_le_right)
      exact hx (hk (hle hx'))
    let g := fun t (k : Fin d) ↦ l (f t 0) • f t k.succ - l (f t k.succ) • f t 0
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt _ (Submodule.finrank_lt_finrank_of_lt hlt)
    apply ih (f := g)
    · intro k a b
      choose p he using hp
      refine ⟨p 0 i j * p k.succ a b - p k.succ i j * p 0 a b, fun t ↦ ?_⟩
      simp only [eval_sub, eval_mul, he, g, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    · exact (hi.and hne).mono fun _ h ↦ eliminate_linearIndependent h.1 l h.2
    · filter_upwards [hm] with t h
      intro k
      refine ⟨(V t).sub_mem ((V t).smul_mem _ (h _)) ((V t).smul_mem _ (h _)), ?_⟩
      change l (g t k) = 0
      simp [g, mul_comm]

end Polynomial
