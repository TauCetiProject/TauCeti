/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Polynomial tests with a degree bound

Use coordinates on a set to describe polynomial functions. A linear change
of coordinates preserves the degree bound. For a finite coordinate set over a Noetherian
ring, every submodule of such tests is finitely generated.
-/

@[expose] public section

open MvPolynomial

namespace MvPolynomial

variable {G H I J 𝕜 : Type*} [CommSemiring 𝕜]

/-- Polynomial expressions in the coordinates `c`, of degree at most `d`. -/
inductive BoundedPolynomial (c : G → I → 𝕜) : ℕ → (G → 𝕜) → Prop
  | const (r : 𝕜) : BoundedPolynomial c 0 (fun _ ↦ r)
  | coord (i : I) : BoundedPolynomial c 1 (fun g ↦ c g i)
  | add {d : ℕ} {f h : G → 𝕜} : BoundedPolynomial c d f → BoundedPolynomial c d h →
      BoundedPolynomial c d (fun g ↦ f g + h g)
  | mul {d e : ℕ} {f h : G → 𝕜} : BoundedPolynomial c d f → BoundedPolynomial c e h →
      BoundedPolynomial c (d + e) (fun g ↦ f g * h g)
  | mono {d e : ℕ} {f : G → 𝕜} : BoundedPolynomial c d f → d ≤ e → BoundedPolynomial c e f

namespace BoundedPolynomial

variable {c : G → I → 𝕜} {d e : ℕ} {f : G → 𝕜}

theorem exists_polynomial (hf : BoundedPolynomial c d f) :
    ∃ p : MvPolynomial I 𝕜, p.totalDegree ≤ d ∧ ∀ g, f g = eval (c g) p := by
  cases subsingleton_or_nontrivial 𝕜
  · exact ⟨0, by simp, fun _ ↦ Subsingleton.elim _ _⟩
  induction hf with
  | const r => exact ⟨C r, (totalDegree_C _).le, fun g ↦ (eval_C _).symm⟩
  | coord i => exact ⟨X i, (totalDegree_X _).le, fun g ↦ (eval_X _).symm⟩
  | add _ _ h k =>
    obtain ⟨p, hp, hp'⟩ := h
    obtain ⟨q, hq, hq'⟩ := k
    exact ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq), fun g ↦
      by simp only [hp', hq', map_add]⟩
  | mul _ _ h k =>
    obtain ⟨p, hp, hp'⟩ := h
    obtain ⟨q, hq, hq'⟩ := k
    exact ⟨p * q, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq), fun g ↦
      by simp only [hp', hq', map_mul]⟩
  | mono _ h k =>
    obtain ⟨p, hp, hp'⟩ := k
    exact ⟨p, hp.trans h, hp'⟩

theorem exists_bound (c : G → I → 𝕜) (p : MvPolynomial I 𝕜) :
    ∃ d, BoundedPolynomial c d (fun g ↦ eval (c g) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval_C] using ⟨0, const (c := c) r⟩
  | add p q h k =>
    obtain ⟨d, hd⟩ := h
    obtain ⟨e, he⟩ := k
    exact ⟨max d e, by simpa only [map_add] using
      (hd.mono (le_max_left d e)).add (he.mono (le_max_right d e))⟩
  | mul_X p i h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d + 1, by simpa only [map_mul, eval_X] using hd.mul (coord i)⟩

theorem comp {b : H → J → 𝕜} (hf : BoundedPolynomial c d f)
    (a : H → G) (ha : ∀ i, BoundedPolynomial b 1 (fun x ↦ c (a x) i)) :
    BoundedPolynomial b d (fun x ↦ f (a x)) := by
  induction hf with
  | const r => exact const r
  | coord i => exact ha i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | mono _ h k => exact k.mono h

theorem mul_const (hf : BoundedPolynomial c d f) (r : 𝕜) :
    BoundedPolynomial c d (fun g ↦ f g * r) :=
  hf.mul (const r)

theorem const_mul (hf : BoundedPolynomial c d f) (r : 𝕜) :
    BoundedPolynomial c d (fun g ↦ r * f g) := by
  simpa only [Nat.zero_add] using (const r).mul hf

theorem sum {a : J → G → 𝕜} (s : Finset J)
    (h : ∀ i ∈ s, BoundedPolynomial c d (a i)) :
    BoundedPolynomial c d (fun g ↦ ∑ i ∈ s, a i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const 0).mono (Nat.zero_le d)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem prod {a : J → G → 𝕜} (s : Finset J)
    (h : ∀ i ∈ s, BoundedPolynomial c d (a i)) :
    BoundedPolynomial c (s.card * d) (fun g ↦ ∏ i ∈ s, a i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, zero_mul] using const (c := c) 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    rw [Nat.add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem det {K : Type*} [CommRing K] {c : G → I → K}
    [Fintype J] [DecidableEq J] {A : G → Matrix J J K}
    (h : ∀ i j, BoundedPolynomial c d (fun g ↦ A g i j)) :
    BoundedPolynomial c (Fintype.card J * d) (fun g ↦ (A g).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ _
  exact (prod Finset.univ (a := fun i g ↦ A g (σ i) i) fun _ _ ↦ h _ _).const_mul _

/-- Every submodule of tests of bounded degree in finitely many coordinates
is finitely generated over a Noetherian ring. -/
theorem finite {𝕜 : Type*} [CommRing 𝕜] [IsNoetherianRing 𝕜] [Finite I]
    {c : G → I → 𝕜} {V : Submodule 𝕜 (G → 𝕜)}
    (hv : ∀ f ∈ V, BoundedPolynomial c d f) : Module.Finite 𝕜 V := by
  let L : MvPolynomial I 𝕜 →ₗ[𝕜] (G → 𝕜) :=
    LinearMap.pi fun g ↦ (aeval (R := 𝕜) (c g)).toLinearMap
  have hle : V ≤ (restrictTotalDegree I 𝕜 d).map L := by
    intro f hf
    obtain ⟨p, hp, he⟩ := (hv f hf).exists_polynomial
    refine ⟨p, (mem_restrictTotalDegree _ _ _).mpr hp, _root_.funext fun g ↦ ?_⟩
    change aeval (c g) p = f g
    rw [he, aeval_eq_eval]
  exact Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _)

end BoundedPolynomial

end MvPolynomial
