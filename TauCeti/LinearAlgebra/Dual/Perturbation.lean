/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Perturbing covectors in dual chambers

Over an infinite field, a covector can be chosen to vanish on a given subspace and at no member of a
finite family of vectors outside it (`Submodule.exists_dual_le_ker_forall_mem_of_apply_eq_zero`).
Over a linearly ordered field, a covector can be moved off the hyperplanes orthogonal to finitely
many nonzero vectors without changing its sign at the vectors where it does not vanish
(`TauCeti.exists_dual_forall_ne_zero_and_forall_pos`).

Fix a chamber in a finite family of finite bases over a linearly ordered field.
Using `TauCeti.exists_forall_pos_and_forall_notMem`, we can start a line in the
chamber in a prescribed direction so that it crosses at most one wall of each
basis at a time. Given a set in the closed chamber, we can also choose a direction
inside the chamber so that every wall crossed on leaving a chamber containing the
set passes through the whole set. This allows galleries to preserve a common face.
-/

public section

open Finset Module Module.Basis

/-- Over an infinite field, some covector vanishes on a given subspace `S` and at no member of a
finite family of vectors which lies outside `S`. For `S = ⊥` this is Mathlib's
`Module.exists_dual_forall_apply_ne_zero`. -/
theorem Submodule.exists_dual_le_ker_forall_mem_of_apply_eq_zero {ι K M : Type*} [Finite ι]
    [Field K] [Infinite K] [AddCommGroup M] [Module K M] (S : Submodule K M) (v : ι → M) :
    ∃ f : Dual K M, S ≤ LinearMap.ker f ∧ ∀ i, f (v i) = 0 → v i ∈ S := by
  obtain ⟨g, hg⟩ := exists_dual_forall_apply_ne_zero (K := K)
    (fun i : {i // v i ∉ S} ↦ S.mkQ (v i)) fun i ↦ by simpa using i.property
  refine ⟨g ∘ₗ S.mkQ, ?_, fun i hi ↦ by_contra fun h ↦ hg ⟨i, h⟩ hi⟩
  exact S.ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp S.mkQ g)

namespace TauCeti

/-- A covector `f` can be changed to one which vanishes at no member of a finite family of nonzero
vectors, without changing its sign at the members where it does not vanish. -/
theorem exists_dual_forall_ne_zero_and_forall_pos {ι K M : Type*} [Finite ι] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M] [Module K M] (f : Dual K M) {v : ι → M}
    (hv : ∀ i, v i ≠ 0) :
    ∃ g : Dual K M, (∀ i, g (v i) ≠ 0) ∧ (∀ i, 0 < f (v i) → 0 < g (v i)) ∧
      ∀ i, f (v i) < 0 → g (v i) < 0 := by
  obtain ⟨h, hh⟩ := exists_dual_forall_apply_ne_zero (K := K) v hv
  obtain ⟨t, -, ht⟩ := exists_pos_forall_pos_add_mul
    (Sum.elim (fun i ↦ f (v i)) fun i ↦ -f (v i)) (Sum.elim (fun i ↦ h (v i)) fun i ↦ -h (v i))
  have hpos (i : ι) (hi : 0 < f (v i) ∨ f (v i) = 0 ∧ 0 < h (v i)) : 0 < (f + t • h) (v i) := by
    simpa using ht (.inl i) hi
  have hneg (i : ι) (hi : f (v i) < 0 ∨ f (v i) = 0 ∧ h (v i) < 0) : (f + t • h) (v i) < 0 := by
    have := ht (.inr i) (by simpa using hi)
    simp only [Sum.elim_inr] at this
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  refine ⟨f + t • h, fun i ↦ ?_, fun i hi ↦ hpos i (.inl hi), fun i hi ↦ hneg i (.inl hi)⟩
  rcases lt_trichotomy (f (v i)) 0 with hi | hi | hi
  · exact (hneg i (.inl hi)).ne
  · rcases (hh i).lt_or_gt with hi' | hi'
    · exact (hneg i (.inr ⟨hi, hi'⟩)).ne
    · exact (hpos i (.inr ⟨hi, hi'⟩)).ne'
  · exact (hpos i (.inl hi)).ne'

variable {P K M : Type*} {ι : P → Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] (b : ∀ p, Basis (ι p) K M) [Finite P] [∀ p, Finite (ι p)]

/-- Choose a covector strictly positive on the basis at `p` so that, along the line
in direction `z` through it, a nonconstant coordinate can vanish only when every
other coordinate of the same basis is nonzero. -/
theorem exists_dual_pos_and_eq_of_add_smul_eq_zero (p : P) (z : Dual K M) :
    ∃ y : Dual K M, (∀ i, 0 < y (b p i)) ∧
      ∀ r (i j : ι r) (t : K), z (b r i) ≠ 0 →
        (y + t • z) (b r i) = 0 → (y + t • z) (b r j) = 0 → i = j := by
  classical
  -- Avoid the linear equations for simultaneous zeros, ignoring constant coordinates.
  let J := {u : Σ r, ι r × ι r // u.2.1 ≠ u.2.2 ∧ z (b u.1 u.2.1) ≠ 0}
  let v : J → M := fun ⟨⟨r, i, j⟩, _⟩ ↦ z (b r i) • b r j - z (b r j) • b r i
  let H := fun u ↦ LinearMap.ker (Dual.eval K M (v u))
  let L := fun i ↦ Dual.eval K M (b p i)
  let := Fintype.ofFinite J
  let := Fintype.ofFinite (ι p)
  have hH : ∀ S ∈ univ.image H, S ≠ ⊤ := by
    intro S hS htop
    obtain ⟨⟨⟨r, i, j⟩, hij, hi⟩, _, rfl⟩ := mem_image.mp hS
    have he := LinearMap.congr_fun (LinearMap.ker_eq_top.mp htop) ((b r).coord j)
    exact hi (by simpa [v, coord_apply, hij] using he)
  obtain ⟨y, hy, hgen⟩ := TauCeti.exists_forall_pos_and_forall_notMem
    ((b p).constr K (fun _ ↦ (1 : K))) (univ.image L)
    (by simp [L]) (univ.image H) hH
  refine ⟨y, fun i ↦ hy _ (mem_image_of_mem L (mem_univ i)), ?_⟩
  intro r i j t hzi hi hj
  by_contra hij
  let u : J := ⟨⟨r, i, j⟩, hij, hzi⟩
  apply hgen _ (mem_image_of_mem H (mem_univ u))
  rw [LinearMap.mem_ker, Dual.eval_apply]
  simp only [u, v, map_sub, map_smul, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply] at hi hj ⊢
  linear_combination z (b r i) * hj - z (b r j) * hi

/-- If `D` lies in the closed chamber of `q`, there is a covector strictly positive
on the basis at `q` which can be negative on a basis vector nonnegative throughout
`D` only if every member of `D` vanishes on that vector. -/
theorem exists_dual_pos_and_forall_eq_zero_of_neg (D : Set (Dual K M)) (q : P)
    (hq : ∀ φ ∈ D, ∀ i, 0 ≤ φ (b q i)) :
    ∃ z : Dual K M, (∀ i, 0 < z (b q i)) ∧
      ∀ r i, (∀ φ ∈ D, 0 ≤ φ (b r i)) → z (b r i) < 0 → ∀ φ ∈ D, φ (b r i) = 0 := by
  classical
  -- A finite sum of witnesses detects all the required strict inequalities.
  let J := {u : Σ r, ι r // ∃ φ ∈ D, 0 < φ (b u.1 u.2)}
  let := Fintype.ofFinite J
  choose φ hφ hpos using fun u : J ↦ u.property
  let η := ∑ u, φ u
  let y := (b q).constr K (fun _ ↦ (1 : K))
  let v := fun u : Σ r, ι r ↦ b u.1 u.2
  obtain ⟨c, hc, hc'⟩ := exists_pos_forall_pos_add_mul (η ∘ v) (y ∘ v)
  refine ⟨η + c • y, fun i ↦ ?_, fun r i hi hz ψ hψ ↦ ?_⟩
  · refine add_pos_of_nonneg_of_pos ?_ (mul_pos hc (by simp [y]))
    simp only [η, LinearMap.sum_apply]
    exact sum_nonneg fun u _ ↦ hq _ (hφ u) i
  · refine ((hi ψ hψ).eq_or_lt.resolve_right fun hp ↦ ?_).symm
    apply hz.not_gt
    apply hc' ⟨r, i⟩
    left
    simp only [Function.comp_apply, v, η, LinearMap.sum_apply]
    let u : J := ⟨⟨r, i⟩, ψ, hψ, hp⟩
    exact sum_pos' (fun w _ ↦ hi _ (hφ w)) ⟨u, mem_univ _, hpos u⟩

end TauCeti
