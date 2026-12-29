/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.LinearMap
import TauCeti.LinearAlgebra.LinearMap.Semiconj

/-!
# Independent initial segments of an orbit

A linearly dependent orbit of a nonzero vector under a map `F : V → V` has a longest
independent initial segment. This segment spans the next iterate. Finite dimensionality
of `V` guarantees the required dependence. For these results no linearity of `F` is assumed.

For a linear endomorphism `f` with `f ^ m v = 0` and `f ^ (m - 1) v ≠ 0`, the segment
`v, …, f ^ (m - 1) v` is linearly independent.

If `F` is semilinear and some positive iterate multiplies the vector by a nonzero scalar, then every
shift of this segment along the orbit is independent as well, and its span is stable under `F`.

## Main results

* `Function.exists_linearIndependent_iterate_mem_span_of_not_linearIndependent`: extract
  the independent initial segment from a dependent orbit.
* `Function.exists_linearIndependent_iterate_mem_span`: some initial segment `v, …, Fⁿ v` of the
  orbit is linearly independent and spans `Fⁿ⁺¹ v`.
* `Module.End.linearIndependent_dual_pow_apply`: if `f ^ m v = 0` and the linear form `φ` does not
  vanish at `f ^ (m - 1) v`, then the vectors `j ↦ φ (f ^ (j + i) v)` are linearly independent.
* `Module.End.linearIndependent_pow_apply_of_pow_apply_eq_zero`: if `f ^ m v = 0` and
  `f ^ (m - 1) v ≠ 0`, then `v, …, f ^ (m - 1) v` are linearly independent.
* `LinearMap.map_mem_span_range_iterate`: for a semilinear `φ`, the span of `x, …, φⁿ⁻¹ x` is
  `φ`-stable if it contains `φⁿ x`.
* `LinearMap.exists_linearIndependent_iterate_add`: for a semilinear `φ` and a nonzero vector `x`
  with `φˢ x = c • x`, where `s > 0` and `c ≠ 0`, all shifts `φʲ x, …, φʲ⁺ⁿ x` of an initial segment
  are linearly independent with `φ`-stable span.
-/

public section

open Function Submodule Module

namespace Function

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A dependent orbit starting at a nonzero vector has a longest independent initial
segment, which spans the next iterate. -/
theorem exists_linearIndependent_iterate_mem_span_of_not_linearIndependent (F : V → V) {v : V}
    (hv : v ≠ 0) (hdep : ¬ LinearIndependent K (fun i : ℕ ↦ F^[i] v)) :
    ∃ n, LinearIndependent K (fun i : Fin (n + 1) ↦ F^[i] v) ∧
      F^[n + 1] v ∈ span K (Set.range fun i : Fin (n + 1) ↦ F^[i] v) := by
  classical
  have key (m : ℕ) (h : ∀ j < m, F^[j] v ∉ span K (Set.range fun i : Fin j ↦ F^[i] v)) :
      LinearIndependent K (fun i : Fin m ↦ F^[i] v) := by
    induction m with
    | zero => exact linearIndependent_empty_type
    | succ m ih =>
      have hsnoc : (fun i : Fin (m + 1) ↦ F^[i] v) =
          Fin.snoc (fun i : Fin m ↦ F^[i] v) (F^[m] v) := by
        funext i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
      rw [hsnoc, linearIndependent_finSnoc]
      exact ⟨ih fun j hj ↦ h j (by omega), h m (by omega)⟩
  have hex : ∃ m, F^[m] v ∈ span K (Set.range fun i : Fin m ↦ F^[i] v) := by
    by_contra! h
    apply hdep
    refine linearIndependent_iff_linearIndepOn_finset.mpr fun s ↦ ?_
    let e : s → Fin (s.sup id + 1) :=
      fun i ↦ ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
    exact (key _ fun j _ ↦ h j).comp e fun _ _ he ↦ Subtype.ext (congrArg Fin.val he)
  obtain ⟨m, hm, hmin⟩ : ∃ m, F^[m] v ∈ span K (Set.range fun i : Fin m ↦ F^[i] v) ∧
      ∀ j < m, F^[j] v ∉ span K (Set.range fun i : Fin j ↦ F^[i] v) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
  obtain _ | n := m
  · simp [hv] at hm
  · exact ⟨n, key _ hmin, hm⟩

/-- For a map `F` and a nonzero vector `v` of a finite-dimensional space, some initial segment
`v, F v, …, Fⁿ v` of the orbit is linearly independent and spans `Fⁿ⁺¹ v`. -/
theorem exists_linearIndependent_iterate_mem_span [FiniteDimensional K V] (F : V → V) {v : V}
    (hv : v ≠ 0) :
    ∃ n, LinearIndependent K (fun i : Fin (n + 1) ↦ F^[i] v) ∧
      F^[n + 1] v ∈ span K (Set.range fun i : Fin (n + 1) ↦ F^[i] v) := by
  exact exists_linearIndependent_iterate_mem_span_of_not_linearIndependent F hv
    (Module.Finite.not_linearIndependent_of_infinite _)

end Function

namespace Module.End

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {f : Module.End K V}

/-- If `f ^ m` kills `v` and the linear form `φ` does not vanish at `f ^ (m - 1) v`, then the
vectors `j ↦ φ (f ^ j (f ^ i v))` of `Fin m → K`, for `i < m`, are linearly independent: they form
an anti-triangular system with nonzero antidiagonal. -/
theorem linearIndependent_dual_pow_apply {m : ℕ} {v : V} (φ : Module.Dual K V)
    (hv : (f ^ m) v = 0) (hφ : φ ((f ^ (m - 1)) v) ≠ 0) :
    LinearIndependent K fun i : Fin m => fun j : Fin m => φ ((f ^ (j : ℕ)) ((f ^ (i : ℕ)) v)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  suffices ∀ n, ∀ i : Fin m, (i : ℕ) = n → a i = 0 from fun i => this i i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro i rfl
    have hsum := congrFun ha ⟨m - 1 - i, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    rw [Finset.sum_eq_single i] at hsum
    · rw [← _root_.mul_apply_eq_comp, ← pow_add, show m - 1 - i + i = m - 1 by omega] at hsum
      exact (mul_eq_zero.1 hsum).resolve_right hφ
    · intro i' _ hi'
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hi') with h | h
      · rw [ih i' h i' rfl, zero_mul]
      · rw [← _root_.mul_apply_eq_comp, ← pow_add, pow_map_zero_of_le (by omega) hv, map_zero,
        mul_zero]
    · simp

/-- **Iterates of a nilpotent vector.** If `f ^ m` kills `v` but `f ^ (m - 1)` does not, then
`v, f v, …, f ^ (m - 1) v` are linearly independent. -/
theorem linearIndependent_pow_apply_of_pow_apply_eq_zero {v : V} {m : ℕ}
    (hm : (f ^ m) v = 0) (hne : (f ^ (m - 1)) v ≠ 0) :
    LinearIndependent K fun i : Fin m ↦ (f ^ (i : ℕ)) v := by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K _).1 hne)
  exact (linearIndependent_dual_pow_apply φ hm hφ).of_comp
    (LinearMap.pi fun j : Fin m ↦ φ ∘ₗ f ^ (j : ℕ))

end Module.End

/-- Let `φ` be a semilinear endomorphism. If the span of the first `n` iterates `x, φ x, …, φⁿ⁻¹ x`
contains the next iterate `φⁿ x`, then this span is stable under `φ`. -/
theorem LinearMap.map_mem_span_range_iterate {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {σ : R →+* R} (φ : M →ₛₗ[σ] M) {n : ℕ} {x : M}
    (h : φ^[n] x ∈ span R (Set.range fun i : Fin n ↦ φ^[i] x)) {y : M}
    (hy : y ∈ span R (Set.range fun i : Fin n ↦ φ^[i] x)) :
    φ y ∈ span R (Set.range fun i : Fin n ↦ φ^[i] x) := by
  refine span_le (p := (span R (Set.range fun i : Fin n ↦ φ^[i] x)).comap φ).2 ?_ hy
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_comap, ← iterate_succ_apply' φ]
  obtain hi | hi := (Nat.succ_le_of_lt i.isLt).lt_or_eq
  · exact subset_span ⟨⟨i + 1, hi⟩, rfl⟩
  · rwa [hi]

/-- **Shifts of a cyclic basis.** Let `φ` be a semilinear endomorphism with `φ ^ s x = c • x` for a
nonzero vector `x`, a nonzero scalar `c` and `s > 0`. Then for some `n` all the families
`φʲ x, …, φʲ⁺ⁿ x` are linearly independent and have `φ`-stable span. The ambient space may be
infinite-dimensional. -/
theorem LinearMap.exists_linearIndependent_iterate_add {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {σ : K →+* K} (φ : V →ₛₗ[σ] V) {s : ℕ} (hs : 0 < s) {c : K}
    (hc : c ≠ 0) {x : V} (hx : x ≠ 0) (hφ : φ^[s] x = c • x) :
    ∃ n : ℕ, ∀ j : ℕ, LinearIndependent K (fun t : Fin (n + 1) ↦ φ^[t + j] x) ∧
      ∀ y ∈ span K (Set.range fun t : Fin (n + 1) ↦ φ^[t + j] x),
        φ y ∈ span K (Set.range fun t : Fin (n + 1) ↦ φ^[t + j] x) := by
  obtain ⟨n, hli, hmem⟩ :=
    exists_linearIndependent_iterate_mem_span_of_not_linearIndependent (K := K) φ hx fun h ↦
      h.notMem_span_image (s := {0}) (x := s) (by simpa using hs.ne') <| by
        simpa [hφ] using smul_mem _ c (mem_span_singleton_self x)
  refine ⟨n, fun j ↦ ?_⟩
  let W := span K (Set.range fun t : Fin (n + 1) ↦ φ^[t] x)
  have hW : ∀ y ∈ W, φ y ∈ W := fun _ ↦ φ.map_mem_span_range_iterate hmem
  let b : Basis (Fin (n + 1)) K W := Basis.span hli
  have hb (t) : (b t : V) = φ^[t] x := Basis.coe_span_apply hli t
  have hiter (m : ℕ) (y : W) : ((φ.restrict hW)^[m] y : V) = φ^[m] y :=
    (semiconj_subtype_restrict hW).iterate_right m y
  -- `φ ^ s` acts on the basis `x, …, φⁿ x` of `W` by nonzero scalars, so `φ ^ j` carries this basis
  -- to a basis.
  obtain ⟨b', hb'⟩ := exists_basis_iterate_apply_eq_of_iterate_eq_smul (Φ := φ.restrict hW) b
    hs.ne' (c := fun t ↦ σ^[t] c)
    (fun t ↦ by rw [← RingHom.coe_pow]; exact (map_ne_zero _).2 hc)
    (fun t ↦ Subtype.ext <| by
      rw [hiter, Submodule.coe_smul, hb, ← iterate_add_apply, add_comm, iterate_add_apply, hφ,
        TauCeti.iterate_map_smulₛₗ]) j
  have hcoe : (fun t : Fin (n + 1) ↦ φ^[t + j] x) = fun t ↦ (b' t : V) := by
    funext t
    rw [hb', hiter, hb, ← iterate_add_apply, add_comm]
  rw [hcoe, b'.span_range_coe]
  exact ⟨b'.linearIndependent_coe_basis, hW⟩
