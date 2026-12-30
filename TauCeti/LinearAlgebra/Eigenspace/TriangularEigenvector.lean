/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Eigenvectors of an endomorphism that is triangular on a basis

Let `b` be a basis of a module `M` over a commutative ring `R`, indexed by a partially ordered set
`T`, and let `f` be an endomorphism of `M` that is triangular on `b`: for every `t`,

`f (b t) = a_t • b t + ∑_{s < t} a_{st} • b s`.

An eigenvector of `f` of the form `b t + ∑_{s < t} c_s • b s` has eigenvalue `a_t`, and there is at
most one if `a_t - a_s` is regular for every `s < t`. There is exactly one if these differences are
units and `T` is well founded. If this holds for every `t`, then these eigenvectors are a basis of
`M`. The statements at a single `t` only need `f` to be triangular on the `b s` with `s ≤ t`. This
is how the Macdonald and the Jack symmetric functions arise from the basis of the monomial symmetric
functions, ordered by dominance.

For coordinate vectors over a finite index set, `TauCeti.triangularEigenvector` is the analogous
joint eigenvector of a family of commuting matrices, with the terms above the leading one.

## Main definitions

* `Module.Basis.triangularEigenvector b f t`: an eigenvector `b t + ∑_{s < t} c_s • b s` of `f` when
  one exists, and `0` when there is none.
* `Module.Basis.triangularEigenbasis`: the basis of `M` formed by these eigenvectors.

## Main results

* `Module.Basis.apply_triangularEigenvector`: for `f` triangular on `b`, `triangularEigenvector b f
  t` is an eigenvector of `f` for the diagonal coefficient `a_t`, or `0`.
* `Module.Basis.eq_triangularEigenvector`: if `a_t - a_s` is regular for every `s < t`, then every
  eigenvector of `f` of the form `b t + ∑_{s < t} c_s • b s` is `triangularEigenvector b f t`.
* `Module.Basis.repr_triangularEigenvector_self`: if these differences are units and `T` is well
  founded, then `triangularEigenvector b f t` has coordinate `1` at `b t`.
* `Module.Basis.map_triangularEigenvector`: compatibility with changes of coefficients.
-/

public section

namespace Module.Basis

variable {T R M : Type*} [PartialOrder T]

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] (b : Basis T R M) (f : Module.End R M)

open Classical in
/-- The **unitriangular eigenvector** at `t` of an endomorphism `f`, for a basis `b` indexed by a
partially ordered set `T`: an eigenvector of `f` of the form `b t + ∑_{s < t} c_s • b s`. When the
scalars are a commutative ring, `T` is well founded, `f` is triangular on `b` and its diagonal
coefficients separate `t` by units from the smaller indices, such an eigenvector exists
(`Module.Basis.repr_triangularEigenvector_self`) and is unique
(`Module.Basis.eq_triangularEigenvector`). In general this chooses one whenever one exists, and is
`0` when none exists. -/
noncomputable def triangularEigenvector (t : T) : M :=
  if h : ∃ x, b.repr x t = 1 ∧ (∀ s, b.repr x s ≠ 0 → s ≤ t) ∧ ∃ c : R, f x = c • x then h.choose
  else 0

variable {b f} {t : T}

/-- When some eigenvector of `f` has the form `b t + ∑_{s < t} c_s • b s`, so has
`b.triangularEigenvector f t`. -/
theorem triangularEigenvector_spec
    (h : ∃ x, b.repr x t = 1 ∧ (∀ s, b.repr x s ≠ 0 → s ≤ t) ∧ ∃ c : R, f x = c • x) :
    b.repr (b.triangularEigenvector f t) t = 1 ∧
      (∀ s, b.repr (b.triangularEigenvector f t) s ≠ 0 → s ≤ t) ∧
      ∃ c : R, f (b.triangularEigenvector f t) = c • b.triangularEigenvector f t := by
  rw [triangularEigenvector, dite_eq_left h]
  exact h.choose_spec

/-- When no eigenvector of `f` has the form `b t + ∑_{s < t} c_s • b s`, the vector
`b.triangularEigenvector f t` is `0`. -/
theorem triangularEigenvector_eq_zero
    (h : ¬ ∃ x, b.repr x t = 1 ∧ (∀ s, b.repr x s ≠ 0 → s ≤ t) ∧ ∃ c : R, f x = c • x) :
    b.triangularEigenvector f t = 0 := by
  rw [triangularEigenvector, dite_eq_right h]

variable (b f)

/-- The unitriangular eigenvector at `t` is `0` or has coordinate `1` at `t`, for an arbitrary
endomorphism. -/
theorem triangularEigenvector_eq_zero_or_repr_self_eq_one (t : T) :
    b.triangularEigenvector f t = 0 ∨ b.repr (b.triangularEigenvector f t) t = 1 :=
  or_iff_not_imp_left.2 fun h ↦
    (triangularEigenvector_spec (not_imp_comm.1 triangularEigenvector_eq_zero h)).1

/-- The unitriangular eigenvector at `t` is supported on the indices `s ≤ t`, for an arbitrary
endomorphism. -/
theorem repr_triangularEigenvector_of_not_le {s t : T} (hst : ¬ s ≤ t) :
    b.repr (b.triangularEigenvector f t) s = 0 := by
  by_cases h : ∃ x, b.repr x t = 1 ∧ (∀ s, b.repr x s ≠ 0 → s ≤ t) ∧ ∃ c : R, f x = c • x
  · exact not_imp_comm.1 ((triangularEigenvector_spec h).2.1 s) hst
  · rw [triangularEigenvector_eq_zero h, map_zero, zero_apply]

section Triangular

variable {t : T} (hf : ∀ r ≤ t, ∀ s, ¬ s ≤ r → b.repr (f (b r)) s = 0)
include hf

/-- If `x` is supported on the indices `s ≤ t`, then the coordinate of `f x` at `t` is that of `x`
times the diagonal coefficient. -/
private theorem repr_apply_eq_mul {x : M} (hle : ∀ s, b.repr x s ≠ 0 → s ≤ t) :
    b.repr (f x) t = b.repr x t * b.repr (f (b t)) t := by
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum, map_sum, sum_apply, Finset.sum_eq_single t]
  · rw [map_smul, map_smul, smul_apply, smul_eq_mul]
  · intro s hs hst
    have hs' := hle s (Finsupp.mem_support_iff.1 hs)
    rw [map_smul, map_smul, smul_apply, hf s hs' t fun hts ↦ hst (hs'.antisymm hts), smul_zero]
  · intro ht
    rw [Finsupp.notMem_support_iff.1 ht, zero_smul, map_zero, map_zero, zero_apply]

/-- **The eigenvalue of a unitriangular eigenvector is the diagonal coefficient**: if `f` is
triangular on the `b s` with `s ≤ t` and `x = b t + ∑_{s < t} c_s • b s` is an eigenvector of `f`,
then its eigenvalue is the coordinate of `f (b t)` at `b t`. -/
theorem eq_repr_apply_self_of_apply_eq_smul {x : M} {c : R} (hx : b.repr x t = 1)
    (hle : ∀ s, b.repr x s ≠ 0 → s ≤ t) (h : f x = c • x) : c = b.repr (f (b t)) t := by
  have h' := b.repr_apply_eq_mul f hf hle
  rwa [h, map_smul, smul_apply, hx, smul_eq_mul, mul_one, one_mul] at h'

/-- **The unitriangular eigenvector at `t` is an eigenvector** of an endomorphism `f` that is
triangular on the `b s` with `s ≤ t`, for the diagonal coefficient of `f` at `t`. No separation
hypothesis is needed; when no eigenvector of the form `b t + ∑_{s < t} c_s • b s` exists, both sides
are `0`. -/
theorem apply_triangularEigenvector :
    f (b.triangularEigenvector f t) = b.repr (f (b t)) t • b.triangularEigenvector f t := by
  by_cases h : ∃ x, b.repr x t = 1 ∧ (∀ s, b.repr x s ≠ 0 → s ≤ t) ∧ ∃ c : R, f x = c • x
  · obtain ⟨h1, h2, c, hc⟩ := triangularEigenvector_spec h
    rwa [← b.eq_repr_apply_self_of_apply_eq_smul f hf h1 h2 hc]
  · rw [triangularEigenvector_eq_zero h, map_zero, smul_zero]

/-- At a minimal index `t`, the unitriangular eigenvector of an endomorphism that maps `b t` to a
multiple of itself is the basis vector `b t`. -/
theorem triangularEigenvector_of_isMin (ht : IsMin t) :
    b.triangularEigenvector f t = b t := by
  have hne {s : T} (h : s ≠ t) : ¬ s ≤ t := fun hs ↦ h (ht.eq_of_le hs)
  have h1 := (triangularEigenvector_spec (b := b) (f := f) (t := t) ⟨b t, by simp, fun s hs ↦ ?_,
    b.repr (f (b t)) t, b.ext_elem fun s ↦ ?_⟩).1
  · refine b.ext_elem fun s ↦ ?_
    obtain rfl | hs := eq_or_ne s t
    · rw [h1, repr_self, Finsupp.single_eq_same]
    · rw [b.repr_triangularEigenvector_of_not_le f (hne hs), repr_self, Finsupp.single_eq_of_ne hs]
  · exact le_of_eq (of_not_not fun h ↦ hs (by rw [repr_self, Finsupp.single_eq_of_ne h]))
  · obtain rfl | hs := eq_or_ne s t
    · simp
    · rw [hf t le_rfl s (hne hs), map_smul, smul_apply, repr_self, Finsupp.single_eq_of_ne hs,
        smul_zero]

end Triangular

end Semiring

/-- If `f` is triangular on `b` at `s`, then so is `c - f` for a scalar `c`, with the diagonal
coefficient subtracted from `c`. -/
private theorem smul_one_sub_apply_sub_mem_span [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis T R M) (f : Module.End R M) (c : R) {s : T}
    (hf : ∀ r, ¬ r ≤ s → b.repr (f (b s)) r = 0) :
    (c • 1 - f) (b s) - (c - b.repr (f (b s)) s) • b s ∈ Submodule.span R (b '' Set.Iio s) := by
  have h : (c • 1 - f) (b s) - (c - b.repr (f (b s)) s) • b s =
      -(f (b s) - b.repr (f (b s)) s • b s) := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    module
  rw [h]
  exact neg_mem (b.sub_repr_smul_mem_span_image_Iio hf)

variable [CommRing R] [AddCommMonoid M] [Module R M] (b : Basis T R M) (f : Module.End R M)

section Fixed

variable {t : T} (hf : ∀ r ≤ t, ∀ s, ¬ s ≤ r → b.repr (f (b r)) s = 0)
include hf

/-- **Uniqueness of the unitriangular eigenvector**: when `f` is triangular on the `b s` with
`s ≤ t` and its diagonal coefficient at `t` differs from those at the smaller indices by regular
elements, every eigenvector of `f` of the form `b t + ∑_{s < t} c_s • b s` is
`b.triangularEigenvector f t`. -/
theorem eq_triangularEigenvector
    (hreg : ∀ s < t, IsLeftRegular (b.repr (f (b t)) t - b.repr (f (b s)) s)) {x : M} {c : R}
    (hx : b.repr x t = 1) (hle : ∀ s, b.repr x s ≠ 0 → s ≤ t) (h : f x = c • x) :
    x = b.triangularEigenvector f t := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  obtain ⟨hy, -⟩ := triangularEigenvector_spec ⟨x, hx, hle, c, h⟩
  have hfy := b.apply_triangularEigenvector f hf
  rw [b.eq_repr_apply_self_of_apply_eq_smul f hf hx hle h] at h
  -- The difference lies in the span of the `b s` with `s < t`, on which `a_t - f` is injective.
  have hmem := b.sub_repr_smul_mem_span_image_Iio (i := t) (x := x - b.triangularEigenvector f t)
    fun s hs ↦ by rw [map_sub, sub_apply, not_imp_comm.1 (hle s) hs,
      b.repr_triangularEigenvector_of_not_le f hs, sub_zero]
  rw [map_sub b.repr, sub_apply, hx, hy, sub_self, zero_smul, sub_zero] at hmem
  refine sub_eq_zero.1 (LinearMap.disjoint_ker.1
    (b.disjoint_span_image_ker_of_sub_smul_mem_span_image_apply_lt id (g := id)
      (A := b.repr (f (b t)) t • 1 - f) (Set.injOn_id _)
      (fun s hs ↦ (Commute.isRightRegular_iff (Commute.all _)).2 (hreg s hs))
      fun s (hs : s < t) ↦ b.smul_one_sub_apply_sub_mem_span f _ (hf s hs.le)) _ hmem ?_)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub f, h, hfy, ← smul_sub,
    sub_self]

/-- The unitriangular eigenvector at `t` has coordinate `1` at `t`, when `T` is well founded, `f` is
triangular on the `b s` with `s ≤ t` and its diagonal coefficients separate `t` by units from the
smaller indices. -/
theorem repr_triangularEigenvector_self [WellFoundedLT T]
    (hsep : ∀ s < t, IsUnit (b.repr (f (b t)) t - b.repr (f (b s)) s)) :
    b.repr (b.triangularEigenvector f t) t = 1 := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  set A : Module.End R M := b.repr (f (b t)) t • 1 - f with hA
  have hAb {s : T} (hs : s ≤ t) :=
    b.smul_one_sub_apply_sub_mem_span f (b.repr (f (b t)) t) (hf s hs)
  -- Up to units, `A` maps the `b s` with `s < t` to a unitriangular family, so it maps their span
  -- onto itself.
  have hspan : Submodule.span R (b '' Set.Iio t) ≤ (Submodule.span R (b '' Set.Iio t)).map A := by
    refine (Submodule.span_image_Iio_eq_span_image_Iio (z := fun s ↦
      Ring.inverse (b.repr (f (b t)) t - b.repr (f (b s)) s) • A (b s)) t fun s hs ↦ ?_).ge.trans ?_
    · have h := Submodule.smul_mem _
        (Ring.inverse (b.repr (f (b t)) t - b.repr (f (b s)) s)) (hAb hs.le)
      rwa [smul_sub, smul_smul, Ring.inverse_mul_cancel _ (hsep s hs), one_smul] at h
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem
        (Submodule.subset_span (Set.mem_image_of_mem b hs)))
  have hAt := hAb le_rfl
  rw [sub_self, zero_smul, sub_zero] at hAt
  obtain ⟨w, hw, hAw⟩ := hspan hAt
  have hwt := b.mem_span_image_iff_repr_eq_zero.1 hw
  -- The eigenvector is `b t - w`.
  refine (triangularEigenvector_spec ⟨b t - w, ?_, fun s hs ↦ ?_, b.repr (f (b t)) t, ?_⟩).1
  · rw [map_sub, sub_apply, repr_self, Finsupp.single_eq_same,
      hwt t (lt_irrefl t), sub_zero]
  · refine by_contra fun h ↦ hs ?_
    rw [map_sub, sub_apply, repr_self, Finsupp.single_eq_of_ne fun h' ↦ h h'.le,
      hwt s fun h' ↦ h h'.le, sub_zero]
  · have h : A (b t - w) = 0 := by rw [map_sub, hAw, sub_self]
    rw [hA, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at h
    exact h.symm

/-- **Changing the coefficients maps unitriangular eigenvectors to unitriangular eigenvectors**: let
a semilinear map `Φ` send the basis `b` to the basis `c` and intertwine `f` with `g`. If `T` is well
founded, `f` is triangular on the `b s` with `s ≤ t` and its diagonal coefficients separate `t` by
units from the smaller indices, then `Φ` sends the unitriangular eigenvector of `f` at `t` to that
of `g`. -/
theorem map_triangularEigenvector [WellFoundedLT T] {S N : Type*} [CommRing S] [AddCommMonoid N]
    [Module S N] {σ : R →+* S} (c : Basis T S N) (g : Module.End S N) {Φ : M →ₛₗ[σ] N}
    (hΦ : ∀ s, Φ (b s) = c s) (hfg : ∀ x, Φ (f x) = g (Φ x))
    (hsep : ∀ s < t, IsUnit (b.repr (f (b t)) t - b.repr (f (b s)) s)) :
    Φ (b.triangularEigenvector f t) = c.triangularEigenvector g t := by
  have hr (x : M) (s : T) : c.repr (Φ x) s = σ (b.repr x s) := by
    simpa using LinearMap.repr_apply_of_forall_apply_eq_smul (a := 1) (b := b) (b' := c)
      (fun i ↦ by simp [hΦ]) x s
  have hg (r s : T) : c.repr (g (c r)) s = σ (b.repr (f (b r)) s) := by rw [← hΦ, ← hfg, hr]
  refine c.eq_triangularEigenvector g (c := σ (b.repr (f (b t)) t))
    (fun r hrt s hs ↦ by rw [hg, hf r hrt s hs, map_zero]) (fun s hs ↦ ?_)
    (by rw [hr, b.repr_triangularEigenvector_self f hf hsep, map_one])
    (fun s hs ↦ by_contra fun h ↦ hs ?_)
    (by rw [← hfg, b.apply_triangularEigenvector f hf, map_smulₛₗ])
  · rw [hg, hg, ← map_sub]
    exact ((hsep s hs).map σ).isRegular.left
  · rw [hr, b.repr_triangularEigenvector_of_not_le f h, map_zero]

end Fixed

variable [WellFoundedLT T] (hf : ∀ t s, ¬ s ≤ t → b.repr (f (b t)) s = 0)
  (hsep : ∀ s t, s < t → IsUnit (b.repr (f (b t)) t - b.repr (f (b s)) s))
include hf hsep

/-- The **unitriangular eigenbasis** of an endomorphism `f` that is triangular on a basis `b` with
well-founded index set and whose diagonal coefficients separate comparable indices by units: its
vector at `t` is `b.triangularEigenvector f t` (`Module.Basis.triangularEigenbasis_apply`). -/
noncomputable def triangularEigenbasis : Basis T R M :=
  let _ := Module.addCommMonoidToAddCommGroup R (M := M)
  b.ofTriangular id (v := b.triangularEigenvector f) (u := 1) (fun _ ↦ isUnit_one) fun t ↦ by
    have h := b.sub_repr_smul_mem_span_image_Iio fun s ↦
      b.repr_triangularEigenvector_of_not_le f (s := s) (t := t)
    rwa [b.repr_triangularEigenvector_self f (fun r _ ↦ hf r) fun s ↦ hsep s t] at h

/-- The vector at `t` of the unitriangular eigenbasis is `b.triangularEigenvector f t`. -/
@[simp]
theorem triangularEigenbasis_apply (t : T) :
    b.triangularEigenbasis f hf hsep t = b.triangularEigenvector f t :=
  let _ := Module.addCommMonoidToAddCommGroup R (M := M)
  b.ofTriangular_apply ..

end Module.Basis
