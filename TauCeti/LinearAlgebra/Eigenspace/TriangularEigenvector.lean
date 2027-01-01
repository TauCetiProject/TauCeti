/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.MaxSupport
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Eigenvectors of an endomorphism that is triangular on a basis

Let `b` be a basis of a module `M` over a commutative ring `R`, indexed by a partially ordered set
`T`, and let `f` be an endomorphism of `M` that is triangular on `b`: for every `t`,

`f (b t) = a_t • b t + ∑_{s < t} a_{st} • b s`.

An eigenvector of `f` of the form `b t + ∑_{s < t} c_s • b s` has eigenvalue `a_t`, and there is at
most one if `a_t - a_s` is regular for every `s < t`. Both hold for any given regular leading
coefficient in place of `1`, and then the eigenvector is also one of every triangular endomorphism
that commutes with `f`. There is exactly one if these differences are
units and `T` is well founded. If this holds for every `t`, then these eigenvectors are a basis of
`M`. The statements at a single `t` only need `f` to be triangular on the `b s` with `s ≤ t`, and
some of them less. This is how the Macdonald and the Jack symmetric functions arise from the basis
of the monomial symmetric functions, ordered by dominance.

For coordinate vectors over a finite index set, `TauCeti.triangularEigenvector` is the analogous
joint eigenvector of a family of commuting matrices, with the terms above the leading one.

## Main definitions

* `Module.Basis.triangularEigenvector b f t`: an eigenvector `b t + ∑_{s < t} c_s • b s` of `f` when
  one exists, and `0` when there is none.
* `Module.Basis.triangularEigenbasis`: the basis of `M` formed by these eigenvectors.

## Main results

* `Module.Basis.eq_repr_apply_self_of_apply_eq_smul`: for `f` triangular on `b`, an eigenvector
  `c_t • b t + ∑_{s < t} c_s • b s` of `f` with `c_t` regular has eigenvalue `a_t`.
* `Module.Basis.eq_of_apply_eq_smul`: it is determined by `c_t` if `a_t - a_s` is regular for every
  `s < t`.
* `Module.Basis.apply_eq_repr_smul_of_comm`: under the same condition, it is an eigenvector of every
  triangular endomorphism that commutes with `f` at it.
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

variable {t : T}

section Leading

variable (hf : ∀ r < t, b.repr (f (b r)) t = 0)
include hf

/-- **The eigenvalue of a triangular eigenvector is the diagonal coefficient**: let `f` map each
`b r` with `r < t` to a vector without a term at `b t`, as it does when `f` is triangular on `b`. If
`x = c_t • b t + ∑_{s < t} c_s • b s`, with `c_t` regular, is an eigenvector of `f` for an
eigenvalue that commutes with `c_t`, then this eigenvalue is the coordinate of `f (b t)` at
`b t`. -/
theorem eq_repr_apply_self_of_apply_eq_smul {x : M} {c : R} (hx : IsLeftRegular (b.repr x t))
    (hcx : Commute c (b.repr x t)) (hle : ∀ s, b.repr x s ≠ 0 → s ≤ t) (h : f x = c • x) :
    c = b.repr (f (b t)) t := by
  have h' := b.apply_eq_repr_smul_of_forall_lt (b.coord t ∘ₗ f) (by simpa using hf) hle
  exact hx (by simpa [h, hcx.eq] using h')

/-- **The unitriangular eigenvector at `t` is an eigenvector** of an endomorphism `f` that maps each
`b r` with `r < t` to a vector without a term at `b t`, for the diagonal coefficient of `f` at `t`.
No separation hypothesis is needed; when no eigenvector of the form `b t + ∑_{s < t} c_s • b s`
exists, both sides are `0`. -/
theorem apply_triangularEigenvector :
    f (b.triangularEigenvector f t) = b.repr (f (b t)) t • b.triangularEigenvector f t := by
  by_cases h : ∃ x, b.repr x t = 1 ∧ (∀ s, b.repr x s ≠ 0 → s ≤ t) ∧ ∃ c : R, f x = c • x
  · obtain ⟨h1, h2, c, hc⟩ := triangularEigenvector_spec h
    rwa [← b.eq_repr_apply_self_of_apply_eq_smul f hf (h1 ▸ isRegular_one.left)
      (h1 ▸ Commute.one_right c) h2 hc]
  · rw [triangularEigenvector_eq_zero h, map_zero, smul_zero]

end Leading

/-- At a minimal index `t`, the unitriangular eigenvector of an endomorphism that maps `b t` to a
multiple of itself is the basis vector `b t`. -/
theorem triangularEigenvector_of_isMin (hf : ∀ s, ¬ s ≤ t → b.repr (f (b t)) s = 0)
    (ht : IsMin t) : b.triangularEigenvector f t = b t := by
  -- A vector supported on the indices `s ≤ t` is a multiple of `b t`.
  have key {x : M} (hx : ∀ s, ¬ s ≤ t → b.repr x s = 0) : x = b.repr x t • b t :=
    b.eq_smul_of_repr_support_subset_singleton fun s hs ↦ Finset.mem_singleton.2 <|
      ht.eq_of_le (not_imp_comm.1 (hx s) (Finsupp.mem_support_iff.1 hs))
  have h1 := (triangularEigenvector_spec (b := b) (f := f) (t := t) ⟨b t, by simp, fun s hs ↦
    le_of_eq (of_not_not fun h ↦ hs (by rw [repr_self, Finsupp.single_eq_of_ne h])), _, key hf⟩).1
  rw [key fun s ↦ b.repr_triangularEigenvector_of_not_le f, h1, one_smul]

end Semiring

variable [CommRing R] [AddCommMonoid M] [Module R M] (b : Basis T R M) (f : Module.End R M)

section Fixed

variable {t : T}

section Uniqueness

variable (hf : ∀ r < t, ∀ s, ¬ s ≤ r → b.repr (f (b r)) s = 0)
include hf

/-- An eigenvector of `f` supported on the indices `s < t` vanishes, when `f` is triangular on the
`b s` with `s < t` and its eigenvalue differs by regular elements from the diagonal coefficients of
`f` at these indices. -/
theorem eq_zero_of_apply_eq_smul {c : R}
    (hreg : ∀ s < t, IsLeftRegular (c - b.repr (f (b s)) s)) {x : M}
    (hlt : ∀ s, b.repr x s ≠ 0 → s < t) (h : f x = c • x) : x = 0 := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  -- `c - f` is injective on the span of the `b s` with `s < t`.
  refine LinearMap.disjoint_ker.1
    (b.disjoint_span_image_ker_of_sub_smul_mem_span_image_apply_lt id (g := id)
      (A := c • 1 - f) (Set.injOn_id _)
      (fun s hs ↦ (Commute.isRightRegular_iff (Commute.all _)).2 (hreg s hs))
      fun s hs ↦ b.smul_one_sub_apply_sub_smul_mem_span_image_Iio f c (hf s hs)) x
    ((b.mem_span_image_iff_repr_eq_zero (s := Set.Iio t)).2 fun s ↦ not_imp_comm.1 (hlt s)) ?_
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, h, sub_self]

/-- **Uniqueness of triangular eigenvectors with a given leading coefficient**: let `f` be
triangular on the `b s` with `s < t`, and let `c` differ by regular elements from its diagonal
coefficients at these indices. Then two eigenvectors of `f` for `c` that are supported on the
indices `s ≤ t` and have the same coordinate at `t` agree. -/
theorem eq_of_apply_eq_smul {c : R} (hreg : ∀ s < t, IsLeftRegular (c - b.repr (f (b s)) s))
    {x y : M} (hxy : b.repr x t = b.repr y t) (hx : ∀ s, b.repr x s ≠ 0 → s ≤ t)
    (hy : ∀ s, b.repr y s ≠ 0 → s ≤ t) (hfx : f x = c • x) (hfy : f y = c • y) : x = y := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  refine sub_eq_zero.1 (b.eq_zero_of_apply_eq_smul f hf hreg (fun s hs ↦ ?_)
    (by rw [map_sub, hfx, hfy, smul_sub]))
  rw [map_sub, sub_apply] at hs
  refine lt_of_le_of_ne (by_contra fun h ↦ hs ?_) fun h ↦ hs (by rw [h, hxy, sub_self])
  rw [not_imp_comm.1 (hx s) h, not_imp_comm.1 (hy s) h, sub_self]

/-- **Uniqueness of the unitriangular eigenvector**: when `f` is triangular on the `b s` with
`s < t` and its diagonal coefficient at `t` differs from those at the smaller indices by regular
elements, every eigenvector of `f` of the form `b t + ∑_{s < t} c_s • b s` is
`b.triangularEigenvector f t`. -/
theorem eq_triangularEigenvector
    (hreg : ∀ s < t, IsLeftRegular (b.repr (f (b t)) t - b.repr (f (b s)) s)) {x : M} {c : R}
    (hx : b.repr x t = 1) (hle : ∀ s, b.repr x s ≠ 0 → s ≤ t) (h : f x = c • x) :
    x = b.triangularEigenvector f t := by
  obtain ⟨hy, hyle, -⟩ := triangularEigenvector_spec ⟨x, hx, hle, c, h⟩
  have hf' (r : T) (hr : r < t) := hf r hr t hr.not_ge
  rw [b.eq_repr_apply_self_of_apply_eq_smul f hf' (hx ▸ isRegular_one.left) (Commute.all _ _)
    hle h] at h
  exact b.eq_of_apply_eq_smul f hf hreg (hx.trans hy.symm) hle hyle h
    (b.apply_triangularEigenvector f hf')

/-- **A triangular eigenvector is an eigenvector of every triangular endomorphism that commutes with
`f` at it**: let `f` be triangular on the `b s` with `s < t`, and let `x`, supported on the indices
`s ≤ t`, be an eigenvector of `f` whose eigenvalue differs by regular elements from the diagonal
coefficients of `f` at the `s < t`. If `g` is triangular on the `b s` with `s ≤ t` and
`f (g x) = g (f x)`, then `x` is an eigenvector of `g`, for the diagonal coefficient of `g` at
`t`. -/
theorem apply_eq_repr_smul_of_comm {g : Module.End R M}
    (hg : ∀ r ≤ t, ∀ s, ¬ s ≤ r → b.repr (g (b r)) s = 0) {c : R}
    (hreg : ∀ s < t, IsLeftRegular (c - b.repr (f (b s)) s)) {x : M}
    (hle : ∀ s, b.repr x s ≠ 0 → s ≤ t) (h : f x = c • x) (hcomm : f (g x) = g (f x)) :
    g x = b.repr (g (b t)) t • x := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  -- The difference is an eigenvector of `f` for `c`, supported on the indices `s < t`.
  refine sub_eq_zero.1 (b.eq_zero_of_apply_eq_smul f hf hreg (fun s ↦ not_imp_comm.1 fun hs ↦ ?_)
    (by rw [map_sub, hcomm, h, map_smul, map_smul, h, smul_sub, smul_comm]))
  have h' : b.repr (g x) s = b.repr x t * b.repr (g (b t)) s :=
    b.apply_eq_repr_smul_of_forall_lt (b.coord s ∘ₗ g)
      (fun r hr ↦ hg r hr.le s fun hsr ↦ hs (hsr.trans_lt hr)) hle
  rw [map_sub, sub_apply, h', map_smul, smul_apply, smul_eq_mul]
  obtain rfl | hst := eq_or_ne s t
  · rw [mul_comm, sub_self]
  · have hst' : ¬ s ≤ t := fun h ↦ hs (h.lt_of_ne hst)
    rw [hg t le_rfl s hst', not_imp_comm.1 (hle s) hst', mul_zero, mul_zero, sub_zero]

end Uniqueness

variable (hf : ∀ r ≤ t, ∀ s, ¬ s ≤ r → b.repr (f (b r)) s = 0)
include hf

/-- The unitriangular eigenvector at `t` has coordinate `1` at `t`, when `T` is well founded, `f` is
triangular on the `b s` with `s ≤ t` and its diagonal coefficients separate `t` by units from the
smaller indices. -/
theorem repr_triangularEigenvector_self [WellFoundedLT T]
    (hsep : ∀ s < t, IsUnit (b.repr (f (b t)) t - b.repr (f (b s)) s)) :
    b.repr (b.triangularEigenvector f t) t = 1 := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  set A : Module.End R M := b.repr (f (b t)) t • 1 - f with hA
  have hAb {s : T} (hs : s ≤ t) :=
    b.smul_one_sub_apply_sub_smul_mem_span_image_Iio f (b.repr (f (b t)) t) (hf s hs)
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
    (fun r hrt s hs ↦ by rw [hg, hf r hrt.le s hs, map_zero]) (fun s hs ↦ ?_)
    (by rw [hr, b.repr_triangularEigenvector_self f hf hsep, map_one])
    (fun s hs ↦ by_contra fun h ↦ hs ?_)
    (by rw [← hfg, b.apply_triangularEigenvector f fun r hr ↦ hf r hr.le t hr.not_ge, map_smulₛₗ])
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
