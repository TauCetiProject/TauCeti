/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Span.Complement

/-!
# Based maps between modules with bases

Let `S` be a ring over a ring `R`, and let `M` and `N` be `S`-modules with `R`-bases `b` and `c`. An
`S`-linear map `g : M → N` is *based* if it sends each `b i` to `0` or to a vector of `c`, and its
kernel is the `R`-span of the `b i` that it kills. If `R` is a ring, then given the first condition,
the second says that `g` sends the other `b i` to different vectors.

If `S` is a quantized enveloping algebra over `R = ℚ(v)`, and `b` and `c` are the bases of two based
modules, the based maps are the morphisms of based modules of Lusztig. The case `S = R` is that of
linear maps given by an injective partial map between the index sets.

## Main definitions

* `Module.Basis.IsBasedMap`: based maps.

## Main results

* `Module.Basis.IsBasedMap.apply_eq_zero_iff`: the kernel of a based map, elementwise.
* `Module.Basis.isBasedMap_of_injOn`: a map that sends the `b i` that it does not kill to different
  vectors of `c` is based. Over a ring the converse holds, `Module.Basis.isBasedMap_iff_injOn`.
* `Module.Basis.IsBasedMap.id`, `Module.Basis.IsBasedMap.comp`: identities and composites.
* `Module.Basis.isBasedMap_of_injective`: injective maps that send basis vectors to basis vectors.
* `Module.Basis.restrictScalars_range_eq_span`: the image of a based map is spanned by the vectors
  of `c` that it contains.
* `Module.Basis.exists_apply_eq_of_mem_range`: these vectors are values `g (b i)`.
* `Module.Basis.apply_map_eq_of_forall_apply_eq`: a based map intertwines semilinear maps that fix
  the vectors of the two bases, for instance the bar maps of two based modules.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.3.
-/

public section

open Submodule

namespace Module.Basis

section Linear

variable {I J R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {b : Basis I R M} {c : Basis J R N} {g : M →ₗ[R] N}

/-- If an `R`-linear map sends each `b i` to `0` or to a vector of `c`, then every vector of `c` in
its image is some `g (b i)`. For a based `S`-linear map, apply this to its restriction of scalars.
-/
theorem exists_apply_eq_of_mem_range [Nontrivial R]
    (hb : ∀ i, g (b i) = 0 ∨ g (b i) ∈ Set.range c) {j : J} (hj : c j ∈ LinearMap.range g) :
    ∃ i, g (b i) = c j := by
  obtain ⟨x, hx⟩ := hj
  by_contra! h
  have h0 : c.coord j ∘ₗ g = 0 := b.ext fun i => by
    rcases hb i with h0 | ⟨l, hl⟩
    · simp [h0]
    · have hlj : j ≠ l := fun hlj => h i (by rw [← hl, hlj])
      simp [← hl, Finsupp.single_eq_of_ne hlj]
  simpa [hx] using LinearMap.congr_fun h0 x

/-- An `R`-linear map that sends each `b i` to `0` or to a member of a family `c` intertwines
semilinear maps that fix the vectors of `b` and of `c`. For a based `S`-linear map, apply this to
its restriction of scalars. -/
theorem apply_map_eq_of_forall_apply_eq {c : J → N} {σ : R →+* R} {ψ : M →ₛₗ[σ] M}
    {φ : N →ₛₗ[σ] N} (hψ : ∀ i, ψ (b i) = b i) (hφ : ∀ j, φ (c j) = c j)
    (hb : ∀ i, g (b i) = 0 ∨ g (b i) ∈ Set.range c) (x : M) : g (ψ x) = φ (g x) :=
  LinearMap.congr_fun (b.ext (f₁ := g.comp ψ) (f₂ := φ.comp g) fun i => by
      rcases hb i with h0 | ⟨j, hj⟩
      · simp [hψ, h0]
      · simp [hψ, ← hj, hφ]) x

end Linear

section Semiring

variable {I J R S M N : Type*} [Semiring R] [Semiring S] [SMul R S] [AddCommMonoid M] [Module R M]
  [Module S M] [IsScalarTower R S M] [AddCommMonoid N] [Module R N] [Module S N]
  [IsScalarTower R S N]

/-- **Based maps** (Lusztig 1993, 27.1.3). An `S`-linear map between modules with `R`-bases `b` and
`c` is *based* if it sends each `b i` to `0` or to a vector of `c`, and its kernel is the `R`-span
of the `b i` that it kills. -/
structure IsBasedMap (b : Basis I R M) (c : Basis J R N) (g : M →ₗ[S] N) : Prop where
  /-- Each `b i` is sent to `0` or to a vector of `c`. -/
  apply_eq_zero_or_mem_range : ∀ i, g (b i) = 0 ∨ g (b i) ∈ Set.range c
  /-- The kernel is spanned by the `b i` that it contains. -/
  restrictScalars_ker_eq_span :
    (LinearMap.ker g).restrictScalars R = span R (b '' {i | g (b i) = 0})

variable {b : Basis I R M} {c : Basis J R N} {g : M →ₗ[S] N}

/-- The image of a linear map that sends each `b i` to `0` or to a member of a family `c`, for
instance of a based map, is spanned by the members of `c` that it contains. -/
theorem restrictScalars_range_eq_span {c : J → N}
    (hb : ∀ i, g (b i) = 0 ∨ g (b i) ∈ Set.range c) :
    (LinearMap.range g).restrictScalars R = span R (c '' {j | c j ∈ LinearMap.range g}) := by
  refine le_antisymm ?_ (span_le.2 ?_)
  · rw [← LinearMap.range_restrictScalars, b.range_eq_span_comp, span_le]
    rintro _ ⟨i, rfl⟩
    rw [Function.comp_apply, LinearMap.restrictScalars_apply]
    rcases hb i with h0 | ⟨j, hj⟩
    · rw [h0]
      exact zero_mem _
    · rw [← hj]
      exact subset_span ⟨j, ⟨b i, hj.symm⟩, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩
    rwa [SetLike.mem_coe, restrictScalars_mem]

omit [IsScalarTower R S N] in
/-- An injective linear map that sends basis vectors to basis vectors is based. -/
theorem isBasedMap_of_injective (hg : Function.Injective g) (hb : ∀ i, g (b i) ∈ Set.range c) :
    IsBasedMap b c g where
  apply_eq_zero_or_mem_range i := .inr (hb i)
  restrictScalars_ker_eq_span := by
    rw [LinearMap.ker_eq_bot_of_injective hg, restrictScalars_bot, eq_comm, span_eq_bot]
    rintro _ ⟨i, hi, rfl⟩
    exact hg ((Set.mem_ofPred_eq.mp hi).trans (map_zero g).symm)

/-- A linear map that sends each `b i` to `0` or to a vector of `c`, and sends the `b i` that it
does not kill to different vectors, is based. -/
theorem isBasedMap_of_injOn (hb : ∀ i, g (b i) = 0 ∨ g (b i) ∈ Set.range c)
    (h : Set.InjOn (fun i => g (b i)) {i | g (b i) ≠ 0}) : IsBasedMap b c g := by
  refine ⟨hb, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [restrictScalars_mem, LinearMap.mem_ker] at hx
    refine b.mem_span_image_iff_repr_eq_zero.2 fun i hgi => ?_
    obtain ⟨j, hj⟩ := (hb i).resolve_left hgi
    -- The coordinate of `g x` at `j` is that of `x` at `i`, since only `b i` is sent to `c j`.
    have hcoord : c.coord j ∘ₗ g.restrictScalars R = b.coord i := b.ext fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simp [← hj]
      · have hc : c.repr (g (b l)) j = 0 := by
          rcases hb l with h0 | ⟨m, hm⟩
          · simp [h0]
          · have hjm : j ≠ m := fun hjm => by
              have hli : g (b l) = g (b i) := by rw [← hm, ← hj, hjm]
              exact hl (h (fun h0 => hgi (hli.symm.trans h0)) hgi hli)
            rw [← hm, repr_self, Finsupp.single_eq_of_ne hjm]
        simp [hc, Finsupp.single_eq_of_ne' hl]
    simpa [hx] using (LinearMap.congr_fun hcoord x).symm
  · rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    rwa [SetLike.mem_coe, restrictScalars_mem, LinearMap.mem_ker]

namespace IsBasedMap

omit [IsScalarTower R S N] in
/-- A based map kills `x` if and only if `x` is in the `R`-span of the `b i` that it kills. -/
theorem apply_eq_zero_iff (hg : IsBasedMap b c g) {x : M} :
    g x = 0 ↔ x ∈ span R (b '' {i | g (b i) = 0}) := by
  rw [← hg.restrictScalars_ker_eq_span, restrictScalars_mem, LinearMap.mem_ker]

/-- The identity is based. -/
protected theorem id (b : Basis I R M) : IsBasedMap b b (LinearMap.id : M →ₗ[S] M) :=
  isBasedMap_of_injective Function.injective_id fun i => ⟨i, by simp⟩

/-- A composite of based maps is based. -/
protected theorem comp {L P : Type*} [AddCommMonoid P] [Module R P] [Module S P]
    {d : Basis L R P} {g' : N →ₗ[S] P} (hg' : IsBasedMap c d g')
    (hg : IsBasedMap b c g) : IsBasedMap b d (g' ∘ₗ g) where
  apply_eq_zero_or_mem_range i := by
    rcases hg.apply_eq_zero_or_mem_range i with h0 | ⟨j, hj⟩
    · simp [h0]
    · rw [LinearMap.comp_apply, ← hj]
      exact hg'.apply_eq_zero_or_mem_range j
  restrictScalars_ker_eq_span := by
    set s : Set I := {i | (g' ∘ₗ g) (b i) = 0}
    have hs : span R (b '' s) ≤ (LinearMap.ker (g' ∘ₗ g)).restrictScalars R := by
      rw [span_le]
      rintro _ ⟨i, hi, rfl⟩
      rwa [SetLike.mem_coe, restrictScalars_mem, LinearMap.mem_ker]
    refine le_antisymm (fun x hx => ?_) hs
    -- Write `x = y + z`, with `y` in the span of the `b i` with `i ∈ s` and `z` in that of the
    -- others.
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1
      ((span_image_sup_span_image_compl b s).trans b.span_eq ▸ mem_top (x := x))
    have hgz : g z ∈ span R (c '' {j | g' (c j) = 0}) := by
      have hy0 := hs hy
      rw [restrictScalars_mem, LinearMap.mem_ker] at hx hy0
      rw [map_add, hy0, zero_add, LinearMap.comp_apply] at hx
      exact hg'.apply_eq_zero_iff.1 hx
    -- Also `g z` is in the span of the `c j` that `g'` does not kill.
    have hgz' : g z ∈ span R (c '' {j | g' (c j) = 0}ᶜ) := by
      refine mapsTo_span (f := g.restrictScalars R) ?_ hz
      rintro _ ⟨i, hi, rfl⟩
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, LinearMap.comp_apply] at hi
      obtain ⟨j, hj⟩ := (hg.apply_eq_zero_or_mem_range i).resolve_left fun h0 =>
        hi (by rw [h0, map_zero])
      exact ⟨j, by rwa [Set.mem_compl_iff, Set.mem_ofPred_eq, hj], hj⟩
    have hgz0 : g z = 0 := disjoint_def.1
      (c.linearIndependent.disjoint_span_image disjoint_compl_right) _ hgz hgz'
    have hz' : z ∈ span R (b '' s) := by
      refine span_mono (Set.image_mono fun i hi => ?_) (hg.apply_eq_zero_iff.1 hgz0)
      rw [Set.mem_ofPred_eq] at hi ⊢
      rw [LinearMap.comp_apply, hi, map_zero]
    exact add_mem hy hz'

end IsBasedMap

end Semiring

section Ring

variable {I J R S M N : Type*} [Ring R] [Semiring S] [SMul R S] [AddCommGroup M]
  [Module R M] [Module S M] [IsScalarTower R S M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N] {b : Basis I R M} {c : Basis J R N} {g : M →ₗ[S] N}

/-- A linear map that sends each `b i` to `0` or to a vector of `c` is based if and only if it sends
the `b i` that it does not kill to different vectors. -/
theorem isBasedMap_iff_injOn (hb : ∀ i, g (b i) = 0 ∨ g (b i) ∈ Set.range c) :
    IsBasedMap b c g ↔ Set.InjOn (fun i => g (b i)) {i | g (b i) ≠ 0} := by
  refine ⟨fun h i hi j _ hij => ?_, isBasedMap_of_injOn hb⟩
  have : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    have := Module.subsingleton R M
    exact hi (by rw [Subsingleton.elim (b i) 0, map_zero])
  by_contra hne
  have h1 : b i - b j ∈ span R (b '' {i | g (b i) = 0}) :=
    h.apply_eq_zero_iff.1 (by rwa [map_sub, sub_eq_zero])
  simpa [Finsupp.single_eq_of_ne hne] using b.mem_span_image_iff_repr_eq_zero.1 h1 i hi

end Ring

end Module.Basis
