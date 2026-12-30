/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Pseudo-inverses of linear maps of semisimple modules

A **pseudo-inverse** of a linear map `f` is a linear map `g` in the opposite direction with
`f ∘ g ∘ f = f`. Every linear map between semisimple modules has one, in particular every linear
map of vector spaces over a division ring: the corestriction of `f` to its range splits because
`ker f` has a complement, and a section of it extends to the whole target because the range of
`f` has a complement.

A pseudo-inverse concretely splits the exact sequence from `ker f` through the range of `f`:
`1 - g ∘ f` takes values in `ker f` and fixes it. Additive functors preserve split exact
sequences; in particular, extension of scalars carries this splitting along.

The first splitting alone lifts any linear map `ι : V → N` through a linear map `f : M → N` whose
kernel has a complement, such as any linear map out of a semisimple module, on the subspace of the
vectors that `ι` sends into the range of `f` (`LinearMap.exists_comp_eq_comp_subtype_comap_range`).

The second splitting alone factors a linear map `g : M → P` through a linear map `f : M → N` into
a semisimple module as soon as `g` vanishes on the kernel of `f`
(`LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule`).

Conversely, over any ring, a projection `e` onto `ker f` and a complement `D` of the range of `f`
determine a reflexive pseudo-inverse `g`, with `f ∘ g ∘ f = f` and `g ∘ f ∘ g = g`, by the
conditions `g ∘ f = 1 - e` and `ker g = D` (`LinearMap.IsProj.exists_comp_eq_id_sub_and_ker_eq`).
-/

public section

/-- **Every linear map of semisimple modules has a pseudo-inverse**: a linear map `g` in the
opposite direction with `f ∘ g ∘ f = f`. This applies in particular to linear maps of vector
spaces over a division ring. -/
theorem LinearMap.exists_comp_comp_eq_self {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsSemisimpleModule R M] [IsSemisimpleModule R N]
    (f : M →ₗ[R] N) : ∃ g : N →ₗ[R] M, f ∘ₗ g ∘ₗ f = f := by
  obtain ⟨s, hs⟩ :=
    IsSemisimpleModule.lifting_property f.rangeRestrict f.surjective_rangeRestrict .id
  obtain ⟨g, hg⟩ :=
    IsSemisimpleModule.extension_property f.range.subtype f.range.injective_subtype s
  refine ⟨g, LinearMap.ext fun x ↦ ?_⟩
  have hgx : g (f x) = s (f.rangeRestrict x) := by
    simpa using LinearMap.congr_fun hg (f.rangeRestrict x)
  simpa [hgx] using congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

/-- A linear map `ι : V → N` lifts through a linear map `f : M → N` whose kernel has a complement,
on the subspace `(range f).comap ι` of the vectors that `ι` sends into the range of `f`. Every
submodule of a semisimple module has a complement (`exists_isCompl`), so this applies to every
linear map out of a semisimple module, in particular out of a vector space over a division ring.

As in the proof of Mathlib's `IsSemisimpleModule.lifting_property`, `f` maps a complement `C` of
`ker f` isomorphically onto `range f`; the lift is the inverse of this isomorphism after
`ι.submoduleComap (range f)`, the corestriction of `ι` to `range f` on that subspace. Mathlib's
`LinearMap.kerComplementEquivRange` is this isomorphism over a ring, for an additive group `N`.
Here the scalars need only form a semiring and `N` and `V` only additive monoids, so `V` may be,
say, a cone over `ℝ≥0`: since `M` is an additive group, `C` is closed under negation, which makes
`f` injective on `C`. -/
theorem LinearMap.exists_comp_eq_comp_subtype_comap_range {R M N V : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    (f : M →ₗ[R] N) (hf : IsComplemented (ker f)) (ι : V →ₗ[R] N) :
    ∃ A : (range f).comap ι →ₗ[R] M, f ∘ₗ A = ι ∘ₗ ((range f).comap ι).subtype := by
  obtain ⟨C, hC⟩ := hf
  -- Since `M` is an additive group, `f (-x)` is an additive inverse of `f x` in `N`.
  have hneg (x : M) : f (-x) + f x = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  -- `C` is closed under negation, although `R` is only a semiring: split `-c` as `p + c'` with
  -- `p ∈ ker f` and `c' ∈ C`; then `c + c' = -p` lies in `ker f ⊓ C = ⊥`, so `c' = -c`.
  have hnegC {c : M} (hc : c ∈ C) : -c ∈ C := by
    obtain ⟨p, c', hp, hc', hpc⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hC.codisjoint (-c)
    have hcc' : c + c' = -p := by
      rw [eq_sub_of_add_eq' hpc]
      abel
    have hkerp : -p ∈ ker f := mem_ker.mpr (by simpa [mem_ker.mp hp] using hneg p)
    have hzero : c + c' = 0 :=
      Submodule.disjoint_def.mp hC.disjoint _ (hcc' ▸ hkerp) (C.add_mem hc hc')
    exact neg_eq_of_add_eq_zero_right hzero ▸ hc'
  -- `f` maps `C` bijectively onto `range f`, as in `kerComplementEquivRange` over a ring; the
  -- negation closure of `C` gives injectivity.
  let e : C ≃ₗ[R] range f := .ofBijective (f.rangeRestrict ∘ₗ C.subtype) <| by
    refine ⟨fun y y' hyy' ↦ ?_, ?_⟩
    · have hfy : f y = f y' := by simpa using congrArg Subtype.val hyy'
      have hker : (y : M) + -y' ∈ ker f := by
        rw [mem_ker, map_add, hfy, add_comm, hneg]
      have hzero : (y : M) + -y' = 0 :=
        Submodule.disjoint_def.mp hC.disjoint _ hker (C.add_mem y.property (hnegC y'.property))
      exact Subtype.ext (add_neg_eq_zero.mp hzero)
    · rintro ⟨-, x, rfl⟩
      obtain ⟨p, c, hp, hc, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hC.codisjoint x
      exact ⟨⟨c, hc⟩, by simp [Subtype.ext_iff, mem_ker.mp hp]⟩
  have he (c : C) : (e c : N) = f c := by simp [e]
  -- The lift is `e⁻¹` after the corestriction `ι.submoduleComap (range f)` of `ι` to `range f`.
  refine ⟨C.subtype ∘ₗ e.symm.toLinearMap ∘ₗ ι.submoduleComap (range f), ext fun φ ↦ ?_⟩
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
  calc f (e.symm (ι.submoduleComap (range f) φ))
      = (e (e.symm (ι.submoduleComap (range f) φ)) : N) := (he _).symm
    _ = ι φ := by rw [e.apply_symm_apply, submoduleComap_apply_coe]

/-- A linear map `g : M → P` factors through a linear map `f : M → N` into a semisimple module, as
`g = g' ∘ f`, exactly when it vanishes on the kernel of `f`: then `g` induces a linear map on the
range of `f`, which extends to `N` because the range has a complement. This applies to all linear
maps of vector spaces over a division ring. Nothing is asked of `M` or of `P`; the version
`LinearMap.exists_comp_eq_iff_ker_le` asks instead that `P` be an injective module. -/
theorem LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule {R M N P : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [IsSemisimpleModule R N] (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    (∃ g' : N →ₗ[R] P, g' ∘ₗ f = g) ↔ ker f ≤ ker g := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g', rfl⟩
    exact ker_le_ker_comp f g'
  · obtain ⟨g', hg'⟩ := IsSemisimpleModule.extension_property f.range.subtype
      f.range.injective_subtype
      (f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict ⟨g, by rwa [ker_rangeRestrict]⟩)
    refine ⟨g', LinearMap.ext fun x ↦ ?_⟩
    simpa using LinearMap.congr_fun hg' (f.rangeRestrict x)

/-- **Pseudo-inverses with prescribed projections.** Let `e` be a projection onto the kernel of a
linear map `f : M → N`, and `D` a complement of the range of `f`. There is a linear map `g : N → M`
with `g ∘ f = 1 - e` and kernel `D`. It is a reflexive pseudo-inverse of `f`: `f ∘ g ∘ f = f`, since
`f ∘ e = 0`, and `g ∘ f ∘ g = g`, since `1 - f ∘ g` takes values in `D`. -/
theorem LinearMap.IsProj.exists_comp_eq_id_sub_and_ker_eq {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} {e : M →ₗ[R] M}
    (he : IsProj (ker f) e) {D : Submodule R N} (hD : IsCompl (range f) D) :
    ∃ g : N →ₗ[R] M, g ∘ₗ f = id - e ∧ ker g = D ∧ f ∘ₗ g ∘ₗ f = f ∧ g ∘ₗ f ∘ₗ g = g := by
  -- `1 - e` vanishes on `ker f`, so it factors through `f` on the range of `f`.
  let g : N →ₗ[R] M := (ker f).liftQ (id - e) (fun x hx ↦ by simp [he.map_id x hx]) ∘ₗ
    f.quotKerEquivRange.symm.toLinearMap ∘ₗ (range f).projectionOnto D hD
  have hfe (x : M) : f (e x) = 0 := he.map_mem x
  have hg (x : M) : g (f x) = x - e x := by
    have hx : (range f).projectionOnto D hD (f x) = ⟨f x, mem_range_self f x⟩ :=
      Submodule.projectionOnto_apply_left hD ⟨f x, mem_range_self f x⟩
    simp [g, hx, quotKerEquivRange_symm_apply_image]
  have hgD {y : N} (hy : y ∈ D) : g y = 0 := by
    simp [g, (Submodule.projectionOnto_apply_eq_zero_iff hD).2 hy]
  -- Every `y` is `f x + d` with `d ∈ D`, and then `g y = x - e x`.
  have hdec (y : N) : ∃ x, ∃ d ∈ D, f x + d = y := by
    obtain ⟨_, ⟨x, rfl⟩, d, hd, h⟩ :=
      Submodule.mem_sup.1 (hD.sup_eq_top ▸ Submodule.mem_top (x := y))
    exact ⟨x, d, hd, h⟩
  refine ⟨g, ext fun x ↦ by simp [hg], le_antisymm (fun y hy ↦ ?_) fun y hy ↦ hgD hy,
    ext fun x ↦ by simp [hg, hfe], ext fun y ↦ ?_⟩
  · obtain ⟨x, d, hd, rfl⟩ := hdec y
    have hx : f (g (f x + d)) = 0 := by rw [mem_ker.1 hy, map_zero]
    rw [map_add, hgD hd, add_zero, hg, map_sub, hfe, sub_zero] at hx
    rwa [hx, zero_add]
  · obtain ⟨x, d, hd, rfl⟩ := hdec y
    simp [hg, hgD hd, hfe]
