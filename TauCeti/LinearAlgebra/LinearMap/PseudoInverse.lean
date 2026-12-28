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

If two maps `f : V → W` and `g : U → V` satisfy `ker f ≤ range g`,
the projection onto `ker f` lifts through `g`. Thus the identity on `V` is a sum of a map
factoring through `g` and one factoring through `f`
(`LinearMap.exists_comp_add_comp_eq_id_iff_ker_le_range`).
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

namespace LinearMap

/-- The kernel of `f` lies in the range of `g` exactly when the identity is the sum of a
map factoring through `g` and one factoring through `f`. Given the inclusion, a pseudo-inverse
of `f` gives the projection onto its kernel, which lifts through `g`. -/
theorem exists_comp_add_comp_eq_id_iff_ker_le_range {R U V W : Type*}
    [Ring R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    [IsSemisimpleModule R U] [IsSemisimpleModule R V] [IsSemisimpleModule R W]
    (f : V →ₗ[R] W) (g : U →ₗ[R] V) :
    (∃ e : V →ₗ[R] U, ∃ b : W →ₗ[R] V, g ∘ₗ e + b ∘ₗ f = LinearMap.id) ↔ ker f ≤ range g := by
  constructor
  · rintro ⟨e, b, h⟩ v hv
    exact ⟨e v, by simpa [mem_ker.mp hv] using LinearMap.congr_fun h v⟩
  · intro h
    obtain ⟨b, hb⟩ := f.exists_comp_comp_eq_self
    let p : V →ₗ[R] V := LinearMap.id - b ∘ₗ f
    have hp (v : V) : p v ∈ range g := h (mem_ker.mpr (by
      change f (v - b (f v)) = 0
      rw [map_sub, show f (b (f v)) = f v from LinearMap.congr_fun hb v, sub_self]))
    obtain ⟨e, he⟩ := IsSemisimpleModule.lifting_property
      g.rangeRestrict g.surjective_rangeRestrict (p.codRestrict (range g) hp)
    have hcomp : g ∘ₗ e = p := LinearMap.ext fun v ↦
      congrArg Subtype.val (LinearMap.congr_fun he v)
    exact ⟨e, b, by rw [hcomp, sub_add_cancel]⟩

end LinearMap
