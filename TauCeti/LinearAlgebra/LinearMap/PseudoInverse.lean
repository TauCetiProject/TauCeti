/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Exact.Split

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

On a finite-dimensional space `V` over a division ring, let `p : V → U` have the section `E`, and
let `f : V → V` satisfy `ker f ≤ ker p`. Then `p` factors as `p = Y ∘ f`, and the splittings of `V`
as `ker Y × U` and as `ker p × U` give an injective `R : V → V` with `p ∘ R ∘ f = p` and
`R ∘ f ∘ E = E` (`LinearMap.exists_injective_comp_of_ker_le`).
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

open Module in
/-- Given a split projection `p` with section `E` on a finite-dimensional space, if `f` kills
only vectors in the kernel of `p`, an injective change of coordinates after `f` recovers the
projection and fixes the image of the section. -/
theorem LinearMap.exists_injective_comp_of_ker_le {K V U : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup U] [Module K U]
    (f : V →ₗ[K] V) (p : V →ₗ[K] U) (E : U →ₗ[K] V) (hs : p ∘ₗ E = LinearMap.id)
    (hker : ker f ≤ ker p) :
    ∃ R : V →ₗ[K] V, Function.Injective R ∧ (∀ z, p (R (f z)) = p z) ∧ ∀ a, R (f (E a)) = E a := by
  have hpE (a) : p (E a) = a := LinearMap.congr_fun hs a
  obtain ⟨Y, hY⟩ := (LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule f p).2 hker
  have hYf (z) : Y (f z) = p z := LinearMap.congr_fun hY z
  have hYc (a) : Y (f (E a)) = a := by rw [hYf, hpE]
  -- The kernels of `Y` and of `p` have the same dimension, since both maps are onto.
  have hrank : finrank K (LinearMap.ker Y) = finrank K (LinearMap.ker p) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y
    have h2 := LinearMap.finrank_range_add_finrank_ker p
    rw [LinearMap.range_eq_top.2 fun a ↦ ⟨f (E a), hYc a⟩, finrank_top] at h1
    rw [LinearMap.range_eq_top.2 fun a ↦ ⟨E a, hpE a⟩, finrank_top] at h2
    omega
  let L := LinearEquiv.ofFinrankEq _ _ hrank
  -- The sections `f ∘ E` of `Y` and `E` of `p` split `V` as `ker Y × U` and as `ker p × U`.
  let eY := LinearEquiv.ofBijective ((LinearMap.ker Y).subtype.coprod (f ∘ₗ E))
    ((LinearMap.exact_subtype_ker_map Y).bijective_coprod_of_comp_eq_id
      (LinearMap.ker Y).injective_subtype (LinearMap.ext hYc))
  let ep := LinearEquiv.ofBijective ((LinearMap.ker p).subtype.coprod E)
    ((LinearMap.exact_subtype_ker_map p).bijective_coprod_of_comp_eq_id
      (LinearMap.ker p).injective_subtype hs)
  let R := (eY.symm.trans (L.prodCongr (LinearEquiv.refl K U))).trans ep
  have hR (x : LinearMap.ker Y) (a : U) : R (x + f (E a)) = L x + E a := by
    have h : (x : V) + f (E a) = eY (x, a) := by simp [eY]
    simp [R, ep, h]
  refine ⟨R.toLinearMap, R.injective, fun z ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨⟨x, a⟩, hxa⟩ := eY.surjective (f z)
    have hz : (x : V) + f (E a) = f z := by simpa [eY] using hxa
    have ha : a = p z := by rw [← hYf, ← hz, map_add, hYc, LinearMap.mem_ker.1 x.property, zero_add]
    rw [LinearEquiv.coe_toLinearMap, ← hz, hR, map_add, hpE, LinearMap.mem_ker.1 (L x).property,
      zero_add, ha]
  · simpa using hR 0 a
