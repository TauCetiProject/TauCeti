/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic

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
`ι.submoduleComap (range f)`, the corestriction of `ι` to `range f` on that subspace. The scalars
need only form a semiring: since `M` is an additive group and `C` complements `ker f`, both
`ker f` and `C` are closed under negation. -/
theorem LinearMap.exists_comp_eq_comp_subtype_comap_range {R M N V : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    (f : M →ₗ[R] N) (hf : IsComplemented (ker f)) (ι : V →ₗ[R] N) :
    ∃ A : (range f).comap ι →ₗ[R] M, f ∘ₗ A = ι ∘ₗ ((range f).comap ι).subtype := by
  obtain ⟨C, hC⟩ := hf
  -- Every `x : M` splits as `p + c` with `p ∈ ker f` and `c ∈ C`.
  have hsplit (x : M) : ∃ p ∈ ker f, ∃ c ∈ C, p + c = x := by
    refine Submodule.mem_sup.mp ?_
    rw [hC.sup_eq_top]
    exact Submodule.mem_top
  -- `ker f` and `C` are closed under negation, although `R` is only a semiring.
  have hnegK {p : M} (hp : p ∈ ker f) : -p ∈ ker f := by
    rw [mem_ker]
    calc f (-p) = f (-p) + f p := by rw [mem_ker.mp hp, add_zero]
      _ = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  have hnegC {c : M} (hc : c ∈ C) : -c ∈ C := by
    -- Split `-c` as `p + c'`; then `c + c' = -p` lies in `ker f ⊓ C = ⊥`, so `c' = -c`.
    obtain ⟨p, hp, c', hc', hpc⟩ := hsplit (-c)
    have hcc' : c + c' = -p := eq_neg_of_add_eq_zero_left <| by
      rw [add_assoc, add_comm c', hpc, add_neg_cancel]
    have hmem : c + c' ∈ ker f ⊓ C :=
      Submodule.mem_inf.mpr ⟨by rw [hcc']; exact hnegK hp, C.add_mem hc hc'⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    rwa [neg_eq_of_add_eq_zero_right hmem]
  -- `f` maps `C` bijectively onto `range f`.
  let fC : C →ₗ[R] range f :=
    (f ∘ₗ C.subtype).codRestrict _ fun c ↦ range_comp_le_range C.subtype f (mem_range_self _ c)
  have hfC (c : C) : (fC c : N) = f c := by
    rw [codRestrict_apply, comp_apply, Submodule.subtype_apply]
  have hbij : Function.Bijective fC := by
    refine ⟨fun y y' hyy' ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · -- `y + -y'` lies in `ker f ⊓ C = ⊥`.
      have hker : f (y + -y') = 0 := by
        rw [map_add, ← hfC, hyy', hfC, ← map_add, add_neg_cancel, map_zero]
      have hmem : (y : M) + -y' ∈ ker f ⊓ C :=
        Submodule.mem_inf.mpr ⟨hker, C.add_mem y.property (hnegC y'.property)⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot, add_neg_eq_zero] at hmem
      exact Subtype.ext hmem
    · -- A preimage `p + c` of `z`, with `p ∈ ker f` and `c ∈ C`, gives `f c = z`.
      obtain ⟨x, rfl⟩ := mem_range.mp hz
      obtain ⟨p, hp, c, hc, rfl⟩ := hsplit x
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      rw [hfC, Submodule.coe_mk, Submodule.coe_mk, map_add, mem_ker.mp hp, zero_add]
  let e : C ≃ₗ[R] range f := .ofBijective fC hbij
  -- The lift is `e⁻¹` after the corestriction `ι.submoduleComap (range f)` of `ι` to `range f`.
  refine ⟨C.subtype ∘ₗ e.symm.toLinearMap ∘ₗ ι.submoduleComap (range f), ext fun φ ↦ ?_⟩
  rw [comp_apply, comp_apply, comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, ← hfC,
    ← LinearEquiv.ofBijective_apply (hf := hbij), e.apply_symm_apply, submoduleComap_apply_coe,
    comp_apply, Submodule.subtype_apply]
