/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# Irreducible Lie submodules are the atoms of the submodule lattice

`LieModule.IsIrreducible R L N` is a statement about the lattice `LieSubmodule R L N` of the Lie
submodules of `N` itself, whereas `IsAtom N` is a statement about the position of `N` in the
lattice `LieSubmodule R L M` of the Lie submodules of the ambient module. This file proves that the
two agree, so that a lattice-theoretic decomposition into atoms may be read as a decomposition into
irreducibles. It also records that every nonzero vector of an irreducible module generates the whole
module as a Lie submodule, and, dually, that the quotient by a Lie submodule is irreducible exactly
when that submodule is a coatom.

Both directions move along the inclusion `N.incl : N →ₗ⁅R,L⁆ M`, whose `map` and `comap` connect
the two lattices: `LieSubmodule.map_incl_lt_iff_lt_top` says that a proper Lie submodule of `N`
maps to a Lie submodule strictly below `N`, while `LieSubmodule.comap_incl_eq_top` and
`LieSubmodule.comap_incl_eq_bot` read the two extremes of a comap back in the ambient module. The
coatom statement runs the same way along the projection `LieSubmodule.Quotient.mk' N` instead.

Finally, when `L` kills no nonzero vector of `M`, an atom `N` satisfies `⁅L, N⁆ = N`. For the
adjoint module this applies to the minimal ideals of a Lie algebra with trivial centre, and an ideal
`I` with `⁅L, I⁆ = I` is preserved by every Lie module endomorphism of `L`.

## Main results

* `TauCeti.isIrreducible_iff_isAtom`: a Lie submodule is irreducible as a Lie module exactly when
  it is an atom of the lattice of Lie submodules of the ambient module.
* `TauCeti.lieSpan_singleton_eq_top_of_ne_zero`: every nonzero vector of an irreducible Lie module
  generates the whole module.
* `TauCeti.lieSpan_singleton_eq_top_of_lieSpan_eq`: the generator of a cyclic Lie submodule
  generates that submodule, read as a Lie module in its own right.
* `TauCeti.eq_top_of_mem_of_lieSpan_singleton_eq_top` and
  `TauCeti.notMem_iff_ne_top_of_lieSpan_eq_top`: a Lie submodule of a
  cyclic Lie module is proper if and only if it misses the generator.
* `TauCeti.lieSpan_apply_eq_top_of_lieSpan_eq_top`: the image of a generator of a cyclic Lie module
  under a surjective morphism of Lie modules, such as a quotient map, generates the target.
* `TauCeti.apply_ne_zero_of_lieSpan_eq_top_of_surjective`: a surjective morphism of Lie modules onto
  a nonzero module does not kill a generator.
* `TauCeti.eq_zero_of_apply_notMem_of_apply_mem`: a morphism of Lie modules out of an irreducible
  module that does not land inside a Lie submodule `D` sends only zero into `D`.
* `TauCeti.isIrreducible_quotient_iff_isCoatom`: the quotient of a Lie module by a Lie submodule is
  irreducible exactly when that submodule is a coatom of the lattice of Lie submodules.
* `TauCeti.top_lie_eq_self_of_isAtom`: an atom `N` of a Lie module without trivial part satisfies
  `⁅L, N⁆ = N`.
* `TauCeti.map_le_of_top_lie_eq`: a Lie module endomorphism of `L` preserves every Lie ideal `I`
  with `⁅L, I⁆ = I`, in particular every minimal ideal of a Lie algebra with trivial centre.
-/

public section

namespace TauCeti

variable {R L M : Type*} [CommRing R] [LieRing L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- **Every nonzero vector generates an irreducible Lie module.** If `M` is irreducible and
`m : M` is nonzero, then the Lie submodule spanned by `m` is all of `M`. -/
theorem lieSpan_singleton_eq_top_of_ne_zero [LieModule.IsIrreducible R L M]
    {m : M} (hm : m ≠ 0) : LieSubmodule.lieSpan R L {m} = ⊤ := by
  have : Nontrivial (LieSubmodule.lieSpan R L ({m} : Set M)) :=
    (LieSubmodule.nontrivial_iff_ne_bot R L M).mpr fun hbot ↦
      hm ((LieSubmodule.lieSpan_eq_bot_iff R L M).mp hbot m (Set.mem_singleton m))
  exact LieSubmodule.eq_top_of_isIrreducible R L M _

/-- **The generator of a cyclic Lie submodule generates it.** If a Lie submodule `N` of `M` is
spanned by a single vector `m`, then that vector, read inside `N`, spans the whole of `N`.
Otherwise the Lie submodule of `N` it spans would map to a Lie submodule strictly below `N`
(`LieSubmodule.map_incl_lt_iff_lt_top`), which nonetheless still contains `m`. -/
theorem lieSpan_singleton_eq_top_of_lieSpan_eq {N : LieSubmodule R L M} {m : M}
    (h : LieSubmodule.lieSpan R L {m} = N) :
    LieSubmodule.lieSpan R L {(⟨m, h ▸ LieSubmodule.subset_lieSpan rfl⟩ : N)} = ⊤ := by
  have hm : m ∈ N := h ▸ LieSubmodule.subset_lieSpan rfl
  by_contra hne
  have hlt : (LieSubmodule.lieSpan R L {(⟨m, hm⟩ : N)}).map N.incl < N :=
    LieSubmodule.map_incl_lt_iff_lt_top.mpr (lt_top_iff_ne_top.mpr hne)
  have hle : LieSubmodule.lieSpan R L {m} ≤ (LieSubmodule.lieSpan R L {(⟨m, hm⟩ : N)}).map N.incl :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
      ⟨⟨m, hm⟩, LieSubmodule.subset_lieSpan rfl, rfl⟩)
  rw [h] at hle
  exact absurd (hlt.trans_le hle) (lt_irrefl _)

/-- **A Lie submodule containing a generator of the ambient module is the whole module.** -/
theorem eq_top_of_mem_of_lieSpan_singleton_eq_top {N : LieSubmodule R L M} {m : M}
    (hm : m ∈ N) (hgen : LieSubmodule.lieSpan R L {m} = ⊤) : N = ⊤ := by
  apply top_unique
  rw [← hgen]
  exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hm)

/-- In a cyclic Lie module, a Lie submodule is proper exactly when it misses the generator. -/
theorem notMem_iff_ne_top_of_lieSpan_eq_top
    {v : M} (hgen : LieSubmodule.lieSpan R L {v} = ⊤) {N : LieSubmodule R L M} : v ∉ N ↔ N ≠ ⊤ := by
  constructor
  · rintro hvN rfl
    exact hvN trivial
  · intro hN hvN
    exact hN (eq_top_of_mem_of_lieSpan_singleton_eq_top hvN hgen)

/-- **The image of a generator of a cyclic Lie module generates the target of a surjection.** If
`v` generates `M` and `f : M →ₗ⁅R,L⁆ M₂` is surjective, then `f v` generates `M₂`; for instance the
image of `v` in a quotient `M ⧸ N` generates it. -/
theorem lieSpan_apply_eq_top_of_lieSpan_eq_top {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [LieRingModule L M₂] {v : M} (hgen : LieSubmodule.lieSpan R L {v} = ⊤)
    {f : M →ₗ⁅R,L⁆ M₂} (hf : Function.Surjective f) :
    LieSubmodule.lieSpan R L {f v} = ⊤ := by
  have hcomap : LieSubmodule.lieSpan R L {v} ≤ (LieSubmodule.lieSpan R L {f v}).comap f :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
      (LieSubmodule.mem_comap.mpr (LieSubmodule.subset_lieSpan rfl)))
  refine eq_top_iff.mpr fun q _ ↦ ?_
  obtain ⟨m, rfl⟩ := hf q
  exact LieSubmodule.mem_comap.mp (hcomap (hgen ▸ LieSubmodule.mem_top m))

/-- **A surjection onto a nonzero module does not kill a generator.** If `v` generates `M` and
`f : M →ₗ⁅R,L⁆ M₂` is surjective onto a nontrivial module, then `f v ≠ 0`, since `f v` generates
`M₂` (`TauCeti.lieSpan_apply_eq_top_of_lieSpan_eq_top`). -/
theorem apply_ne_zero_of_lieSpan_eq_top_of_surjective {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [LieRingModule L M₂] [Nontrivial M₂] {v : M} (hgen : LieSubmodule.lieSpan R L {v} = ⊤)
    {f : M →ₗ⁅R,L⁆ M₂} (hf : Function.Surjective f) : f v ≠ 0 := by
  intro h
  have hgen' := lieSpan_apply_eq_top_of_lieSpan_eq_top hgen hf
  rw [h, (LieSubmodule.lieSpan_eq_bot_iff R L M₂).mpr (by simp)] at hgen'
  exact bot_ne_top hgen'

/-- **A Lie module map out of an irreducible module sends only zero into a submodule it does not
land in.** If `M` is irreducible, `f : M →ₗ⁅R,L⁆ M₂`, and `D` is a Lie submodule of `M₂` with
`f x₀ ∉ D` for some `x₀`, then every `x` with `f x ∈ D` is zero. -/
theorem eq_zero_of_apply_notMem_of_apply_mem [LieModule.IsIrreducible R L M] {M₂ : Type*}
    [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] {f : M →ₗ⁅R,L⁆ M₂}
    {D : LieSubmodule R L M₂} {x₀ : M} (h₀ : f x₀ ∉ D) {x : M} (hx : f x ∈ D) : x = 0 := by
  rcases IsSimpleOrder.eq_bot_or_eq_top (D.comap f) with hb | ht
  · have hxS : x ∈ D.comap f := LieSubmodule.mem_comap.mpr hx
    rw [hb, LieSubmodule.mem_bot] at hxS
    exact hxS
  · have hx₀ : x₀ ∈ D.comap f := by
      rw [ht]
      exact LieSubmodule.mem_top x₀
    exact absurd (LieSubmodule.mem_comap.mp hx₀) h₀

/-- **The irreducible Lie submodules are the atoms.** A Lie submodule `N` of `M` is irreducible as
a Lie module exactly when it is an atom of `LieSubmodule R L M`, that is, when `N ≠ ⊥` and the only
Lie submodule of `M` strictly below `N` is `⊥`. -/
theorem isIrreducible_iff_isAtom (N : LieSubmodule R L M) :
    LieModule.IsIrreducible R L N ↔ IsAtom N := by
  constructor
  · intro hirr
    have hne : Nontrivial N := LieModule.nontrivial_of_isIrreducible R L N
    refine ⟨(LieSubmodule.nontrivial_iff_ne_bot R L M).1 hne, fun W hW ↦ ?_⟩
    have hcomap : W.comap N.incl ≠ ⊤ := fun hcon ↦
      absurd (le_antisymm hW.le (LieSubmodule.comap_incl_eq_top.1 hcon)) hW.ne
    have hbot := (IsSimpleOrder.eq_bot_or_eq_top (W.comap N.incl)).resolve_right hcomap
    rwa [LieSubmodule.comap_incl_eq_bot, inf_eq_right.2 hW.le] at hbot
  · intro hatom
    have : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot R L M).2 hatom.1
    refine LieModule.IsIrreducible.mk fun W hW ↦ ?_
    by_contra hne
    have hbot : W.map N.incl = ⊥ :=
      hatom.2 _ (LieSubmodule.map_incl_lt_iff_lt_top.2 (lt_top_iff_ne_top.2 hne))
    refine hW ((LieSubmodule.eq_bot_iff W).2 fun z hz ↦ ?_)
    have hmem : (z : M) ∈ W.map N.incl := ⟨z, hz, rfl⟩
    rw [hbot] at hmem
    exact Subtype.ext (by simpa using hmem)

variable [LieAlgebra R L] [LieModule R L M]

/-- **The quotient by a Lie submodule is irreducible exactly when that submodule is a coatom.**
A Lie submodule of `M ⧸ N` pulls back along the projection to a Lie submodule of `M` containing
`N`, which a coatom `N` forces to be either `N` itself, when the submodule is `⊥`, or all of `M`,
when it is `⊤`. Conversely, a Lie submodule strictly above `N` has a nonzero, hence full, image in
an irreducible `M ⧸ N`, and it contains `N`, so it is everything.

This is the Lie analogue of `isSimpleModule_iff_isCoatom`, which does not apply: the Lie submodules
of `M ⧸ N` are not the submodules of `M ⧸ N`. -/
theorem isIrreducible_quotient_iff_isCoatom {N : LieSubmodule R L M} :
    LieModule.IsIrreducible R L (M ⧸ N) ↔ IsCoatom N := by
  constructor
  · intro hirr
    have : Nontrivial (M ⧸ N) := LieModule.nontrivial_of_isIrreducible R L _
    obtain ⟨q, hq⟩ := exists_ne (0 : M ⧸ N)
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N q
    rw [Ne, LieSubmodule.Quotient.mk_eq_zero] at hq
    refine ⟨fun htop ↦ hq (htop ▸ LieSubmodule.mem_top x), fun P hP ↦ ?_⟩
    obtain ⟨y, hyP, hyN⟩ := IsConcreteLE.exists_of_lt hP
    have hmap : P.map (LieSubmodule.Quotient.mk' N) = ⊤ := by
      refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦ hyN ?_
      have hmem : LieSubmodule.Quotient.mk' N y ∈ P.map (LieSubmodule.Quotient.mk' N) :=
        ⟨y, hyP, rfl⟩
      rw [hbot] at hmem
      exact (LieSubmodule.Quotient.mk_eq_zero _).mp (by simpa using hmem)
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨w, hwP, hw⟩ : LieSubmodule.Quotient.mk' N z ∈ P.map (LieSubmodule.Quotient.mk' N) :=
      hmap ▸ LieSubmodule.mem_top _
    have hsub : z - w ∈ N :=
      (LieSubmodule.Quotient.mk_eq_zero _).mp (by rw [map_sub, sub_eq_zero]; exact hw.symm)
    simpa using add_mem (hP.le hsub) hwP
  · intro hN
    obtain ⟨m, hm⟩ : ∃ m : M, m ∉ N := by
      by_contra hcon
      push Not at hcon
      exact hN.1 (eq_top_iff.mpr fun x _ ↦ hcon x)
    have : Nontrivial (M ⧸ N) :=
      ⟨LieSubmodule.Quotient.mk' N m, 0, by rwa [Ne, LieSubmodule.Quotient.mk_eq_zero]⟩
    refine LieModule.IsIrreducible.mk fun P hP ↦ ?_
    have hle : N ≤ P.comap (LieSubmodule.Quotient.mk' N) := fun x hx ↦
      LieSubmodule.mem_comap.mpr (by
        rw [(LieSubmodule.Quotient.mk_eq_zero _).mpr hx]; exact P.zero_mem)
    rcases hle.lt_or_eq with hlt | heq
    · have htop := hN.2 _ hlt
      refine eq_top_iff.mpr fun q _ ↦ ?_
      obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N q
      have hx : x ∈ P.comap (LieSubmodule.Quotient.mk' N) := by
        rw [htop]; exact LieSubmodule.mem_top x
      exact LieSubmodule.mem_comap.mp hx
    · refine absurd ((LieSubmodule.eq_bot_iff P).mpr fun q hq ↦ ?_) hP
      obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N q
      have hx : x ∈ P.comap (LieSubmodule.Quotient.mk' N) := LieSubmodule.mem_comap.mpr hq
      rw [← heq] at hx
      exact (LieSubmodule.Quotient.mk_eq_zero _).mpr hx

/-- **An atom of a Lie module without trivial part is its own bracket with `L`.** If no nonzero
vector of `M` is killed by all of `L`, then every atom `N` of the lattice of Lie submodules
satisfies `⁅L, N⁆ = N`: the bracket lies in `N`, and it is nonzero since otherwise `L` would act
trivially on `N`. For `M = L` the hypothesis says that the centre of `L` is trivial. -/
theorem top_lie_eq_self_of_isAtom (hM : LieModule.maxTrivSubmodule R L M = ⊥)
    {N : LieSubmodule R L M} (hN : IsAtom N) : ⁅(⊤ : LieIdeal R L), N⁆ = N :=
  lie_eq_self_of_isAtom_of_ne_bot hN fun h ↦ hN.1 <| le_bot_iff.1 <|
    hM ▸ (LieModule.le_max_triv_iff_bracket_eq_bot R L M).2 h

/-- **A Lie module endomorphism of `L` preserves each ideal `I` with `⁅L, I⁆ = I`.** Such an
endomorphism `f` commutes with every `ad x`, so it maps `⁅I, L⁆` into `⁅I, L⁆`. -/
theorem map_le_of_top_lie_eq {I : LieIdeal R L} (hI : ⁅(⊤ : LieIdeal R L), I⁆ = I)
    (f : L →ₗ⁅R,L⁆ L) : LieSubmodule.map f I ≤ I := by
  conv_lhs => rw [← hI, LieSubmodule.lie_comm, LieSubmodule.map_bracket_eq]
  exact LieSubmodule.lie_le_left _ _

end TauCeti
