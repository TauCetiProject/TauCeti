/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Homogeneous
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Evaluation
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.PBW
import TauCeti.Algebra.LieRinehartAlgebra.Trivial

/-!
# The Poincaré--Birkhoff--Witt theorem

For a Lie algebra `L` over a commutative ring `R` that is projective as an `R`-module, the canonical
algebra map

`Sym(L) → gr U(L)`

from the symmetric algebra to the associated graded of the PBW filtration is an isomorphism. It
is surjective for every `L`
(`TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap_surjective`); this file proves
injectivity, the linear-independence half of the theorem.

## The argument

With the zero action on `R`, the Lie algebra `L` is a Lie–Rinehart algebra over `R`, and `U(L)` is
its enveloping algebra `V(R, L)`
(`TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.universalEnvelopingAlgebraEquiv`). The isomorphism
maps the PBW filtration into the filtration of `V(R, L)` by the number of factors from `L`. If a
form of degree `n` has class zero in `gr U(L)`, its image in `gr V(R, L)` is therefore zero, so the
form is zero by the theorem for Lie–Rinehart algebras,
`TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.pbwAssociatedGradedMap_injective`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap_injective`: every degreewise
  component of the canonical map is injective.
* `TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap_injective`: the canonical map
  `Sym(L) → gr U(L)` is injective.
* `TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedEquiv`: **the Poincaré--Birkhoff--Witt
  theorem**, the algebra isomorphism `Sym(L) ≃ₐ[R] gr U(L)` for projective `L`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Chapter V, §17.4.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §2.7.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

open TauCeti.Algebra
open TauCeti.Algebra.wordFiltration
open TauCeti.SymmetricAlgebra

universe u v

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

section ZeroAnchor

open TauCeti.LieRinehartAlgebra.EnvelopingAlgebra (filtration symbol symbol_congr symbol_smul
  symbol_eq_zero_iff universalEnvelopingAlgebraEquiv prod_map_ιLie_mem_filtration)

-- With the zero action on `R`, a Lie algebra over `R` is a Lie–Rinehart algebra over `R`.
attribute [local instance] LieRingModule.trivial

variable {R L}

private theorem universalEnvelopingAlgebraEquiv_prod (l : List L) :
    universalEnvelopingAlgebraEquiv R L (l.map (_root_.UniversalEnvelopingAlgebra.ι R)).prod =
      (l.map (TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.ιLie R R L)).prod := by
  simp [map_list_prod, Function.comp_def]

/-- The isomorphism of `U(L)` with `V(R, L)` maps the PBW filtration into the filtration by the
number of factors from `L`. -/
private theorem universalEnvelopingAlgebraEquiv_mem {n : ℕ} {u : U}
    (hu : u ∈ pbwFiltration R L n) :
    universalEnvelopingAlgebraEquiv R L u ∈ filtration R R L n := by
  have : pbwFiltration R L n ≤
      (filtration R R L n).comap (universalEnvelopingAlgebraEquiv R L).toLinearMap :=
    (pbwFiltration_le_iff R L).2 fun l hl ↦ by
      rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, universalEnvelopingAlgebraEquiv_prod]
      exact prod_map_ιLie_mem_filtration (by exact_mod_cast hl)
  exact this hu

/-- The class of a form of degree `n` in `gr U(L)` has a representative whose symbol in `gr V(R, L)`
is the image of the form. -/
private theorem exists_pbwGradedPieceMk_eq {n : ℕ} (p : homogeneousSubmodule R L n) :
    ∃ u : pbwFiltration R L n, pbwGradedPieceMk R L n u = pbwHomogeneousComponentMap R L n p ∧
      symbol R R L n ⟨_, universalEnvelopingAlgebraEquiv_mem u.property⟩ =
        TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.pbwAssociatedGradedMap R R L p := by
  obtain ⟨p, hp⟩ := p
  have hS := homogeneousSubmodule_eq_span R L n
  have hspan := hS ▸ hp
  induction hspan using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨l, hl, rfl⟩ := hq
    refine ⟨⟨_, prod_map_ι_mem_pbwFiltration R L hl.le⟩, ?_, ?_⟩
    · rw [pbwGradedPieceMk_apply, pbwHomogeneousComponentMap_prod_map_ι_of_length_eq R L l hl]
    · rw [TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.pbwAssociatedGradedMap_prod_map_ι]
      exact symbol_congr (by rw [hl]) (universalEnvelopingAlgebraEquiv_prod l)
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [(Submodule.mk_eq_zero _ hp).2 rfl, map_zero, map_zero]
    · rw [map_zero, symbol_eq_zero_iff]
      simp
  | add q r hq hr ihq ihr =>
    obtain ⟨u, hu, hu'⟩ := ihq (hS ▸ hq)
    obtain ⟨v, hv, hv'⟩ := ihr (hS ▸ hr)
    refine ⟨u + v, ?_, ?_⟩
    · rw [map_add, hu, hv, ← map_add, AddMemClass.mk_add_mk]
    · rw [map_add, ← hu', ← hv', ← map_add]
      exact symbol_congr rfl (by simp)
  | smul c q hq ihq =>
    obtain ⟨u, hu, hu'⟩ := ihq (hS ▸ hq)
    refine ⟨c • u, ?_, ?_⟩
    · rw [map_smul, hu, ← map_smul, SetLike.mk_smul_mk]
    · rw [map_smul, ← hu', ← Algebra.algebraMap_self_apply c, ← symbol_smul]
      exact symbol_congr rfl (by simp)

variable (R L) [Module.Projective R L]

/-- Every degreewise component of the canonical map `Sym(L) → gr U(L)` is injective when `L` is a
projective module. -/
theorem pbwHomogeneousComponentMap_injective (n : ℕ) :
    Function.Injective (pbwHomogeneousComponentMap R L n) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨u, hu, hsymbol⟩ := exists_pbwGradedPieceMk_eq p
  rw [hp, pbwGradedPieceMk_eq_zero_iff, pbwFiltrationPrevious_def] at hu
  have hmem : universalEnvelopingAlgebraEquiv R L u ∈ filtration R R L (n - 1) := by
    cases n with
    | zero =>
      rw [wordFiltrationPrevious_zero, Submodule.mem_bot] at hu
      rw [hu, map_zero]
      exact zero_mem _
    | succ n =>
      rw [wordFiltrationPrevious_succ, ← pbwFiltration_def] at hu
      simpa using universalEnvelopingAlgebraEquiv_mem hu
  rw [(symbol_eq_zero_iff _).2 hmem, eq_comm, map_eq_zero_iff _
    (LieRinehartAlgebra.EnvelopingAlgebra.pbwAssociatedGradedMap_injective R R L)] at hsymbol
  exact Subtype.ext hsymbol

end ZeroAnchor

variable [Module.Projective R L]

/-- **The linear-independence half of the Poincaré--Birkhoff--Witt theorem.** The canonical map
`Sym(L) → gr U(L)` is injective when `L` is a projective module. -/
theorem pbwAssociatedGradedMap_injective : Function.Injective (pbwAssociatedGradedMap R L) :=
  (pbwAssociatedGradedMap_injective_iff R L).2 (pbwHomogeneousComponentMap_injective R L)

/-- The canonical map `Sym(L) → gr U(L)` is bijective when `L` is a projective module. -/
theorem pbwAssociatedGradedMap_bijective : Function.Bijective (pbwAssociatedGradedMap R L) :=
  ⟨pbwAssociatedGradedMap_injective R L, pbwAssociatedGradedMap_surjective R L⟩

/-- **The Poincaré--Birkhoff--Witt theorem.** For a Lie algebra that is projective as a module, the
symmetric algebra is isomorphic to the associated graded of the PBW filtration of the enveloping
algebra, by the algebra map sending `x ∈ L` to the degree-one class of `ι(x)`. -/
noncomputable def pbwAssociatedGradedEquiv : SymmetricAlgebra R L ≃ₐ[R] PBWAssociatedGraded R L :=
  AlgEquiv.ofBijective (pbwAssociatedGradedMap R L) (pbwAssociatedGradedMap_bijective R L)

@[simp]
theorem coe_pbwAssociatedGradedEquiv :
    ⇑(pbwAssociatedGradedEquiv R L) = pbwAssociatedGradedMap R L :=
  (rfl)

end TauCeti.UniversalEnvelopingAlgebra
