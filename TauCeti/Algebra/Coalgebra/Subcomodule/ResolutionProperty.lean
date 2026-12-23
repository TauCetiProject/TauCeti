/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Subcoalgebra.RegularSubcomodule

/-!
# The resolution property of a coalgebra

A coalgebra `C` over a commutative semiring `R` has the resolution property when it is the directed
union of its subcomodules, for the regular coaction, whose underlying modules are finitely generated
and projective. For the coordinate Hopf algebra of a flat affine group scheme `G` over `R`, this
makes the representations of `G` on finite projective modules large enough to recover `G`.

## Main definitions

* `TauCeti.Coalgebra.HasResolutionProperty`: every finitely generated submodule of `C` lies in a
  subcomodule whose underlying module is finitely generated and projective.

## Main results

* `TauCeti.Coalgebra.hasResolutionProperty_iff_directedOn`: the property says that the finite
  projective subcomodules form a directed family that covers `C`.
* `TauCeti.Coalgebra.HasResolutionProperty.flat`: such a coalgebra over a commutative ring is
  flat.
* `TauCeti.Coalgebra.HasResolutionProperty.of_isSemisimpleRing`: every coalgebra over a semisimple
  commutative ring, for example a field, has the resolution property.
* `Module.Basis.hasResolutionProperty_of_isGroupLikeElem`: a coalgebra with a basis of group-like
  elements has the resolution property.
* `TauCeti.Coalgebra.hasResolutionProperty_monoidAlgebra`: the case of monoid algebras, which
  contains the coordinate rings of split tori over any base.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5 and §2.2.
-/

public section

universe u v w

namespace TauCeti.Coalgebra

section Semiring

variable (R : Type u) (C : Type v) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- A coalgebra has the resolution property when every finitely generated submodule lies in a
subcomodule of the regular comodule whose underlying module is finitely generated and projective. -/
def HasResolutionProperty : Prop :=
  ∀ E : Submodule R C, E.FG → ∃ N : Subcomodule R C C,
    Module.Finite R N.toSubmodule ∧ Module.Projective R N.toSubmodule ∧ E ≤ N.toSubmodule

variable {R C}

/-- The defining condition of the resolution property. -/
theorem hasResolutionProperty_iff :
    HasResolutionProperty R C ↔ ∀ E : Submodule R C, E.FG → ∃ N : Subcomodule R C C,
      Module.Finite R N.toSubmodule ∧ Module.Projective R N.toSubmodule ∧ E ≤ N.toSubmodule :=
  Iff.rfl

/-- A coalgebra has the resolution property exactly when the subcomodules whose underlying modules
are finitely generated and projective form a directed family that covers it. -/
theorem hasResolutionProperty_iff_directedOn :
    HasResolutionProperty R C ↔
      DirectedOn (· ≤ ·) {N : Subcomodule R C C |
        Module.Finite R N.toSubmodule ∧ Module.Projective R N.toSubmodule} ∧
      ∀ c : C, ∃ N : Subcomodule R C C,
        (Module.Finite R N.toSubmodule ∧ Module.Projective R N.toSubmodule) ∧ c ∈ N := by
  refine ⟨fun h ↦ ⟨fun N hN Q hQ ↦ ?_, fun c ↦ ?_⟩, fun ⟨hdir, hmem⟩ E hE ↦ ?_⟩
  · obtain ⟨K, hK, hK', hle⟩ := h (N.toSubmodule ⊔ Q.toSubmodule)
      ((Module.Finite.iff_fg.mp hN.1).sup (Module.Finite.iff_fg.mp hQ.1))
    exact ⟨K, ⟨hK, hK'⟩, le_sup_left.trans hle, le_sup_right.trans hle⟩
  · obtain ⟨N, hN, hN', hle⟩ := h (R ∙ c) (Submodule.fg_span_singleton c)
    exact ⟨N, ⟨hN, hN'⟩, hle (Submodule.mem_span_singleton_self c)⟩
  · obtain ⟨s, rfl⟩ := hE
    obtain ⟨N₀, hN₀, -⟩ := hmem 0
    obtain ⟨N, hN, hs⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
      (f := fun N : Subcomodule R C C ↦ (N : Set C)) ⟨N₀, hN₀⟩ hdir (s := s) fun c _ ↦ by
        obtain ⟨N, hN, hc⟩ := hmem c
        exact Set.mem_iUnion₂_of_mem hN hc
    exact ⟨N, hN.1, hN.2, Submodule.span_le.mpr hs⟩

/-- A coalgebra with a basis of group-like elements has the resolution property: finitely many basis
vectors span a finite free subcomodule. -/
theorem _root_.Module.Basis.hasResolutionProperty_of_isGroupLikeElem {κ : Type w}
    (b : Module.Basis κ R C) (hb : ∀ i, IsGroupLikeElem R (b i)) : HasResolutionProperty R C := by
  classical
  rintro _ ⟨t, rfl⟩
  let s : Finset κ := t.biUnion fun x ↦ (b.repr x).support
  let D := Subcoalgebra.groupLikeSetSpan (R := R) (C := C) ((fun i ↦ ⟨b i, hb i⟩) '' (s : Set κ))
  have hD : D.toRegularSubcomodule.toSubmodule = Submodule.span R (b '' s) := by
    rw [Subcoalgebra.toRegularSubcomodule_toSubmodule, Subcoalgebra.groupLikeSetSpan_toSubmodule,
      Set.image_image]
  refine ⟨D.toRegularSubcomodule, ?_, ?_, ?_⟩
  · rw [hD]
    exact Module.Finite.span_of_finite R (s.finite_toSet.image b)
  · rw [hD, Set.image_eq_range]
    exact .of_basis (Module.Basis.span (b.linearIndependent.comp _ Subtype.val_injective))
  · rw [hD, Submodule.span_le]
    exact fun x hx ↦ b.mem_span_image.mpr
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem (fun x ↦ (b.repr x).support) hx))

end Semiring

section Ring

variable {R : Type u} {C : Type v} [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- A coalgebra over a commutative ring with the resolution property is flat. -/
theorem HasResolutionProperty.flat (h : HasResolutionProperty R C) : Module.Flat R C := by
  let _ : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  -- The relation holds in a finite projective subcomodule, where it is trivial.
  obtain ⟨N, -, hN, hle⟩ := h (Submodule.span R (Set.range x))
    (Submodule.fg_span (Set.finite_range x))
  let y (i : Fin l) : N.toSubmodule := ⟨x i, hle (Submodule.subset_span ⟨i, rfl⟩)⟩
  obtain ⟨k, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := f) (x := y)
    (N.toSubmodule.subtype_injective (by simpa [y] using hfx))
  refine ⟨k, a, fun j ↦ z j, fun i ↦ ?_, ha⟩
  simpa [y] using congrArg N.toSubmodule.subtype (hz i)

/-- Every coalgebra over a semisimple commutative ring, for example a field, has the resolution
property. -/
theorem HasResolutionProperty.of_isSemisimpleRing [IsSemisimpleRing R] :
    HasResolutionProperty R C := fun E hE ↦ by
  let _ : AddCommGroup C := Module.addCommMonoidToAddCommGroup R
  have : Module.Projective R C := Module.projective_of_isSemisimpleRing R C
  obtain ⟨N, hN, hle⟩ := Subcomodule.exists_finite_subcomodule_of_fg (C := C) E hE
  exact ⟨N, hN, Module.projective_of_isSemisimpleRing R N.toSubmodule, hle⟩

end Ring

/-- The monoid algebra `R[G]` of a type `G`, with every element of `G` group-like, has the
resolution property over every commutative semiring `R`. -/
theorem hasResolutionProperty_monoidAlgebra (R : Type u) [CommSemiring R] (G : Type v) :
    HasResolutionProperty R (MonoidAlgebra R G) :=
  (MonoidAlgebra.basis G R).hasResolutionProperty_of_isGroupLikeElem fun g ↦ by simp

end TauCeti.Coalgebra
