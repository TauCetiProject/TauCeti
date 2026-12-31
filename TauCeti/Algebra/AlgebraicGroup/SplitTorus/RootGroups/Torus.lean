/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic

/-!
# A split torus as its own split maximal torus

The split torus `𝔾ₘⁿ` over a commutative ring is a split maximal torus of itself. Its Lie algebra is
all of that of the group, so for a root datum without roots the empty family is a system of root
groups. This is the case of a split reductive group without roots. It is used for the central torus
of a product.

## Main definitions

* `TauCeti.SplitTorus.splitMaximalTorus`: the split torus as a split maximal torus of itself.
* `TauCeti.SplitTorus.rootGroups`: the empty system of root groups of a split torus.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13.
-/

public section

open CategoryTheory

namespace TauCeti.SplitTorus

universe u v w

variable (R : Type u) [CommRing R] (n : ℕ)

variable {R} in
private theorem hom_id_surjective (H : CommHopfAlgCat.{u} R) :
    Function.Surjective (𝟙 H : H ⟶ H).hom := by
  rw [CommHopfAlgCat.hom_id_eq_bialgHom_id]
  exact Function.surjective_id

variable {R} in
private theorem kerOfSurjective_hom_id (H : CommHopfAlgCat.{u} R) :
    HopfIdeal.kerOfSurjective (𝟙 H : H ⟶ H).hom (hom_id_surjective H) = ⊥ :=
  (HopfIdeal.kerOfSurjective_eq_bot_iff _ _).2 <| by
    rw [CommHopfAlgCat.hom_id_eq_bialgHom_id]
    exact Function.injective_id

/-- **The split torus of rank `n` as a split maximal torus of itself.** -/
noncomputable def splitMaximalTorus : SplitMaximalTorus R
    (DiagonalizableGroup.coordinateRing R (characterGroup (ULift.{u} (Fin n)))).obj n where
  coordinateMap := 𝟙 _
  surjective := hom_id_surjective _
  maximal k _ _ _ := by
    rw [kerOfSurjective_hom_id, CommHopfAlgCat.baseChangeHopfIdeal_bot]
    exact HopfIdeal.isMaximalTorus_bot (splitTorusCommHopfAlgProperty.torus _ _
      (((splitTorusCommHopfAlgProperty_iff _ _).2 ⟨n, ⟨Iso.refl _⟩⟩).baseChange k))

/-- The coordinate map of the split torus as its own maximal torus is the identity. -/
@[simp]
theorem splitMaximalTorus_coordinateMap : (splitMaximalTorus R n).coordinateMap = 𝟙 _ :=
  (rfl)

/-- The split torus is defined in itself by the zero ideal. -/
@[simp]
theorem definingIdeal_splitMaximalTorus : (splitMaximalTorus R n).definingIdeal = ⊥ :=
  (SplitMaximalTorus.definingIdeal_eq_kerOfSurjective _).trans (kerOfSurjective_hom_id _)

variable {ι : Type v} [IsEmpty ι] {Y : Type w} [AddCommGroup Y]

/-- **The system of root groups of a split torus**, for a root datum without roots. -/
noncomputable def rootGroups (P : RootDatum ι (ULift.{u} (Fin n) →₀ ℤ) Y) :
    (splitMaximalTorus R n).RootGroups P where
  rootHom := isEmptyElim
  rootHom_surjective := isEmptyElim
  hasConjugationWeight := isEmptyElim
  range_sup_iSup_range_eq_top := by
    rw [iSup_of_empty, sup_bot_eq, splitMaximalTorus_coordinateMap,
      CommHopfAlgCat.hom_id_eq_bialgHom_id, Derivation.dualCotangentMap_id, LinearMap.range_id]
  mapDomain_mul_opposite := isEmptyElim

end TauCeti.SplitTorus
