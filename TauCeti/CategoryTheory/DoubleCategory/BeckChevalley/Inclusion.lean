/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.BeckChevalley.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.UnitPure

/-!
# Inclusions are the monomorphisms under the Beck–Chevalley condition

In a unit-pure pseudo double category every inclusion is a monomorphism of the tight category
(`TauCeti.mono_of_isInclusion`). Under the internal Beck–Chevalley condition the converse holds for
every tight arrow with a companion and a conjoint (`TauCeti.HasBeckChevalley.isInclusion_of_mono`).
Consequently, in a unit-pure equipment satisfying the internal Beck–Chevalley condition the
inclusions are exactly the monomorphisms (`TauCeti.isInclusion_iff_mono`).

A unit-pure pseudo double category with strong tabulators satisfies the condition
(`TauCeti.hasBeckChevalley_of_hasStrongTabulators`, in
`TauCeti.CategoryTheory.DoubleCategory.BeckChevalley.Tabulator`), so this applies to every unit-pure
equipment with strong tabulators, which is the case treated in the references.

## Main declarations

* `TauCeti.isInclusion_iff_mono`: in a unit-pure equipment satisfying the internal Beck–Chevalley
  condition, the inclusions are the monomorphisms.

## References

* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Lemma 4.6.
* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428v3](https://arxiv.org/abs/2310.19428v3)), Lemma 4.1.4 and Corollary 4.1.5
  (arXiv numbering).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
variable [(PseudoDoubleCategory.unit D).Full] [IsEquipment D] [HasBeckChevalley D]

/-- In a unit-pure equipment satisfying the internal Beck–Chevalley condition, for instance one
with strong tabulators, the inclusions are exactly the monomorphisms of the tight category. -/
@[simp]
theorem isInclusion_iff_mono {a b : D} (f : a ⟶ b) : IsInclusion f ↔ Mono f :=
  ⟨fun _ => inferInstance,
    fun _ => HasBeckChevalley.isInclusion_of_mono (Companion.choose f) (Conjoint.choose f)⟩

end TauCeti
