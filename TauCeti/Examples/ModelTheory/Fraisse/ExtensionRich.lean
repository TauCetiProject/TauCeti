/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.Fraisse.ExtensionRich

/-!
# Regression examples: extension-rich families of substructures

A family indexed by an empty type is never cofinal, since the finitely generated bottom
substructure lies in no member. The empty carrier is allowed: in the empty language, the family
whose one member is the whole empty structure is cofinal and extension rich, so the empty structure
is an extension pair with itself. Directed exhaustion needs a nonempty index type: on the empty
carrier the empty family is directed and covers every point, but it is not cofinal. The one-member
family of the whole structure is always cofinal, so for a countably generated structure its
extension richness is ultrahomogeneity.
-/

open FirstOrder Language Substructure

attribute [local instance] Language.emptyStructure

-- A family indexed by an empty type is never cofinal.
example {L : Language} {M : Type*} [L.Structure M] (U : Empty → L.Substructure M) :
    ¬ FGCofinal U :=
  fun h => (fgCofinal_iff.1 h ⊥ fg_bot).elim fun i _ => i.elim

-- On the empty carrier, the one-member family of the whole structure is cofinal and extension
-- rich, so the empty structure is an extension pair with itself.
example : Language.empty.IsExtensionPair Empty Empty :=
  isExtensionPair_of_extensionRich (U := fun _ : Unit => (⊤ : Language.empty.Substructure Empty))
    (fgCofinal_iff.2 fun _ _ => ⟨(), le_top⟩)
    (extensionRich_iff.2 fun _ _ T _ _ _ _ _ =>
      ⟨(), Substructure.inclusion (le_top : T ≤ ⊤), fun a => a.val.elim⟩)

-- Directed exhaustion needs a nonempty index type.
example : ∃ U : Empty → Language.empty.Substructure Empty,
    Directed (· ≤ ·) U ∧ (∀ x : Empty, ∃ i, x ∈ U i) ∧ ¬ FGCofinal U :=
  ⟨Empty.elim, fun i => i.elim, fun x => x.elim,
    fun h => (fgCofinal_iff.1 h ⊥ fg_bot).elim fun i _ => i.elim⟩

-- For a countably generated structure, the one-member family of the whole structure is extension
-- rich exactly when the structure is ultrahomogeneous.
example {L : Language} {M : Type*} [L.Structure M] (hCG : Structure.CG L M) :
    ExtensionRich (fun _ : Unit => (⊤ : L.Substructure M)) ↔ L.IsUltrahomogeneous M :=
  extensionRich_iff_isUltrahomogeneous (fgCofinal_iff.2 fun _ _ => ⟨(), le_top⟩) hCG
