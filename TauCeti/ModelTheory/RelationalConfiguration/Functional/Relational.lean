/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.Functional.Coding
public import TauCeti.ModelTheory.RelationalConfiguration.LanguageMap

/-!
# Functional configurations of a relational language

For a relational language, forgetting the empty function table is a homeomorphism
(`TauCeti.FunctionalConfiguration.relHomeomorph`). The graph code then transports the
relational part along the canonical language equivalence `FirstOrder.Language.graphLanguageEquiv`
(`TauCeti.FunctionalConfiguration.graphCode_eq_onConfiguration`). Thus the graph-code image
of a relational class, viewed in the functional coding space, is its image under ordinary
language renaming.
-/

public section

open FirstOrder FirstOrder.Language Set

namespace TauCeti.FunctionalConfiguration

variable {L : Language} [L.IsRelational] {V : Type*}

/-- For a relational language, projecting to the relational part is a homeomorphism whose inverse
adjoins the empty function table. -/
def relHomeomorph [TopologicalSpace V] : FunctionalConfiguration L V ≃ₜ
    RelationalConfiguration L V where
  toFun := rel
  invFun := mk isEmptyElim
  left_inv F := rel_injective (rel_mk _ F.rel)
  right_inv := rel_mk _
  continuous_toFun := continuous_rel
  continuous_invFun := continuous_mk continuous_const continuous_id

/-- The homeomorphism forgetting the empty table reads the relational part. -/
@[simp]
theorem relHomeomorph_apply [TopologicalSpace V] (F : FunctionalConfiguration L V) :
    relHomeomorph F = F.rel :=
  (rfl)

/-- The inverse homeomorphism adjoins the empty function table. -/
@[simp]
theorem relHomeomorph_symm_apply [TopologicalSpace V] (c : RelationalConfiguration L V) :
    relHomeomorph.symm c = mk isEmptyElim c :=
  (rfl)

/-- For a relational language, graph coding transports the relational part along the canonical
equivalence with the graph language. -/
theorem graphCode_eq_onConfiguration (F : FunctionalConfiguration L V) :
    graphCode F = L.graphLanguageEquiv.onConfiguration F.rel := by
  refine RelationalConfiguration.ext fun a => ?_
  induction a using RelationalConfiguration.Atom.induction_atom with
  | h R v =>
    cases R with
    | base R => simp
    | graph f => exact isEmptyElim f

/-- Graph coding a class with empty function tables gives the class obtained by renaming its
relation symbols as base symbols. -/
theorem image_graphCode_preimage_rel (K : Set (RelationalConfiguration L V)) :
    graphCode '' (rel ⁻¹' K) = L.graphLanguageEquiv.onConfiguration '' K := by
  have h : graphCode (L := L) (V := V) = L.graphLanguageEquiv.onConfiguration ∘ rel :=
    funext graphCode_eq_onConfiguration
  rw [h, Set.image_comp, Set.image_preimage_eq _ rel_surjective]

end TauCeti.FunctionalConfiguration
