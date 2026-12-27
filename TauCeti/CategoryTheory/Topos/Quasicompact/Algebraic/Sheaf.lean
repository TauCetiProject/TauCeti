/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Topos.Quasicompact.Algebraic
public import TauCeti.CategoryTheory.Topos.Quasicompact.Sheaf

/-!
# Quasiseparated sheaves in an algebraic topos

In an algebraic topos of sheaves of sets, quasiseparatedness can be tested on a cover by
quasicompact quasiseparated sheaves. The criterion without the assumption that the topos is
algebraic is `TauCeti.Topos.isQuasiseparated_of_cover`.

## Main results

* `TauCeti.Topos.isQuasiseparated_iff_of_cover`: in an algebraic topos of sheaves, let `G i ⟶ F` be
  an effective epimorphic family with quasicompact quasiseparated sources. Then `F` is
  quasiseparated if and only if all the fibre products `G i ×_F G j` are quasicompact.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *Théorie des topos et cohomologie étale des schémas*
  (SGA 4), Exposé VI, Corollaire 1.17 and Définition 2.3.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.Topos

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- In an algebraic topos of sheaves, let `π i : G i ⟶ F` be an effective epimorphic family with
quasicompact quasiseparated sources. Then `F` is quasiseparated if and only if all the fibre
products `G i ×_F G j` are quasicompact. -/
theorem isQuasiseparated_iff_of_cover (hJ : IsAlgebraic (Sheaf J (Type w)))
    {F : Sheaf J (Type w)} {ι : Type*} {G : ι → Sheaf J (Type w)}
    (π : (i : ι) → G i ⟶ F) [EffectiveEpiFamily G π] (hc : ∀ i, IsQuasicompact (G i))
    (hs : ∀ i, IsQuasiseparated (G i)) :
    IsQuasiseparated F ↔ ∀ i j, IsQuasicompact (pullback (π i) (π j)) :=
  ⟨fun hF i j ↦ (isQuasiseparated_iff F).1 hF (π i) (π j) _ _ (.of_hasPullback _ _) (hc i) (hc j),
    isQuasiseparated_of_cover (fun X ↦
      let ⟨_, U, p, hU, hp⟩ := hJ.exists_isQuasicompact_isQuasiseparated_cover X
      ⟨_, U, p, fun k ↦ (hU k).1, hp⟩) π hs⟩

end TauCeti.Topos
