/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying.Torsor
import TauCeti.Analysis.Complex.RootsOfUnity.Circle
public import TauCeti.Topology.Covering.Torsor

/-!
# The power covering in the classifying stack on the circle

On the site of opens of the circle, let `G` be the sheaf of locally constant functions
with values in the group of `n`-th roots of unity. The global fibre of the classifying
stack `[pt/G]` contains the torsor of sections of the power covering. For `n > 1` this
object is not isomorphic to the trivial object, although the base is connected.
In particular `n = 2` gives the double cover with deck involution `z ↦ -z`.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat CategoryTheory.Limits
open TauCeti.Stack

namespace TauCeti.Examples.Circle

open _root_.Circle

/-- The global fibre contains an object corresponding to the power covering,
distinct up to isomorphism from the image of the point. -/
theorem exists_nontrivial_powerCover (n : ℕ) [Fact (1 < n)] :
    let J := Opens.grothendieckTopology Circle
    let G := locallyConstantGrpSheaf (TopCat.of Circle) (powMonoidHom (α := Circle) n).ker
    ∃ A : (classifying J G).obj (.mk (op ⊤)),
      Nonempty (((classifying.toTorsor J G).app (.mk (op ⊤))).toFunctor.obj A ≅
        (isQuotientCoveringMap_npow n).sectionTorsor.restrict (J.over ⊤) (Over.forget ⊤)) ∧
      ¬ Nonempty (classifying.trivial J G ⊤ ≅ A) := by
  intro J G
  let hp := isQuotientCoveringMap_npow n
  have : Nontrivial (powMonoidHom (α := Circle) n).ker := by
    exact Function.Injective.nontrivial
      (f := fun j : ZMod n ↦ (⟨ZMod.toCircle j, ZMod.toCircle_pow_eq_one j⟩ :
        (powMonoidHom (α := Circle) n).ker))
      (fun _ _ h ↦ ZMod.injective_toCircle (congrArg Subtype.val h))
  exact classifying.exists_not_iso_trivial_of_mk_ne_one J G isTerminalTop
    hp.sectionTorsor hp.mk_sectionTorsor_ne_one

end TauCeti.Examples.Circle
