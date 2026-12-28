/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Homogeneous
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Characteristic
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical

/-!
# Proper homogeneous schemes of connected solvable groups

A smooth connected solvable affine group over an algebraically closed field has no proper
homogeneous reduced scheme other than the point. We express this as an isomorphism criterion
for the structure morphism of the given scheme, rather than only a statement about its
rational points or the defining ideal of its stabilizer. No smoothness of the stabilizer is
needed.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  [ModObj ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k)))
    (X.asOver (Spec (CommRingCat.of k)))]
  [IsReduced X]
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X.asOver (Spec (CommRingCat.of k)))
  (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      X.asOver (Spec (CommRingCat.of k)),
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k)), g • x = y)

include x htrans

/-- A reduced homogeneous scheme for a smooth connected solvable affine group is proper
exactly when its structure morphism is an isomorphism. The hypothesis on the solvable radical
says that the whole group is smooth, geometrically connected and geometrically solvable. -/
theorem isProper_iff_isIso_of_solvableRadicalDefiningIdeal_eq_bot
    (hG : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G = ⊥) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      IsIso (X ↘ Spec (CommRingCat.of k)) := by
  obtain ⟨-, hsmooth, -⟩ :=
    (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_eq_bot_iff G).mp hG
  let : IsReduced G := isReduced_of_smooth k G
  constructor
  · intro hproper
    have : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k)) := inferInstance
    obtain ⟨B, hB, hIB⟩ :=
      (isProper_iff_exists_le_isBorelOverAlgClosed_stabilizerHopfIdeal G x htrans).mp hproper
    have hstab : stabilizerHopfIdeal G.obj x = ⊥ :=
      le_bot_iff.mp (hB.eq_bot_of_solvableRadicalDefiningIdeal_eq_bot hG ▸ hIB)
    let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
    exact _root_.CommHopfAlgCat.isIso_hom_of_stabilizerHopfIdeal_eq_bot G.obj x htrans hstab
  · intro h
    infer_instance

end TauCeti.SchemeAction
