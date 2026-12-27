/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Character.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Cocycle.SingleMorphism
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Descent of a kernel character

For a flat, surjective and quasi-compact group-scheme homomorphism, a kernel character
provides descent data on the trivial bundle. When all global functions on the source
come from the base, the descended line bundle detects triviality of the character.
This is the direction of the dual isogeny theorem used in biduality; see Milne,
*Abelian Varieties*, I, Theorem 9.1.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Pseudofunctor
  Scheme.Modules TauCeti.GroupScheme

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

open Descent Pseudofunctor.LocallyDiscreteOpToCat

universe u

variable {S : Scheme.{u}}

/-- Suppose `g` is flat, surjective and quasi-compact and every global function on `G`
comes from the base. For each character `χ` of `ker g` there is a line bundle on `H` with
trivial pullback, whose triviality implies `χ = 0`. -/
theorem exists_lineBundle_of_kernelCharacter {G H : Grp (Over S)} (g : G ⟶ H)
    (χ : Limits.kernel g ⟶ Gm S) [Flat g.hom.hom.left] [Surjective g.hom.hom.left]
    [QuasiCompact g.hom.hom.left] (hΓ : Function.Surjective G.X.hom.appTop) :
    ∃ L : InvertibleSheaf H.X.left,
      LineBundleClass.pullback g.hom.hom.left (LineBundleClass.mk L) = 1 ∧
        (LineBundleClass.mk L = 1 → χ = 0) := by
  let c := kernelCharacterCocycle g χ
  let d := fun _ : Unit ↦ g.hom.hom.left
  obtain ⟨M, hM, ⟨e⟩⟩ := c.exists_isInvertible_iso_twist
    g.hom.hom.left.ofArrows_mem_fpqcTopology
  let L : InvertibleSheaf H.X.left := ⟨M.obj, hM⟩
  refine ⟨L, ?_, fun h ↦ ?_⟩
  · rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    have i : (pullback g.hom.hom.left).obj M.obj ≅
        (pullback g.hom.hom.left).obj (𝟙_ H.X.left.Modules) :=
      qcohPullbackIsoOfToDescentDataIso e ()
    exact ⟨i ≪≫ pullbackObjUnitIso _⟩
  · obtain ⟨i⟩ := LineBundleClass.mk_eq_one_iff.mp h
    let j : M ≅ 𝟙_ (QuasicoherentSheaf H.X.left) := ObjectProperty.isoMk _ i
    have hΓ' : Function.Surjective (g.hom.hom.left ≫ H.X.hom).appTop := by
      rw [g.hom.hom.w]
      exact hΓ
    apply kernelCharacter_eq_zero_of_cocycle_val_eq_one g χ
    intro Z a b hab
    exact c.val_eq_one_of_iso_twist H.X.hom hΓ'
      (e.symm ≪≫ (qcohPseudofunctor.toDescentData d).mapIso j) a b hab

end TauCeti.GroupScheme
