/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Formal smoothness of stalks

A smooth scheme over a field has formally smooth stalks. For a smooth closed subscheme
this identifies the quotient of each ambient stalk by the defining ideal as formally smooth.
-/

public section

open CategoryTheory Opposite TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Stalks of a smooth scheme over a field are formally smooth over the field. -/
theorem formallySmooth_stalk_of_smooth [Smooth (X ↘ Spec (.of k))] (x : X) :
    Algebra.FormallySmooth k (X.presheaf.stalk x) := by
  obtain ⟨U₀, hU₀, hxU₀, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.affineOpens := ⟨U₀, hU₀⟩; let L := X.presheaf.stalk x
  let : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U.val)).hom.toAlgebra
  let : Algebra Γ(X, U) L := X.presheaf.algebra_section_stalk ⟨x, hxU₀⟩
  have := isScalarTower_base_section_stalk k X ⟨x, hxU₀⟩
  let q := (U.property.primeIdealOf ⟨x, hxU₀⟩).asIdeal
  have : IsLocalization.AtPrime L q := U.property.isLocalization_stalk ⟨x, hxU₀⟩
  have : Algebra.Smooth k Γ(X, U) := RingHom.smooth_algebraMap.mp
    (TauCeti.AlgebraicGeometry.smooth_baseRingToStructurePresheaf_app k U.property)
  exact
    have : Algebra.FormallyEtale Γ(X, U) L := .of_isLocalization q.primeCompl; .comp k Γ(X, U) L

/-- The stalk quotient defining a smooth closed subscheme is formally smooth. -/
theorem formallySmooth_stalkQuotient_of_smooth_subscheme
    {I : X.IdealSheafData} [Smooth (I.subschemeι ≫ X ↘ Spec (.of k))]
    {x : X} (hxI : x ∈ I.support) :
    Algebra.FormallySmooth k (X.presheaf.stalk x ⧸ I.stalkIdeal x) := by
  let : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
  have : Smooth (I.subscheme ↘ Spec (.of k)) := ‹Smooth (I.subschemeι ≫ X ↘ Spec (.of k))›
  obtain ⟨y, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  have := formallySmooth_stalk_of_smooth (k := k) y
  have hcomm (a : k) : I.stalkQuotientStalkIdealEquiv y
      (algebraMap k (X.presheaf.stalk (I.subschemeι y) ⧸ I.stalkIdeal (I.subschemeι y)) a) =
      algebraMap k (I.subscheme.presheaf.stalk y) a := by
    rw [IsScalarTower.algebraMap_apply k (X.presheaf.stalk (I.subschemeι y)),
      Ideal.Quotient.algebraMap_eq, I.stalkQuotientStalkIdealEquiv_mk,
      Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.algebraMap_stalk_eq_baseRingToStalk,
      Scheme.baseRingToStalk_apply, Scheme.baseRingToStalk_apply]
    let : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
    exact (ConcreteCategory.congr_hom (I.subschemeι.germ_stalkMap ⊤ y trivial)
      (Scheme.Modules.baseRingToGlobalSections k X a)).trans
      (congrArg (I.subscheme.presheaf.germ ⊤ y trivial)
        (Scheme.Hom.appTop_baseRingToGlobalSections (R := k) I.subschemeι a))
  exact .of_equiv (AlgEquiv.ofCommutes (I.stalkQuotientStalkIdealEquiv y) hcomm).symm

end AlgebraicGeometry.Scheme.IdealSheafData
