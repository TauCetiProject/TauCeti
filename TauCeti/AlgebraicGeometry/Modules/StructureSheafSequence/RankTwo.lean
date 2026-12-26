/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
public import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence.Basic
import TauCeti.AlgebraicGeometry.Modules.Clopen
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Reduced
import TauCeti.LinearAlgebra.Unimodular.Basis

/-!
# The structure-sheaf quotient of a double cover

For a finite double cover `f` of a finite reduced discrete scheme, the cokernel of
`𝒪 ⟶ f_*𝒪` gives a line at each point, even when the two sheets are conjugate.
The cover is automatically flat since the base is a disjoint union of spectra of fields.
Pushing the quotient forward along a morphism that preserves residue fields gives a sum
of skyscrapers. This describes the contribution of the nodes to the normalization sequence.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- Over a reduced one-point scheme, the structure-sheaf quotient of a finite
double cover is a free module of rank one. -/
theorem Hom.nonempty_cokernel_unitToPushforwardObjUnit_iso_unit_of_finrank_eq_two
    [Subsingleton Y] [IsReduced Y] (f : X ⟶ Y) [IsFinite f]
    (y : Y) (h : f.finrank y = 2) :
    Nonempty ((cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :
      Y.Modules) ≅ 𝟙_ Y.Modules) := by
  have : Nonempty Y := ⟨y⟩
  have : IrreducibleSpace Y := ⟨inferInstance⟩
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  let := (isField_of_isIntegral_of_subsingleton Y).toField
  let := f.appTop.hom.toAlgebra
  have hdim := (f.finrank_eq_finrank_of_free y).symm.trans h
  have := Module.finite_of_finrank_eq_succ hdim
  have := Module.nontrivial_of_finrank_eq_succ hdim
  let Q : Y.Modules := cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  have hQ : Module.finrank Γ(Y, ⊤) Γ(Q, ⊤) = 1 := by
    rw [(f.cokernelUnitToPushforwardSectionsEquiv (isAffineOpen_top Y)).finrank_eq]
    -- The preimage of the top open is definitionally top, with scalar action via f.appTop.
    exact Nat.add_right_cancel (m := 1)
      ((Module.Free.finrank_quotient_one_add_one (R := Γ(Y, ⊤)) (A := Γ(X, ⊤))).trans hdim)
  exact Q.nonempty_iso_unit_of_finrank_eq_one hQ

/-- The structure-sheaf quotient of a double cover of a finite reduced discrete scheme, pushed
forward along a morphism preserving residue fields, is a sum of residue-field skyscrapers. -/
theorem Hom.nonempty_pushforward_cokernel_unitToPushforwardObjUnit_iso_biproduct
    {S : Scheme.{u}} [Finite Y] [DiscreteTopology Y] [IsReduced Y]
    (f : X ⟶ Y) [IsFinite f] (h : ∀ y, f.finrank y = 2)
    (i : Y ⟶ S) (hi : ∀ y, IsIso (i.residueFieldMap y)) :
    Nonempty ((pushforward i).obj (cokernel
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) ≅
        ⨁ fun y : Y ↦ skyscraperResidueField (i y)) := by
  have : Flat f := f.flat_of_isLocallyConstant_finrank_fiber (IsLocallyConstant.of_discrete _)
  let U : Y → Y.Opens := fun y ↦ ⟨{y}, isOpen_discrete _⟩
  have hcover : ⨆ y, U y = ⊤ := by ext; simp [U]
  have hdisj : Pairwise (Function.onFun Disjoint U) :=
    fun _ _ hne ↦ TopologicalSpace.Opens.coe_disjoint.mp (Set.disjoint_singleton.mpr hne)
  let Q : Y.Modules := cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  refine ⟨(pushforward i).mapIso
    (TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverCoefficientIso U hcover hdisj Q) ≪≫
    (pushforward i).mapBiproduct _ ≪≫ biproduct.mapIso fun y ↦ Classical.choice ?_⟩
  let j := (U y).ι
  let p : (U y).toScheme := ⟨y, rfl⟩
  have : Subsingleton (U y) := inferInstanceAs (Subsingleton ({y} : Set Y))
  let e := (IsPullback.of_hasPullback f j).pullbackCokernelUnitToPushforwardIso
  obtain ⟨a⟩ := Hom.nonempty_cokernel_unitToPushforwardObjUnit_iso_unit_of_finrank_eq_two
    (pullback.snd f j) p ((Hom.finrank_pullback_snd f j p).trans (h _))
  have : IsIso ((j ≫ i).residueFieldMap p) := by
    rw [Scheme.residueFieldMap_comp j i p]
    exact IsIso.comp_isIso' (hi _) (j.isIso_residueFieldMap_of_surjectiveOnStalks p)
  obtain ⟨b⟩ := (j ≫ i).nonempty_pushforward_unit_iso_skyscraperResidueField_of_subsingleton p
  rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] at b
  -- `𝟙_` is the unit sheaf by definition. This identifies the target of `a` with the source of `b`,
  -- and the ends of `e`, stated with `𝟙_`, with the cokernels in `Q` and in the source of `a`.
  exact ⟨(pushforwardComp j i).app _ ≪≫
    (pushforward (j ≫ i)).mapIso ((restrictFunctorIsoPullback j).app Q ≪≫ e ≪≫ a) ≪≫ b⟩

end AlgebraicGeometry.Scheme
