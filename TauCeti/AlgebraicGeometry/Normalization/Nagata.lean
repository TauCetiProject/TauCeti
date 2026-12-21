/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.EssFiniteType
public import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.Pi

/-!
# Finiteness of relative normalization over Nagata schemes

For a reduced source, a section is determined by its values at a dense set of points. If the
set is finite and the corresponding residue field extensions are finitely generated, we can
therefore bound the integral closure on each affine open by a finite product of integral
closures in fields. Over a Nagata ring these are finite, by
`TauCeti.Ring.IsNagata.finite_integralClosure` (Stacks, Tag 03GH). We adapt its product
argument, using evaluations of sections in place of projections to minimal-prime quotients.

This applies in particular to normalization in the disjoint union of the spectra of the
generic residue fields. The base need not be reduced or irreducible.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- Over a scheme with Nagata affine coordinate rings, normalization in a reduced scheme is
finite if a finite dense set of source points has finitely generated residue field extensions.
No finite type hypothesis on the morphism itself is required. -/
theorem isFinite_fromNormalization_of_isNagata (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [IsReduced X] (hY : ∀ U : Y.affineOpens, TauCeti.Ring.IsNagata Γ(Y, U))
    {s : Set X} (hs : s.Finite) (hd : Dense s)
    (hf : ∀ x ∈ s, (f.residueFieldMap x).hom.EssFiniteType) : IsFinite f.fromNormalization := by
  refine f.isFinite_fromNormalization_iff.mpr fun U hU ↦ ?_
  have : TauCeti.Ring.IsNagata Γ(Y, U) := hY ⟨U, hU⟩
  let := (f.app U).hom.toAlgebra
  let t := s ∩ (f ⁻¹ᵁ U : Set X)
  have : Finite t := (hs.inter_of_left _).to_subtype
  let K (x : t) : Type u := X.residueField x
  let (x : t) : Algebra Γ(Y, U) (K x) :=
    (Y.evaluation U (f x) x.property.2 ≫ f.residueFieldMap x).hom.toAlgebra
  -- Each evaluation on the base is a localization followed by the residue quotient.
  have heval (y : U) : (Y.evaluation U y y.property).hom.EssFiniteType := by
    rw [← Y.germ_residue, CommRingCat.hom_comp]
    refine .comp ?_ (RingHom.FiniteType.of_surjective _ (Y.residue_surjective _)).essFiniteType
    have := hU.isLocalization_stalk y
    rw [← TopCat.Presheaf.stalk_open_algebraMap, RingHom.essFiniteType_algebraMap]
    exact .of_isLocalization _ (hU.primeIdealOf y).asIdeal.primeCompl
  have (x : t) : Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) (K x)) := by
    have : Algebra.EssFiniteType Γ(Y, U) (K x) := by
      rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra,
        CommRingCat.hom_comp]
      exact (heval ⟨f x, x.property.2⟩).comp (hf x x.property.1)
    exact TauCeti.Ring.IsNagata.finite_integralClosure _
  let g : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] ∀ x : t, K x := AlgHom.pi fun x ↦
    { (X.evaluation _ x x.property.2).hom with
      commutes' := fun r ↦ (Scheme.evaluation_naturality_apply f x x.property.2 r).symm }
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun a ha ↦ eq_zero_of_basicOpen_eq_bot a ?_
    refine eq_bot_iff.mpr fun y hy ↦ ?_
    obtain ⟨x, hx, hxs⟩ := hd.inter_open_nonempty _ (X.basicOpen a).isOpen ⟨y, hy⟩
    have hxU := X.basicOpen_le a hx
    exact ((X.evaluation_eq_zero_iff_notMem_basicOpen x hxU a).mp
      (congrFun ha ⟨x, hxs, hxU⟩) hx).elim
  have : Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) (∀ x, K x)) :=
    .equiv (TauCeti.integralClosurePiAlgEquiv Γ(Y, U) K).symm.toLinearEquiv
  exact .of_injective g.mapIntegralClosure.toLinearMap (AlgHom.mapIntegralClosure_injective hg)

end AlgebraicGeometry.Scheme.Hom
