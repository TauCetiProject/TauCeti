/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.EssFiniteType
public import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.Pi

/-!
# Finiteness of relative normalization over Nagata schemes

For a reduced source, a section is determined by its values at a dense set of points. If only
finitely many points of the set lie over each affine open of the target, and the corresponding
residue field extensions are finitely generated, we can therefore bound the integral closure on each
affine open by a finite product of integral closures in fields. Over a Nagata ring these are finite,
by `TauCeti.Ring.IsNagata.finite_integralClosure` (Stacks, Tag 03GH). We adapt its product argument,
using evaluations of sections in place of projections to minimal-prime quotients.

This applies in particular to normalization in the disjoint union of the spectra of the
generic residue fields. The base need not be reduced or irreducible. It also applies to a reduced
source of finite type over the target.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isFinite_fromNormalization_of_isNagata`: the criterion for a dense
  set of points of the source.
* `AlgebraicGeometry.Scheme.Hom.isFinite_fromNormalization_of_isNagata_of_locallyOfFiniteType`:
  normalization in a reduced scheme of finite type over a scheme with Nagata affine coordinate rings
  is finite.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- Over a scheme with Nagata affine coordinate rings, normalization in a reduced scheme is
finite if a dense set of source points, finite over each affine open of the target, has finitely
generated residue field extensions. No finite type hypothesis on the morphism itself is
required. -/
theorem isFinite_fromNormalization_of_isNagata (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [IsReduced X] (hY : ∀ U : Y.Opens, IsAffineOpen U → TauCeti.Ring.IsNagata Γ(Y, U))
    {s : Set X} (hs : ∀ U : Y.Opens, IsAffineOpen U → (s ∩ (f ⁻¹ᵁ U : Set X)).Finite)
    (hd : Dense s)
    (hf : ∀ x ∈ s, (f.residueFieldMap x).hom.EssFiniteType) : IsFinite f.fromNormalization := by
  refine f.isFinite_fromNormalization_iff.mpr fun U hU ↦ ?_
  have := hY U hU
  let := (f.app U).hom.toAlgebra
  let t := s ∩ (f ⁻¹ᵁ U : Set X)
  have : Finite t := (hs U hU).to_subtype
  let K (x : t) : Type u := X.residueField x
  let (x : t) : Algebra Γ(Y, U) (K x) :=
    (Y.evaluation U (f x) x.property.2 ≫ f.residueFieldMap x).hom.toAlgebra
  have (x : t) : Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) (K x)) := by
    have : Algebra.EssFiniteType Γ(Y, U) (K x) := by
      rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra,
        CommRingCat.hom_comp]
      exact (hU.essFiniteType_evaluation x.property.2).comp (hf x x.property.1)
    exact TauCeti.Ring.IsNagata.finite_integralClosure _
  let g : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] ∀ x : t, K x := AlgHom.pi fun x ↦
    { (X.evaluation _ x x.property.2).hom with
      commutes' := fun r ↦ (Scheme.evaluation_naturality_apply f x x.property.2 r).symm }
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun a ha ↦
    X.eq_zero_of_evaluation_eq_zero_on_dense a hd fun x hx hxU ↦ congrFun ha ⟨x, hx, hxU⟩
  have : Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) (∀ x, K x)) :=
    .equiv (TauCeti.integralClosurePiAlgEquiv Γ(Y, U) K).symm.toLinearEquiv
  exact .of_injective g.mapIntegralClosure.toLinearMap (AlgHom.mapIntegralClosure_injective hg)

/-- Over a scheme with Nagata affine coordinate rings, normalization in a reduced scheme of finite
type over it is finite. -/
theorem isFinite_fromNormalization_of_isNagata_of_locallyOfFiniteType (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] [LocallyOfFiniteType f] [IsReduced X]
    (hY : ∀ U : Y.Opens, IsAffineOpen U → TauCeti.Ring.IsNagata Γ(Y, U)) :
    IsFinite f.fromNormalization := by
  have : IsLocallyNoetherian Y := ⟨fun U ↦ (hY U U.property).toIsNoetherian⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  -- apply the criterion to the generic points of the source
  refine f.isFinite_fromNormalization_of_isNagata hY (s := genericPoints X) (fun U hU ↦ ?_)
    (dense_iff_closure_eq.mpr genericPoints.closure) fun x _ ↦ f.essFiniteType_residueFieldMap x
  -- the generic points in the quasi-compact open `f ⁻¹ᵁ U` are finite in number
  refine ((Scheme.locallyFinite_closure_genericPoints.finite_nonempty_inter_compact
    (f.isCompact_preimage hU.isCompact)).image Subtype.val).subset ?_
  exact fun x hx ↦ ⟨⟨x, hx.1⟩, ⟨x, subset_closure rfl, hx.2⟩, rfl⟩

end AlgebraicGeometry.Scheme.Hom
