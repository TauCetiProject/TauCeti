/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.OrderOfVanishing.DVR
public import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
public import TauCeti.FieldTheory.FunctionField.TameKernel.Basic
public import TauCeti.FieldTheory.FunctionField.TameKernel.DiscreteValuationRing
import TauCeti.RingTheory.OrderOfVanishing.Basic

/-!
# Codimension-one tame symbols on an integral scheme

Let `X` be an integral scheme and `x` a point whose local ring is a discrete valuation ring, for
instance a codimension-one point of a regular scheme. The tame symbol of the local ring is a
homomorphism `X.tameHom x : K₂ᴹ(K(X)) → κ(x)ˣ`, written additively. When all codimension-one local
rings are discrete valuation rings, the **tame kernel** `X.tameKernel` is the subgroup of the
classes killed by these homomorphisms at every codimension-one point.

For a curve over a field these are the tame symbols at the places of its function field, and the
tame kernel of a proper curve is that of its function field
(`AlgebraicGeometry.Scheme.tameKernel_eq_tameKernel_functionField`). The definitions apply as well
to schemes which are not over a field, such as regular models of a curve over a Dedekind domain,
where the codimension-one points include the generic points of the components of the closed fibres.

## Main definitions

* `AlgebraicGeometry.Scheme.tameHom X x`: the tame symbol at `x` on `K₂ᴹ(K(X))`.
* `AlgebraicGeometry.Scheme.tameKernel X`: the classes with trivial tame symbol at every
  codimension-one point.

## Main results

* `AlgebraicGeometry.Scheme.tameHom_toK2_eq_zero_of_forall_ord_eq_zero`: the class of a symbol
  candidate whose functions have order zero at `x` is killed by the tame symbol at `x`.
* `AlgebraicGeometry.Scheme.Hom.tameHom_functionFieldMap`: tame symbols are local.
* `AlgebraicGeometry.Scheme.tameHom_eq_zero_iff_toPlace`: comparison with the place at `x`.

## References

* C. Weibel, *The K-book*, Lemma III.6.3 and Section V.9.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry TauCeti.SymbolCandidate

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

section TameHom

variable (X : Scheme.{u}) [IsIntegral X]

/-- The **tame symbol at a point `x`** whose local ring is a discrete valuation ring, as a
homomorphism from `K₂ᴹ(K(X))` to the units of the residue field of `x`, written additively. -/
def tameHom (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    MilnorK.degree X.functionField 2 →+ Additive (X.residueField x)ˣ :=
  TauCeti.IsDiscreteValuationRing.tameHom (X.presheaf.stalk x) X.functionField

/-- The tame symbol at `x` is the tame symbol of the local ring at `x`. The residue field of `x` is
by definition that of the local ring, which is how the two sides have the same type. -/
theorem tameHom_def (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    X.tameHom x =
      TauCeti.IsDiscreteValuationRing.tameHom (X.presheaf.stalk x) X.functionField :=
  (rfl)

variable {X} {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]

/-- The tame symbol at `{f, g}` is the residue at `x` of the tame unit of `f` and `g`. -/
theorem tameHom_toK2_single_of_algebraMap_eq {f g : X.functionFieldˣ} {a : (X.presheaf.stalk x)ˣ}
    (h : algebraMap (X.presheaf.stalk x) X.functionField a =
      ((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation
        X.functionField).tameUnit f g) (n : ℤ) :
    X.tameHom x (toK2 (Finsupp.single (f, g) n)) =
      n • Additive.ofMul (Units.map ((X.residue x).hom : _ →* X.residueField x) a) := by
  rw [tameHom_def]
  -- `X.residue x` is by definition the residue map of the local ring at `x`.
  exact TauCeti.IsDiscreteValuationRing.tameHom_toK2_single_of_algebraMap_eq h n

/-- **A class is killed by the tame symbol at `x` exactly when it is killed by the tame symbol at
the place of the function field attached to `x`.** -/
theorem tameHom_eq_zero_iff_toPlace (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (c : MilnorK.degree X.functionField 2) :
    X.tameHom x c = 0 ↔ (X.toPlace (k := k) x).tameHom c = 0 := by
  rw [tameHom_def]
  -- The residue field of `x` is by definition that of the local ring at `x`.
  refine (TauCeti.IsDiscreteValuationRing.tameHom_eq_zero_iff_tameSymbolHom c).trans ?_
  rw [Place.tameHom_eq_zero_iff_tameSymbolHom, toPlace_valuation]

/-- **The tame symbol at `x` kills the class of a symbol candidate all of whose functions have
order zero at `x`.** -/
theorem tameHom_toK2_eq_zero_of_forall_ord_eq_zero [IsLocallyNoetherian X]
    {α : SymbolCandidate X.functionField}
    (h : ∀ fg ∈ α.support, X.ord (fg.1 : X.functionField) x = 0 ∧
      X.ord (fg.2 : X.functionField) x = 0) : X.tameHom x (toK2 α) = 0 := by
  rw [tameHom_def]
  -- The residue field of `x` is by definition that of the local ring at `x`.
  exact TauCeti.IsDiscreteValuationRing.tameHom_toK2_eq_zero_of_forall_ord_eq_zero fun fg hfg ↦ by
    simpa only [ord_valuation_maximalIdeal_stalk] using h fg hfg

/-- **Tame symbols are local.** Let `f : W ⟶ X` be a dominant morphism of integral schemes
inducing an isomorphism of local rings at `w`, where these are discrete valuation rings. Then the
tame symbol at `w` of the pullback of a class is the image of its tame symbol at `f w` under the map
of residue fields. -/
theorem Hom.tameHom_functionFieldMap {W : Scheme.{u}} [IsIntegral W] (f : W ⟶ X) [IsDominant f]
    (w : W) [IsIso (f.stalkMap w)]
    [IsDiscreteValuationRing (W.presheaf.stalk w)]
    [IsDiscreteValuationRing (X.presheaf.stalk (f w))]
    (c : MilnorK.degree X.functionField 2) :
    W.tameHom w (MilnorK.degreeMap f.functionFieldMap.hom 2 c) =
      (Units.map ((f.residueFieldMap w).hom : _ →* W.residueField w)).toAdditive
        (X.tameHom (f w) c) := by
  have h := TauCeti.IsDiscreteValuationRing.tameHom_degreeMap (f.stalkMap w).hom
    f.functionFieldMap.hom (f.functionFieldMap_algebraMap_stalk w) (e := 1) (fun g ↦ by
      have hg := TauCeti.Ring.ordFrac_map_of_ringEquiv
        (asIso (f.stalkMap w)).commRingCatIsoToRingEquiv f.functionFieldMap.hom
        (f.functionFieldMap_algebraMap_stalk w) g
      rw [Ring.ordFrac_eq_valuation_inv, Ring.ordFrac_eq_valuation_inv, inv_inj] at hg
      rw [Valuation.ord_def, Valuation.ord_def, hg, one_mul]) c
  rw [one_zsmul] at h
  rw [tameHom_def, tameHom_def]
  -- `f.residueFieldMap w` is by definition the map of residue fields induced by `f.stalkMap w`.
  exact h

/-- For a dominant morphism `f : W ⟶ X` inducing an isomorphism of local rings at `w`, a class is
killed by the tame symbol at `f w` exactly when its pullback is killed by the tame symbol at `w`. -/
theorem Hom.tameHom_functionFieldMap_eq_zero_iff {W : Scheme.{u}} [IsIntegral W]
    (f : W ⟶ X) [IsDominant f] (w : W) [IsIso (f.stalkMap w)]
    [IsDiscreteValuationRing (W.presheaf.stalk w)]
    [IsDiscreteValuationRing (X.presheaf.stalk (f w))]
    {c : MilnorK.degree X.functionField 2} :
    W.tameHom w (MilnorK.degreeMap f.functionFieldMap.hom 2 c) = 0 ↔ X.tameHom (f w) c = 0 := by
  have hinj := Units.map_injective (f := MonoidHom.ofClass (f.residueFieldMap w).hom)
    (f.residueFieldMap w).hom.injective
  rw [f.tameHom_functionFieldMap]
  simpa using (map_eq_one_iff _ hinj).trans toMul_eq_one

end TameHom

section TameKernel

variable (X : Scheme.{u}) [IsIntegral X]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

/-- The **tame kernel** of an integral scheme whose codimension-one local rings are discrete
valuation rings: the subgroup of the classes in `K₂ᴹ(K(X))` whose tame symbol is trivial at every
codimension-one point. -/
def tameKernel : AddSubgroup (MilnorK.degree X.functionField 2) :=
  ⨅ x : CodimensionOnePoint X, (X.tameHom (x : X)).ker

variable {X}

/-- A class lies in the tame kernel exactly when its tame symbol at every codimension-one point is
trivial. -/
theorem mem_tameKernel_iff {c : MilnorK.degree X.functionField 2} :
    c ∈ X.tameKernel ↔ ∀ x : CodimensionOnePoint X, X.tameHom (x : X) c = 0 := by
  simp [tameKernel, AddSubgroup.mem_iInf]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- The tame kernel of the function field of a scheme over a field lies in the tame kernel of the
scheme: the codimension-one points give places of the function field. -/
theorem tameKernel_functionField_le_tameKernel :
    TauCeti.tameKernel k X.functionField ≤ X.tameKernel := fun _ hc ↦
  mem_tameKernel_iff.2 fun _ ↦
    (tameHom_eq_zero_iff_toPlace k _).2 (TauCeti.mem_tameKernel_iff.1 hc _)

/-- **The tame kernel of a curve is that of its function field**, when the curve satisfies the
existence part of the valuative criterion, for instance when it is proper: every place of the
function field is then attached to a codimension-one point. -/
theorem tameKernel_eq_tameKernel_functionField
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (hdim : ∀ x : X, Order.coheight x ≤ 1) :
    X.tameKernel = TauCeti.tameKernel k X.functionField := by
  refine le_antisymm (fun c hc ↦ TauCeti.mem_tameKernel_iff.2 fun P ↦ ?_)
    (tameKernel_functionField_le_tameKernel k)
  obtain ⟨x, rfl⟩ := CodimensionOnePoint.toPlace_surjective hex hdim P
  exact (tameHom_eq_zero_iff_toPlace k c).1 (mem_tameKernel_iff.1 hc x)

end TameKernel

end

end AlgebraicGeometry.Scheme
