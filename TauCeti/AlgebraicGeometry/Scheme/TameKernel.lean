/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.OrderOfVanishing.DVR
public import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
public import TauCeti.FieldTheory.FunctionField.TameKernel.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.FieldTheory.FunctionField.TameKernel.DiscreteValuationRing
public import TauCeti.GroupTheory.Torsion.DivisionHull
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Center
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.AlgebraicGeometry.ValuativeCriterion
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import TauCeti.RingTheory.OrderOfVanishing.Basic
import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.Reciprocity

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
* `AlgebraicGeometry.Scheme.finite_setOf_tameHom_ne_zero`: a class has a nontrivial tame symbol at
  finitely many codimension-one points of a Noetherian scheme.
* `AlgebraicGeometry.Scheme.mem_divisionHull_tameKernel_iff`: the division hull of the tame kernel
  consists of the classes whose tame symbols have finite order.
* `AlgebraicGeometry.Scheme.exists_coe_toMul_tameHom_eq_residue_stalkSpecializes` and
  `AlgebraicGeometry.Scheme.Hom.isIntegralElem_coe_toMul_tameHom_genericPoint`: consequences of tame
  reciprocity for a class whose other tame symbols have finite order. Its tame symbol along a
  regular curve has no poles on the curve, so it is algebraic over the residue field of the
  base when the curve is contracted by a universally closed morphism.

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

section Reciprocity

open IsLocalRing
open scoped WithZero

/-- **Tame symbols without poles at a point of codimension two.** Let `X` be a normal
locally Noetherian integral scheme, `w` a point of codimension one and `z` a specialization of `w`
of codimension at most two at which the closure of `w` is regular of dimension one: the local ring
of the closure of `w` at `z`, the quotient of `𝒪_{X,z}` by the prime of `w`, given here as the
target of a surjection `ψ`, is a discrete valuation ring. If the tame symbols of a class at the
other points of codimension one through `z` have finite order, then its tame symbol at `w` is the
residue of a germ at `z`. This is tame reciprocity in the two-dimensional ring `𝒪_{X,z}`. -/
theorem exists_coe_toMul_tameHom_eq_residue_stalkSpecializes [IsLocallyNoetherian X]
    [IsNormalScheme X] {w z : X} (h : w ⤳ z) (hw : Order.coheight w = 1)
    (hz : Order.coheight z ≤ 2) [IsDiscreteValuationRing (X.presheaf.stalk w)]
    {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {ψ : X.presheaf.stalk z →+* B} (hψ : Function.Surjective ψ)
    (hker : RingHom.ker ψ =
      (maximalIdeal (X.presheaf.stalk w)).comap (X.presheaf.stalkSpecializes h).hom)
    (c : MilnorK.degree X.functionField 2)
    (hc : ∀ (y : X) [IsDiscreteValuationRing (X.presheaf.stalk y)],
      Order.coheight y = 1 → y ⤳ z → y ≠ w → IsOfFinAddOrder (X.tameHom y c)) :
    ∃ a : X.presheaf.stalk z, ((X.tameHom w c).toMul : X.residueField w) =
      X.residue w (X.presheaf.stalkSpecializes h a) := by
  have : Ring.KrullDimLE 2 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz
  let p (q : {q : PrimeSpectrum (X.presheaf.stalk z) // q.asIdeal.height = 1}) : X :=
    X.fromSpecStalk z q.val
  have hp (q) : p q ⤳ z := Scheme.range_fromSpecStalk.subset ⟨q.val, rfl⟩
  have hp1 (q) : Order.coheight (p q) = 1 := (X.coheight_fromSpecStalk z q.val).trans q.property
  have hq (q) : (maximalIdeal (X.presheaf.stalk (p q))).comap
      (X.presheaf.stalkSpecializes (hp q)).hom = q.val.asIdeal :=
    Scheme.comap_stalkSpecializes_maximalIdeal_fromSpecStalk q.val (hp q)
  have hdvr (q) : IsDiscreteValuationRing (X.presheaf.stalk (p q)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ (hp1 q)
  let v (q) : Valuation X.functionField ℤᵐ⁰ :=
    (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk (p q))).valuation X.functionField
  have hv (q) : (v q).valuationSubring.IsCenteredAt q.val.asIdeal :=
    Scheme.isCenteredAt_valuationSubring_stalk (hp q) (hq q)
  obtain ⟨q, hqw⟩ := Scheme.range_fromSpecStalk.superset h
  obtain ⟨q, rfl⟩ : ∃ q' : {q : PrimeSpectrum (X.presheaf.stalk z) // q.asIdeal.height = 1},
      q'.val = q := ⟨⟨q, by rw [← X.coheight_fromSpecStalk z q, hqw, hw]⟩, rfl⟩
  obtain rfl : p q = w := hqw
  have : IsDiscreteValuationRing (X.presheaf.stalk z ⧸ q.val.asIdeal) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      ((Ideal.quotEquivOfEq (hker.trans (hq q)).symm).trans
        (RingHom.quotientKerEquivOfSurjective hψ)).symm
  obtain ⟨a, -, ha⟩ := exists_isUnit_mk_and_coe_toMul_tameSymbolHom_eq_residue hv
    (fun q ↦ IsDedekindDomain.HeightOneSpectrum.valuation_surjective _ _)
    (MilnorK.degreeTwoEquiv _ c) q fun q' hq' ↦
      (TauCeti.IsDiscreteValuationRing.isOfFinAddOrder_tameHom_iff _).1 <| by
        rw [← tameHom_def]
        exact hc (p q') (hp1 q') (hp q') fun h' ↦ hq' (Subtype.ext
          ((X.fromSpecStalk z).isEmbedding.injective h'))
  refine ⟨a, ?_⟩
  rw [tameHom_def]
  -- `X.residue w` is by definition the residue map of the local ring at `w`.
  refine TauCeti.IsDiscreteValuationRing.coe_toMul_tameHom_eq_residue_iff.2 (ha.trans ?_)
  congr 2
  exact (Scheme.algebraMap_stalkSpecializes h a).symm

/-- **Tame symbols along a complete regular curve.** Let `f : X ⟶ S` be a universally closed
morphism from a normal locally Noetherian integral scheme, and let `i : E ⟶ X` be a closed immersion
of an integral scheme of dimension at most one whose local rings at points of codimension one are
discrete valuation rings, such that the image of `E` has codimension one and consists of points of
codimension at most two. If the tame symbols of a class at the points of codimension one which
specialize to a point of `E`, other than the generic point `w` of `E`, have finite order, then its tame symbol at `w` is integral, that is
algebraic, over the residue field of `f w`. -/
theorem Hom.isIntegralElem_coe_toMul_tameHom_genericPoint [IsLocallyNoetherian X] [IsNormalScheme X]
    {S E : Scheme.{u}} (f : X ⟶ S) [UniversallyClosed f] [IsIntegral E]
    [hDVR : ∀ e : CodimensionOnePoint E, IsDiscreteValuationRing (E.presheaf.stalk (e : E))]
    (hE : topologicalKrullDim E ≤ 1) (i : E ⟶ X) [IsClosedImmersion i]
    (hi : Order.coheight (i (genericPoint E)) = 1) (hX : ∀ e : E, Order.coheight (i e) ≤ 2)
    [IsDiscreteValuationRing (X.presheaf.stalk (i (genericPoint E)))]
    (c : MilnorK.degree X.functionField 2)
    (hc : ∀ (y : X) [IsDiscreteValuationRing (X.presheaf.stalk y)],
      Order.coheight y = 1 → (∃ e, y ⤳ i e) → y ≠ i (genericPoint E) →
        IsOfFinAddOrder (X.tameHom y c)) :
    (f.residueFieldMap (i (genericPoint E))).hom.IsIntegralElem
      ((X.tameHom (i (genericPoint E)) c).toMul : X.residueField (i (genericPoint E))) := by
  refine f.isIntegralElem_of_forall_specializes _ _ fun z hz _ ↦ ?_
  obtain ⟨e, rfl⟩ : z ∈ Set.range i :=
    hz.mem_closed i.isClosedEmbedding.isClosed_range ⟨_, rfl⟩
  by_cases he : e = genericPoint E
  · subst he
    obtain ⟨a, ha⟩ := X.residue_surjective _
      ((X.tameHom (i (genericPoint E)) c).toMul : X.residueField (i (genericPoint E)))
    exact ⟨a, by rw [TopCat.Presheaf.stalkSpecializes_refl, ConcreteCategory.id_apply, ha]⟩
  · have : IsDiscreteValuationRing (E.presheaf.stalk e) :=
      hDVR ⟨e, (Scheme.coheight_eq_one_iff_ne_genericPoint hE).2 he⟩
    obtain ⟨a, ha⟩ := exists_coe_toMul_tameHom_eq_residue_stalkSpecializes hz hi (hX e)
      (i.stalkMap_surjective e) (i.ker_stalkMap_eq_comap_maximalIdeal e) c
      fun y _ hy he hne ↦ hc y hy ⟨e, he⟩ hne
    exact ⟨a, ha.symm⟩

end Reciprocity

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

/-- A class in `K₂ᴹ` of the function field of a Noetherian integral scheme has a nontrivial tame
symbol at only finitely many codimension-one points. -/
theorem finite_setOf_tameHom_ne_zero [IsNoetherian X] (c : MilnorK.degree X.functionField 2) :
    {x : CodimensionOnePoint X | X.tameHom (x : X) c ≠ 0}.Finite := by
  refine (SymbolGroup.finite_setOf_tameSymbolHom_ne_zero
    (fun x : CodimensionOnePoint X ↦ (IsDiscreteValuationRing.maximalIdeal
      (X.presheaf.stalk (x : X))).valuation X.functionField)
    (fun f ↦ by simpa only [ord_valuation_maximalIdeal_stalk] using
      SchemeWeilDivisor.finite_setOf_ord_ne_zero (f : X.functionField))
    (MilnorK.degreeTwoEquiv _ c)).subset fun x hx h ↦ hx ?_
  rw [tameHom_def]
  -- The residue field of `x` is by definition that of the local ring at `x`.
  exact (TauCeti.IsDiscreteValuationRing.tameHom_eq_zero_iff_tameSymbolHom c).2 h

/-- **The rational tame kernel.** A nonzero multiple of a class lies in the tame kernel of a
Noetherian integral scheme exactly when all tame symbols of the class at the codimension-one points
have finite order. -/
theorem mem_divisionHull_tameKernel_iff [IsNoetherian X] {c : MilnorK.degree X.functionField 2} :
    c ∈ X.tameKernel.divisionHull ↔
      ∀ x : CodimensionOnePoint X, IsOfFinAddOrder (X.tameHom (x : X) c) := by
  simp only [AddSubgroup.mem_divisionHull, mem_tameKernel_iff, map_zsmul]
  refine ⟨fun ⟨n, hn, h⟩ x ↦ isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn, h x⟩, fun h ↦ ?_⟩
  -- Finitely many tame symbols of `c` are nontrivial, so they have a common period.
  have := (finite_setOf_tameHom_ne_zero c).to_subtype
  obtain ⟨n, hn, hnc⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1
    (IsOfFinAddOrder.pi fun x : {x : CodimensionOnePoint X | X.tameHom (x : X) c ≠ 0} ↦ h x)
  refine ⟨n, hn, fun x ↦ ?_⟩
  by_cases hx : X.tameHom (x : X) c = 0
  · rw [hx, smul_zero]
  · exact congrFun hnc ⟨x, hx⟩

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
