/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.RationallyFramed
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.FieldTheory.FunctionField.Idele.Basic

import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.ValuativeCriterion

/-!
# Rationally framed line bundles are Weil divisors

Let `X` be an integral scheme with function field `K(X)` and sheaf of rational functions
`𝒦_X`. A *rationally framed line bundle* on `X` is a line bundle `L` together with an embedding
`ι : L ⟶ 𝒦_X`. Since `𝒦_X` is the constant sheaf `K(X)`, such an embedding amounts to a
`K(X)`-linear isomorphism of the generic stalk of `L` with `K(X)`, which is how the frame is often
stated. A morphism of rationally framed line bundles is an isomorphism of the underlying
modules compatible with the frames. Because frames are monomorphisms, there is at most one
morphism between two rationally framed line bundles, so they form a thin groupoid.

The sheaf `𝒪_X(D)` of a Weil divisor, framed by its inclusion `ι_D : 𝒪_X(D) ⟶ 𝒦_X`, is the basic
example. On a Noetherian integral scheme of dimension at most one whose codimension-one local
rings are discrete valuation rings, every rationally framed line bundle is isomorphic to exactly
one of these, so `D ↦ (𝒪_X(D), ι_D)` is an equivalence from the discrete groupoid of Weil divisors
onto the groupoid of rationally framed line bundles. Forgetting the frame recovers the surjection
from divisors onto isomorphism classes of line bundles, whose fibres are the linear equivalence
classes; the frame is what makes the correspondence bijective. The existence of the divisor is
`SchemeWeilDivisor.exists_iso_sheaf_hom_sheafι`: every embedding of a line bundle into `𝒦_X` is
the inclusion of some `𝒪_X(D)`, up to isomorphism.

On such a scheme which is moreover proper over a field `k`, an idele `a` of `K(X)` with divisor
`E(a) = Σ_P ord_P(a_P) P` gives the rationally framed line bundle `(𝒪_X(-E(a)), ι_{-E(a)})`.
When `H¹(X, 𝒪_X)` is finite-dimensional, its Euler-characteristic degree is `-deg E(a)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toRationallyFramedLineBundle`: the framed sheaf
  `(𝒪_X(D), ι_D)` of a Weil divisor.
* `RationallyFramedLineBundle.exists_nonempty_iso_toRationallyFramedLineBundle` and
  `SchemeWeilDivisor.nonempty_iso_toRationallyFramedLineBundle_iff`: every rationally framed line
  bundle is the framed sheaf of a divisor, and of only one.
* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle.divisor`: that divisor, characterized by
  `RationallyFramedLineBundle.divisor_eq_iff`; it determines the bundle up to isomorphism
  (`RationallyFramedLineBundle.nonempty_iso_iff_divisor_eq`).
* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle.equivDiscrete`: the equivalence with the
  discrete groupoid of Weil divisors.
* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle.ofIdele` and
  `RationallyFramedLineBundle.eulerDegree_toInvertibleSheaf_ofIdele`: the rationally framed line
  bundle of an idele and its degree. Every framed bundle comes from an idele
  (`RationallyFramedLineBundle.exists_nonempty_iso_ofIdele`); two ideles give isomorphic bundles
  exactly when their quotient is a unit idele
  (`RationallyFramedLineBundle.nonempty_iso_ofIdele_iff`).
* `RationallyFramedLineBundle.divisor_ofIdele_mulSingle`: the idele equal to a nonzero element
  of order `n` of the completed field at the place of `x` and to `1` elsewhere gives
  `𝒪_X(-n · x)`.
* `RationallyFramedLineBundle.divisor_ofIdele_unitEmbedding`,
  `RationallyFramedLineBundle.mk_toInvertibleSheaf_ofIdele_unitEmbedding` and
  `RationallyFramedLineBundle.nonempty_iso_ofIdele_unitEmbedding_iff`: the diagonal idele of `f`
  gives `𝒪_X(-div f)`, whose underlying line bundle is trivial, but which is isomorphic to the
  framed structure sheaf only when `f` is constant.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.6.13(a), the correspondence between
  Cartier divisors and invertible subsheaves of `𝒦_X`, and Corollary II.6.16.
-/

public section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  (hX : ∀ y : X, coheight y ≤ 1)

namespace SchemeWeilDivisor

/-- The sheaf `𝒪_X(D)` of a Weil divisor, framed by its inclusion `𝒪_X(D) ⟶ 𝒦_X`, on a Noetherian
integral scheme of dimension at most one whose codimension-one local rings are discrete valuation
rings.

The body is exposed so that the frame can be stated as `sheafι D`, whose source is `𝒪_X(D)`. -/
@[expose]
def toRationallyFramedLineBundle (D : SchemeWeilDivisor X) : RationallyFramedLineBundle X :=
  haveI := (isLocallyPrincipal_of_forall_coheight_le_one hX D).isInvertible_sheaf hX
  RationallyFramedLineBundle.mk' (sheaf D) (sheafι D)

@[simp]
lemma toRationallyFramedLineBundle_obj (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).obj = sheaf D :=
  (rfl)

@[simp]
lemma toRationallyFramedLineBundle_frame (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).frame = sheafι D :=
  (rfl)

/-- Forgetting the rational frame of a divisor sheaf gives its usual invertible sheaf. -/
@[simp]
lemma toRationallyFramedLineBundle_toInvertibleSheaf (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).toInvertibleSheaf = toInvertibleSheaf hX D := by
  apply ObjectProperty.FullSubcategory.ext
  rw [RationallyFramedLineBundle.toInvertibleSheaf_obj, toRationallyFramedLineBundle_obj,
    toInvertibleSheaf_obj]

include hX in
/-- **The framed sheaf determines the divisor.** A morphism between the framed sheaves of two Weil
divisors exists only when the divisors are equal. -/
theorem eq_of_hom_toRationallyFramedLineBundle {D E : SchemeWeilDivisor X}
    (φ : D.toRationallyFramedLineBundle hX ⟶ E.toRationallyFramedLineBundle hX) : D = E :=
  le_antisymm
    (le_of_comp_sheafι_eq (isLocallyPrincipal_of_forall_coheight_le_one hX D)
      (RationallyFramedLineBundle.isoOfHom φ).hom
      (RationallyFramedLineBundle.isoOfHom_hom_frame φ))
    (le_of_comp_sheafι_eq (isLocallyPrincipal_of_forall_coheight_le_one hX E)
      (RationallyFramedLineBundle.isoOfHom (Groupoid.inv φ)).hom
      (RationallyFramedLineBundle.isoOfHom_hom_frame (Groupoid.inv φ)))

include hX in
/-- The framed sheaves of two Weil divisors are isomorphic exactly when the divisors are
equal. -/
theorem nonempty_iso_toRationallyFramedLineBundle_iff {D E : SchemeWeilDivisor X} :
    Nonempty (D.toRationallyFramedLineBundle hX ≅ E.toRationallyFramedLineBundle hX) ↔ D = E :=
  ⟨fun ⟨φ⟩ ↦ eq_of_hom_toRationallyFramedLineBundle hX φ.hom, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩

end SchemeWeilDivisor

namespace RationallyFramedLineBundle

open SchemeWeilDivisor Scheme.Modules

include hX in
/-- **Every rationally framed line bundle is the framed sheaf of a divisor.** On a Noetherian
integral scheme of dimension at most one whose codimension-one local rings are discrete valuation
rings, a line bundle `L` with a frame `ι : L ⟶ 𝒦_X` is isomorphic, compatibly with the frames,
to `𝒪_X(D)` with its inclusion into `𝒦_X`, for some Weil divisor `D`. -/
theorem exists_nonempty_iso_toRationallyFramedLineBundle (L : RationallyFramedLineBundle X) :
    ∃ D : SchemeWeilDivisor X, Nonempty (L ≅ D.toRationallyFramedLineBundle hX) := by
  obtain ⟨D, φ, hφ⟩ := exists_iso_sheaf_hom_sheafι hX L.obj L.frame
  exact ⟨D, ⟨(Groupoid.isoEquivHom _ _).symm
    (homMk (L' := D.toRationallyFramedLineBundle hX) φ hφ)⟩⟩

/-- The divisor of a rationally framed line bundle: the Weil divisor `D` whose framed sheaf
`(𝒪_X(D), ι_D)` is isomorphic to it. -/
def divisor (L : RationallyFramedLineBundle X) : SchemeWeilDivisor X :=
  (exists_nonempty_iso_toRationallyFramedLineBundle hX L).choose

/-- A rationally framed line bundle is isomorphic to the framed sheaf of its divisor. -/
def isoToRationallyFramedLineBundleDivisor (L : RationallyFramedLineBundle X) :
    L ≅ (L.divisor hX).toRationallyFramedLineBundle hX :=
  (exists_nonempty_iso_toRationallyFramedLineBundle hX L).choose_spec.some

/-- Forgetting the rational frame identifies the line-bundle class with the class of the
associated divisor. -/
theorem mk_toInvertibleSheaf (L : RationallyFramedLineBundle X) :
    LineBundleClass.mk L.toInvertibleSheaf = toLineBundleClass hX (L.divisor hX) := by
  apply ((toLineBundleClass_eq_mk_iff hX).mpr _).symm
  rw [SchemeWeilDivisor.toInvertibleSheaf_obj, toInvertibleSheaf_obj]
  exact ⟨(isoOfHom (L.isoToRationallyFramedLineBundleDivisor hX).hom).symm⟩

/-- The divisor of a rationally framed line bundle is the unique divisor whose framed sheaf is
isomorphic to it. -/
theorem divisor_eq_iff {L : RationallyFramedLineBundle X} {D : SchemeWeilDivisor X} :
    L.divisor hX = D ↔ Nonempty (L ≅ D.toRationallyFramedLineBundle hX) :=
  ⟨fun h ↦ h ▸ ⟨L.isoToRationallyFramedLineBundleDivisor hX⟩, fun ⟨φ⟩ ↦
    (nonempty_iso_toRationallyFramedLineBundle_iff hX).mp
      ⟨(L.isoToRationallyFramedLineBundleDivisor hX).symm ≪≫ φ⟩⟩

/-- The divisor of the framed sheaf of `D` is `D`. -/
@[simp]
theorem divisor_toRationallyFramedLineBundle (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).divisor hX = D :=
  (divisor_eq_iff hX).mpr ⟨Iso.refl _⟩

/-- **Rationally framed line bundles are classified by their divisors.** Two rationally framed
line bundles are isomorphic exactly when they have the same divisor. -/
theorem nonempty_iso_iff_divisor_eq {L L' : RationallyFramedLineBundle X} :
    Nonempty (L ≅ L') ↔ L.divisor hX = L'.divisor hX := by
  refine ⟨fun ⟨φ⟩ ↦ (divisor_eq_iff hX).mpr
    ⟨φ ≪≫ L'.isoToRationallyFramedLineBundleDivisor hX⟩, fun h ↦ ?_⟩
  exact ⟨L.isoToRationallyFramedLineBundleDivisor hX ≪≫ eqToIso (by rw [h]) ≪≫
    (L'.isoToRationallyFramedLineBundleDivisor hX).symm⟩

/-- The framed sheaves of Weil divisors, as a functor from the discrete groupoid of divisors. -/
def ofDiscrete : Discrete (SchemeWeilDivisor X) ⥤ RationallyFramedLineBundle X :=
  Discrete.functor (toRationallyFramedLineBundle hX)

@[simp]
lemma ofDiscrete_obj (D : Discrete (SchemeWeilDivisor X)) :
    (ofDiscrete hX).obj D = D.as.toRationallyFramedLineBundle hX :=
  (rfl)

/-- The functor `D ↦ (𝒪_X(D), ι_D)` from the discrete groupoid of Weil divisors to rationally
framed line bundles is an equivalence of categories. -/
instance isEquivalence_ofDiscrete : (ofDiscrete hX).IsEquivalence where
  faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  full := ⟨fun {_ _} φ ↦ ⟨Discrete.eqToHom (eq_of_hom_toRationallyFramedLineBundle hX φ),
    Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun L ↦ ⟨⟨L.divisor hX⟩, ⟨(L.isoToRationallyFramedLineBundleDivisor hX).symm⟩⟩⟩

/-- **The groupoid of rationally framed line bundles is the discrete groupoid of Weil divisors.**
On a Noetherian integral scheme of dimension at most one whose codimension-one local rings are
discrete valuation rings, `D ↦ (𝒪_X(D), ι_D)` is an equivalence of categories; its inverse sends
a rationally framed line bundle to its divisor. -/
def equivDiscrete : RationallyFramedLineBundle X ≌ Discrete (SchemeWeilDivisor X) :=
  (ofDiscrete hX).asEquivalence.symm

@[simp]
lemma equivDiscrete_inverse : (equivDiscrete hX).inverse = ofDiscrete hX :=
  (rfl)

@[simp]
lemma equivDiscrete_functor_obj_as (L : RationallyFramedLineBundle X) :
    ((equivDiscrete hX).functor.obj L).as = L.divisor hX :=
  ((divisor_eq_iff hX).mpr ⟨(equivDiscrete hX).unitIso.app L ≪≫ eqToIso (ofDiscrete_obj hX _)⟩).symm

section Idele

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- The rationally framed line bundle of an idele `a` of the function field of a proper curve: the
sheaf `𝒪_X(-E(a))`, framed by its inclusion into `𝒦_X`, where `E(a) = Σ_P ord_P(a_P) P` is the
divisor of `a` (`TauCeti.IdeleGroup.divisor`) transported to `X` along the identification of
places of `K(X)` with closed points (`SchemeWeilDivisor.equivFunctionFieldDivisor`). Thus the
idele that is a uniformizer at `P` and `1` elsewhere gives `𝒪_X(-P)`. -/
def ofIdele (a : IdeleGroup k X.functionField) : RationallyFramedLineBundle X :=
  haveI : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  ((equivFunctionFieldDivisor (UniversallyClosed.valuativeCriterion_existence _) hX).symm
    (-IdeleGroup.divisor a)).toRationallyFramedLineBundle hX

/-- The rationally framed line bundle of an idele is the framed sheaf of minus its divisor:
`ofIdele` has divisor `-E(a)`, transported to `X`. -/
@[simp]
theorem equivFunctionFieldDivisor_divisor_ofIdele [X.IsSeparated]
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (a : IdeleGroup k X.functionField) :
    equivFunctionFieldDivisor hex hX ((ofIdele hX k a).divisor hX) = -IdeleGroup.divisor a := by
  rw [ofIdele, divisor_toRationallyFramedLineBundle, AddEquiv.apply_symm_apply]

/-- Every rationally framed line bundle on a proper curve is represented by an idele. -/
theorem exists_nonempty_iso_ofIdele (L : RationallyFramedLineBundle X) :
    ∃ a : IdeleGroup k X.functionField, Nonempty (L ≅ ofIdele hX k a) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  obtain ⟨a, ha⟩ := IdeleGroup.divisor_surjective
    (-equivFunctionFieldDivisor hex hX (L.divisor hX))
  refine ⟨a, (nonempty_iso_iff_divisor_eq hX).mpr ?_⟩
  apply (equivFunctionFieldDivisor hex hX).injective
  rw [equivFunctionFieldDivisor_divisor_ofIdele hX k hex, ha, neg_neg]

/-- Two ideles represent isomorphic rationally framed line bundles exactly when their quotient
is a unit idele. -/
theorem nonempty_iso_ofIdele_iff (a b : IdeleGroup k X.functionField) :
    Nonempty (ofIdele hX k a ≅ ofIdele hX k b) ↔
      a / b ∈ IdeleGroup.unitIdeles k X.functionField := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  rw [nonempty_iso_iff_divisor_eq hX,
    ← (equivFunctionFieldDivisor hex hX).injective.eq_iff,
    equivFunctionFieldDivisor_divisor_ofIdele hX k hex,
    equivFunctionFieldDivisor_divisor_ofIdele hX k hex, neg_inj,
    ← sub_eq_zero, ← IdeleGroup.divisor_div, IdeleGroup.divisor_eq_zero_iff]

/-- **The degree of the line bundle of an idele.** On a proper curve over `k` whose
codimension-one local rings are discrete valuation rings and whose `H¹(X, 𝒪_X)` is
finite-dimensional, the rationally framed line bundle of an idele `a` has Euler-characteristic
degree `-Σ_P ord_P(a_P) [κ(P) : k]`, minus the degree of the divisor of `a`. -/
@[simp]
theorem eulerDegree_toInvertibleSheaf_ofIdele
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (a : IdeleGroup k X.functionField) :
    (ofIdele hX k a).toInvertibleSheaf.eulerDegree k = -Divisor.degree (IdeleGroup.divisor a) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  have e : (ofIdele hX k a).toInvertibleSheaf.obj ≅ sheaf ((ofIdele hX k a).divisor hX) := by
    simpa only [toInvertibleSheaf_obj, toRationallyFramedLineBundle_obj] using
      isoOfHom (isoToRationallyFramedLineBundleDivisor hX (ofIdele hX k a)).hom
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k hX e,
    ← degree_equivFunctionFieldDivisor hex hX, equivFunctionFieldDivisor_divisor_ofIdele hX k hex a,
    map_neg]

/-- **The framed bundle of an idele concentrated at one point.** Let `x` be a codimension-one
point with place `P`, and `u` a nonzero element of order `n` of the completed field at `P`. The
idele equal to `u` at `P` and
to `1` elsewhere has divisor `n · P`, so its rationally framed line bundle is `𝒪_X(-n · x)`, framed
by its inclusion: a uniformizer at `P` gives `𝒪_X(-x)`, and its inverse gives `𝒪_X(x)`. -/
theorem divisor_ofIdele_mulSingle [DecidableEq (Place k X.functionField)]
    {x : CodimensionOnePoint X} {P : Place k X.functionField}
    (hx : X.toPlace (k := k) (x : X) = P) (u : P.Completionˣ) :
    (ofIdele hX k (RestrictedProduct.mulSingle
        (fun Q : Place k X.functionField ↦ Q.completionPlace.integers.unitGroup) P u)).divisor hX =
      -(P.completionPlace.ord (u : P.Completion) • WeilDivisor.ofPoint x) := by
  subst hx
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  apply (equivFunctionFieldDivisor hex hX).injective
  rw [equivFunctionFieldDivisor_divisor_ofIdele hX k hex, IdeleGroup.divisor_mulSingle, map_neg,
    map_zsmul, equivFunctionFieldDivisor_ofPoint]

variable (hF : IsFunctionField k X.functionField)

/-- **The framed bundle of a principal idele.** The diagonal idele of a nonzero rational function
`f` gives the sheaf `𝒪_X(-div f)`, framed by its inclusion into `𝒦_X`. -/
@[simp]
theorem divisor_ofIdele_unitEmbedding (f : X.functionFieldˣ) :
    (ofIdele hX k (IdeleGroup.unitEmbedding hF f)).divisor hX =
      -(WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul f) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  apply (equivFunctionFieldDivisor hex hX).injective
  rw [equivFunctionFieldDivisor_divisor_ofIdele hX k hex, IdeleGroup.divisor_unitEmbedding,
    map_neg, equivFunctionFieldDivisor_principal hex hX hF]

/-- **The line bundle of a principal idele is trivial.** Forgetting the frame, the framed bundle
`𝒪_X(-div f)` of the diagonal idele of `f` has the class of `𝒪_X` in the group of line-bundle
classes: multiplication by `f` maps `𝒪_X` isomorphically onto `𝒪_X(-div f)`, with inverse
multiplication by `f⁻¹`. -/
@[simp]
theorem mk_toInvertibleSheaf_ofIdele_unitEmbedding (f : X.functionFieldˣ) :
    LineBundleClass.mk (ofIdele hX k (IdeleGroup.unitEmbedding hF f)).toInvertibleSheaf = 1 := by
  rw [mk_toInvertibleSheaf hX, divisor_ofIdele_unitEmbedding hX k hF, ← map_neg,
    toLineBundleClass_principalDivisor hX]

/-- **A principal idele gives the trivial framed bundle only for a constant.** The framed bundle
of the diagonal idele of `f` is isomorphic to `(𝒪_X, ι_0)`, the structure sheaf framed by its
inclusion into `𝒦_X`, exactly when `f` is algebraic over `k`. For a nonconstant `f` the underlying
line bundle is still trivial (`mk_toInvertibleSheaf_ofIdele_unitEmbedding`), but the frame
remembers `div f ≠ 0`. -/
theorem nonempty_iso_ofIdele_unitEmbedding_iff (f : X.functionFieldˣ) :
    Nonempty (ofIdele hX k (IdeleGroup.unitEmbedding hF f) ≅
        (0 : SchemeWeilDivisor X).toRationallyFramedLineBundle hX) ↔
      (f : X.functionField) ∈ algebraicClosure k X.functionField := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  rw [← divisor_eq_iff hX, divisor_ofIdele_unitEmbedding hX k hF, neg_eq_zero,
    ← (equivFunctionFieldDivisor hex hX).map_eq_zero_iff,
    equivFunctionFieldDivisor_principal hex hX hF,
    Divisor.principal_eq_zero_iff_mem_algebraicClosure]

end Idele

end RationallyFramedLineBundle

end

end TauCeti.AlgebraicGeometry
