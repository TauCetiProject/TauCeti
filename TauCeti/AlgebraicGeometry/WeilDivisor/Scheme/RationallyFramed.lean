/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.FieldTheory.FunctionField.Idele.Basic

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
classes; the frame is what makes the correspondence bijective. The existence of the divisor rests
on the fact that the morphisms from a line bundle to `𝒦_X` are the rational multiples of one of
them (`AlgebraicGeometry.Scheme.Modules.eq_rationalTrivializationHom_comp_rationalFunctionsMul`).

On such a scheme which is moreover proper over a field `k`, an idele `a` of `K(X)` with divisor
`E(a) = Σ_P ord_P(a_P) P` gives the rationally framed line bundle `(𝒪_X(-E(a)), ι_{-E(a)})`.
When `H¹(X, 𝒪_X)` is finite-dimensional, its Euler-characteristic degree is `-deg E(a)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.RationallyFramedLineBundle`: rationally framed line bundles, with
  their groupoid structure; morphisms are unique when they exist.
* `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.toRationallyFramedLineBundle`: the framed sheaf
  `(𝒪_X(D), ι_D)` of a Weil divisor.
* `SchemeWeilDivisor.exists_iso_sheaf_hom_sheafι`: every embedding of a line bundle into `𝒦_X`
  is the inclusion of `𝒪_X(D)` for some Weil divisor `D`, up to isomorphism.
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
  bundle of an idele and its degree.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.6.13(a), the correspondence between
  Cartier divisors and invertible subsheaves of `𝒦_X`, and Corollary II.6.16.
-/

public section

open CategoryTheory AlgebraicGeometry Order

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- A **rationally framed line bundle** on an irreducible scheme `X`: a line bundle together with a
*frame*, a monomorphism from it into the sheaf `𝒦_X` of rational functions. When `X` is integral,
`𝒦_X` is the constant sheaf `K(X)`, and a frame amounts to a `K(X)`-linear isomorphism of the
generic stalk of the line bundle with `K(X)`. -/
structure RationallyFramedLineBundle (X : Scheme.{u}) [IrreducibleSpace X] where
  /-- The underlying `𝒪_X`-module. -/
  obj : X.Modules
  [isInvertible : SheafOfModules.isInvertible X obj]
  /-- The frame, an embedding of the line bundle into the rational functions. -/
  frame : obj ⟶ Scheme.rationalFunctions X
  [mono_frame : Mono frame]

namespace RationallyFramedLineBundle

attribute [instance] isInvertible mono_frame

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- A morphism of rationally framed line bundles: an isomorphism of the underlying modules which
is compatible with the frames. -/
@[ext]
structure Hom (L L' : RationallyFramedLineBundle X) where
  /-- The underlying isomorphism of modules. -/
  iso : L.obj ≅ L'.obj
  iso_hom_frame : iso.hom ≫ L'.frame = L.frame

attribute [reassoc (attr := simp)] Hom.iso_hom_frame

/-- There is at most one morphism between two rationally framed line bundles, since the frame of
the target is a monomorphism. -/
instance (L L' : RationallyFramedLineBundle X) : Subsingleton (Hom L L') :=
  ⟨fun φ ψ ↦ Hom.ext <| Iso.ext <| (cancel_mono L'.frame).mp <|
    φ.iso_hom_frame.trans ψ.iso_hom_frame.symm⟩

/-- The inverse of a morphism of rationally framed line bundles. -/
def Hom.symm {L L' : RationallyFramedLineBundle X} (φ : Hom L L') : Hom L' L where
  iso := φ.iso.symm
  iso_hom_frame := by rw [Iso.symm_hom, Iso.inv_comp_eq, φ.iso_hom_frame]

/-- Rationally framed line bundles form a groupoid, in which morphisms are unique when they
exist. -/
instance : Groupoid (RationallyFramedLineBundle X) where
  Hom := Hom
  id L := ⟨Iso.refl _, Category.id_comp _⟩
  comp φ ψ := ⟨φ.iso ≪≫ ψ.iso, by simp⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv φ := φ.symm
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

instance (L L' : RationallyFramedLineBundle X) : Subsingleton (L ⟶ L') :=
  inferInstanceAs (Subsingleton (Hom L L'))

/-- A morphism of rationally framed line bundles from an isomorphism compatible with the
frames. -/
def homMk {L L' : RationallyFramedLineBundle X} (e : L.obj ≅ L'.obj)
    (he : e.hom ≫ L'.frame = L.frame) : L ⟶ L' :=
  ⟨e, he⟩

/-- The isomorphism of modules underlying a morphism of rationally framed line bundles. -/
def isoOfHom {L L' : RationallyFramedLineBundle X} (φ : L ⟶ L') : L.obj ≅ L'.obj :=
  Hom.iso φ

/-- A morphism of rationally framed line bundles is compatible with the frames. -/
@[reassoc (attr := simp)]
lemma isoOfHom_hom_frame {L L' : RationallyFramedLineBundle X} (φ : L ⟶ L') :
    (isoOfHom φ).hom ≫ L'.frame = L.frame :=
  Hom.iso_hom_frame φ

@[simp]
lemma isoOfHom_homMk {L L' : RationallyFramedLineBundle X} (e : L.obj ≅ L'.obj)
    (he : e.hom ≫ L'.frame = L.frame) : isoOfHom (homMk e he) = e :=
  (rfl)

/-- The line bundle underlying a rationally framed line bundle. -/
def toInvertibleSheaf (L : RationallyFramedLineBundle X) : InvertibleSheaf X :=
  ⟨L.obj, L.isInvertible⟩

@[simp]
lemma toInvertibleSheaf_obj (L : RationallyFramedLineBundle X) : L.toInvertibleSheaf.obj = L.obj :=
  (rfl)

end RationallyFramedLineBundle

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  (hX : ∀ y : X, coheight y ≤ 1)

namespace SchemeWeilDivisor

/-- The sheaf `𝒪_X(D)` of a Weil divisor, framed by its inclusion `𝒪_X(D) ⟶ 𝒦_X`, on a Noetherian
integral scheme of dimension at most one whose codimension-one local rings are discrete valuation
rings.

The body is exposed so that the frame can be stated as `sheafι D`, whose source is `𝒪_X(D)`. -/
@[expose]
def toRationallyFramedLineBundle (D : SchemeWeilDivisor X) : RationallyFramedLineBundle X where
  obj := sheaf D
  isInvertible := (isLocallyPrincipal_of_forall_coheight_le_one hX D).isInvertible_sheaf hX
  frame := sheafι D

@[simp]
lemma toRationallyFramedLineBundle_obj (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).obj = sheaf D :=
  (rfl)

@[simp]
lemma toRationallyFramedLineBundle_frame (D : SchemeWeilDivisor X) :
    (D.toRationallyFramedLineBundle hX).frame = sheafι D :=
  (rfl)

include hX in
/-- **The framed sheaf determines the divisor.** A morphism between the framed sheaves of two Weil
divisors exists only when the divisors are equal: an isomorphism compatible with the inclusions
into `𝒦_X` identifies the sections of `𝒪_X(D)` and `𝒪_X(E)` inside the rational functions. -/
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

open Scheme.Modules in
include hX in
/-- **Every embedding of a line bundle into the rational functions is the inclusion of a divisor
sheaf.** On a Noetherian integral scheme of dimension at most one whose codimension-one local
rings are discrete valuation rings, a monomorphism `ι : M ⟶ 𝒦_X` from a line bundle factors as an
isomorphism `M ≅ 𝒪_X(D)` followed by the inclusion `𝒪_X(D) ⟶ 𝒦_X`, for some Weil divisor `D`.

A dense trivialization of `M` gives one such factorization through some `𝒪_X(D₀)`
(`isoSheafOfCoeffEq_hom_sheafι`). The frame `ι` is a rational multiple `f` of that trivialized
embedding, `f ≠ 0` since `ι` is injective, and multiplication by `f` identifies `𝒪_X(D₀)` with
`𝒪_X(D₀ - div f)` inside `𝒦_X`. -/
theorem exists_iso_sheaf_hom_sheafι (M : X.Modules) [SheafOfModules.isInvertible X M]
    (ι : M ⟶ Scheme.rationalFunctions X) [Mono ι] :
    ∃ (D : SchemeWeilDivisor X) (φ : M ≅ sheaf D), φ.hom ≫ sheafι D = ι := by
  obtain ⟨U, hηU, hU, ⟨e⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization M
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  obtain ⟨D₀, hD₀⟩ := M.exists_coeff_eq_neg_ord e hU
  set f := Scheme.rationalFunctionsEquiv U (Hom.app ι U (trivializationGenerator M e))
  have hf : f ≠ 0 := by
    intro h0
    have hinj : Function.Injective (Hom.app ι U) := by
      have : Mono ι.val := (Scheme.Modules.toPresheafOfModules X).map_mono ι
      exact PresheafOfModules.injective_of_mono _ _
    have hgen : trivializationGenerator M e = 0 :=
      hinj ((Scheme.rationalFunctionsEquiv U).injective (by rw [map_zero, map_zero]; exact h0))
    simpa [hgen] using rationalFunction_trivializationGenerator M e hU
  let g : Additive X.functionFieldˣ := Additive.ofMul (Units.mk0 f hf)
  refine ⟨D₀ - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g,
    isoSheafOfCoeffEq hX hD₀ ≪≫ sheafMulIso g D₀, ?_⟩
  rw [Iso.trans_hom, Category.assoc, sheafMulIso_hom, sheafMul_ι,
    isoSheafOfCoeffEq_hom_sheafι_assoc, toMul_ofMul, Units.val_mk0,
    ← eq_rationalTrivializationHom_comp_rationalFunctionsMul M e hU ι]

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

/-- The framed sheaf functor is an equivalence: it is faithful because the discrete groupoid has at
most one morphism between two objects, full because isomorphic framed sheaves have equal
divisors, and essentially surjective because every rationally framed line bundle is the framed
sheaf of a divisor. -/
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
  haveI : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
  ((equivFunctionFieldDivisor (UniversallyClosed.valuativeCriterion_existence _) hX).symm
    (-IdeleGroup.divisor a)).toRationallyFramedLineBundle hX

/-- The rationally framed line bundle of an idele is the framed sheaf of minus its divisor:
`ofIdele` has divisor `-E(a)`, transported to `X`. -/
theorem divisor_ofIdele [X.IsSeparated] (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
    (a : IdeleGroup k X.functionField) :
    equivFunctionFieldDivisor hex hX ((ofIdele hX k a).divisor hX) = -IdeleGroup.divisor a := by
  rw [ofIdele, divisor_toRationallyFramedLineBundle, AddEquiv.apply_symm_apply]

/-- **The degree of the line bundle of an idele.** On a proper curve over `k` whose
codimension-one local rings are discrete valuation rings and whose `H¹(X, 𝒪_X)` is
finite-dimensional, the rationally framed line bundle of an idele `a` has Euler-characteristic
degree `-Σ_P ord_P(a_P) [κ(P) : k]`, minus the degree of the divisor of `a`. -/
theorem eulerDegree_toInvertibleSheaf_ofIdele
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (a : IdeleGroup k X.functionField) :
    (ofIdele hX k a).toInvertibleSheaf.eulerDegree k = -Divisor.degree (IdeleGroup.divisor a) := by
  have : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
  have hex := UniversallyClosed.valuativeCriterion_existence (X ↘ Spec (.of k))
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k hX
      (isoOfHom (isoToRationallyFramedLineBundleDivisor hX (ofIdele hX k a)).hom),
    ← degree_equivFunctionFieldDivisor hex hX, divisor_ofIdele hX k hex a, map_neg]

end Idele

end RationallyFramedLineBundle

end

end TauCeti.AlgebraicGeometry
