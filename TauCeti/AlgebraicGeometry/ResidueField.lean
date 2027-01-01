/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.ResidueDegree
import Mathlib.RingTheory.RingHom.EssFiniteType
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Residue fields of schemes and their behaviour under base change

This file records how the condition `(N : κ(x)) ≠ 0`, that a natural number `N` is invertible in
the residue field at a point `x`, carries over between schemes. It is the form in which "`N` is
invertible on the base" enters the theory of level structures on elliptic curves.

It also provides the geometric point `Spec κ(x)ᵃˡᵍ ⟶ X` over a point `x`, through which such
conditions are checked after base change to an algebraically closed field, and computes the
canonical morphism `Spec κ(x) ⟶ X` on the opens containing `x`. On affine schemes,
the values of the coordinate ring generate each residue field, so algebra generators
give residue-field generators even after restricting the source to an open subscheme.

## Main definitions

* `AlgebraicGeometry.Scheme.fromSpecAlgebraicClosure X x`: the morphism `Spec κ(x)ᵃˡᵍ ⟶ X` from
  the spectrum of an algebraic closure of the residue field at `x`, whose image is `{x}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.natCast_residueField_ne_zero_iff`: `N` is invertible in the
  residue field at `x` iff it is invertible in the residue field at `f x`, for any morphism `f`;
  `AlgebraicGeometry.Scheme.Hom.intCast_residueField_ne_zero_iff` is the same for an integer.
* `AlgebraicGeometry.Spec.natCast_residueField_ne_zero_iff`: `N` is invertible in the residue field
  of `Spec K` at any point iff it is invertible in the field `K`.
* `AlgebraicGeometry.Scheme.intCast_residueField_ne_zero_of_isUnit`: an integer invertible on `X`
  is nonzero in every residue field of `X`.
* `AlgebraicGeometry.Spec.isSepClosed_residueField`: the residue field of the spectrum of a
  separably closed field is separably closed.
* `AlgebraicGeometry.Spec.finite_residueField`: the residue fields of the spectrum of a finite ring
  are finite.
* `AlgebraicGeometry.Spec.exists_algebra_residueField`: the residue field of `Spec k` is a finite
  `k`-algebra whose spectrum maps to `Spec k` by the canonical morphism.
* `AlgebraicGeometry.Spec.exists_forall_specMap_apply_eq`: each point of the spectrum of a
  `k`-algebra is the image of a geometric point given by a homomorphism of `k`-algebras.
* `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_specMap_comp_of_surjective`: a geometric point lifts
  along a surjective morphism after an extension of algebraically closed fields.
* `AlgebraicGeometry.Scheme.Hom.surjective_of_geometricPoint_lifts`: a morphism is surjective if
  every geometric point of its target lifts over its field.
* `AlgebraicGeometry.Scheme.eq_of_SpecMap_comp_fromSpecResidueField`: maps out of `κ(x)` are
  determined by their spectra composed with `Spec κ(x) ⟶ X`, since this morphism is a monomorphism.
* `AlgebraicGeometry.Scheme.exists_specField_apply_eq`: every point is the image of the point of
  the spectrum of a field.
* `AlgebraicGeometry.Scheme.exists_mem_range_of_forall_field`: a family of morphisms covers a scheme
  if every field-valued point factors through a member of the family.
* `AlgebraicGeometry.Scheme.fromSpecResidueField_closedPoint_mem`: the closed point of
  `Spec κ(x)` lies over every open containing `x`.
* `AlgebraicGeometry.Scheme.exists_isAffineOpen_natCast_residueField_ne_zero`: a point where `N` is
  invertible in the residue field has an affine open neighbourhood of such points.
* `AlgebraicGeometry.Scheme.fromSpecResidueField_preimage_eq_top`: the inverse image of an open
  containing `x` under `Spec κ(x) ⟶ X` is everything.
* `AlgebraicGeometry.Scheme.fromSpecResidueField_appLE`: on an open containing `x`, the morphism
  `Spec κ(x) ⟶ X` sends a function to its value at `x`.
* `AlgebraicGeometry.Scheme.residueFieldSectionsIso`: for an open `V` containing `x`, the functions
  on the inverse image of `V` in `Spec κ(x)` are `κ(x)`, and `Spec κ(x) ⟶ X` acts on sections over
  `V` by evaluation at `x` (`Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom`).
* `RingHom.isIso_SpecMap_residueFieldMap_iff`: for a ring map `φ : R →+* S` and a prime
  `x` of `S`, the residue field map of `Spec S ⟶ Spec R` at `x` is an isomorphism iff the map of
  residue fields `κ(φ⁻¹ x) → κ(x)` is bijective. This translates conditions on residue fields
  between schemes and rings, for instance for étale neighbourhoods built from algebras. For a
  homomorphism of fields `φ : k →+* K` it is an isomorphism iff `φ` is surjective
  (`RingHom.isIso_SpecMap_residueFieldMap_iff_surjective`).
* `AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_iff_surjective_map`: `κ(f x) → κ(x)` is an
  isomorphism iff it is surjective.
* `AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_lift`: a lift along `f` of a morphism
  `Spec A ⟶ X` from a local ring, inducing an isomorphism of residue fields, sends the closed point
  to a preimage of `x` at which `f` induces an isomorphism of residue fields.
* `AlgebraicGeometry.Scheme.evaluation_res_apply`: the value of a section at a point does not
  change under restriction to a smaller open set containing the point.
* `AlgebraicGeometry.Scheme.Spec.closure_range_Γevaluation_eq_top`: affine coordinate values
  generate the residue field; `AlgebraicGeometry.Scheme.Spec.exists_Γevaluation_eq_div` writes each
  of its elements as a quotient of two such values.
* `AlgebraicGeometry.Scheme.Spec.Γevaluation_eq_zero_iff`: an element of `R` vanishes at a point of
  `Spec R` iff it lies in the corresponding prime ideal.
* `AlgebraicGeometry.Scheme.Spec.exists_evaluation_mul_pow_eq`: sections of `Spec R` are locally
  fractions, expressed through their values.
* `AlgebraicGeometry.Scheme.Hom.residueFieldMap_evaluation_appIso_inv`: along an open immersion,
  corresponding sections of the source and of its image have the same values.
* `AlgebraicGeometry.Scheme.Hom.Γevaluation_naturality_of_Spec`: affine coordinate values
  commute with the induced maps on residue fields.
* `AlgebraicGeometry.Scheme.Hom.ker_Γevaluation_residueFieldMap` and
  `AlgebraicGeometry.Scheme.Hom.closure_range_Γevaluation_residueFieldMap_eq_top`: through
  `g : Y ⟶ Spec R`, the values at `y` of the elements of `R` vanish exactly on the prime `g y`, and
  generate `κ(y)` when `g` induces an isomorphism of residue fields at `y`.
* `AlgebraicGeometry.Scheme.Hom.adjoin_residueField_eq_top_of_isIso_residueFieldMap`: algebra
  generators give residue-field generators when the source morphism induces a residue-field
  isomorphism.
* `AlgebraicGeometry.Scheme.residueField_hom_ext`: on a quasi-affine scheme, a ring map out of the
  residue field `κ(x)` is determined by its values on global functions evaluated at `x`.
* `AlgebraicGeometry.Scheme.toSpecΓ_apply_asIdeal`: the point of `Spec Γ(X, ⊤)` under `x` is the
  prime ideal of global functions vanishing at `x`.
* `AlgebraicGeometry.Spec.map_algebraMap_residueField_closedPoint`: the closed point of
  `Spec κ(p)` lies over the prime `p` of `R`.
* `AlgebraicGeometry.IsAffineOpen.SpecMap_evaluation_fromSpec`: the point `Spec κ(x) ⟶ X` factors
  through an affine open around `x` by evaluation at `x`.
* `AlgebraicGeometry.IsAffineOpen.closure_range_evaluation`: the functions on an affine open around
  `x` generate the residue field `κ(x)` as a field.
* `AlgebraicGeometry.Scheme.Hom.essFiniteType_residueFieldMap`: for `f` locally of finite type, the
  extension `κ(f x) ⟶ κ(x)` is essentially of finite type.
* `AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_comp_eq_fromSpecResidueField`: a morphism
  through which the point `Spec κ(x) ⟶ X` factors induces an isomorphism on residue fields.
* `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_fromSpecResidueField`: conversely, a morphism
  inducing an isomorphism of residue fields at `x` lifts the point `Spec κ(f x) ⟶ Y`, for instance
  a morphism surjective on stalks at every point of its image.

The residue field map `f.residueFieldMap x` has source `κ(f x)`. When `f x` is known to equal a
point `y` only propositionally, for instance when `f` is an automorphism fixing `x`, it is
composed with `Scheme.residueFieldCongr` to give a map `κ(y) ⟶ κ(x)`. The lemmas
`Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp` and its companions compute such composites
without the casts that a direct rewrite of `f x` to `y` would produce.

A morphism surjective on stalks induces isomorphisms of residue fields. In a fibre product,
if one of the two points has unchanged residue field over the base, the pair has a unique lift
and the other projection preserves its residue field. These facts allow elementary étale
neighbourhoods to be refined without splitting their distinguished points.

The pullback arguments use Mathlib's `Scheme.Pullback.Triplet.tensor` description of the points
over a pair as the spectrum of the tensor product of their residue fields.

The two results on natural numbers only use that a ring homomorphism between fields, such as
Mathlib's `Scheme.Hom.residueFieldMap` or `Scheme.Spec.residueFieldIsoOfField`, preserves natural
number casts and is injective.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- An integer `m` is nonzero in the residue field at `x` iff it is nonzero in the residue field at
`f x`. -/
theorem Scheme.Hom.intCast_residueField_ne_zero_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X}
    {m : ℤ} : (m : X.residueField x) ≠ 0 ↔ (m : Y.residueField (f x)) ≠ 0 := by
  rw [← map_intCast (f.residueFieldMap x).hom]
  exact map_ne_zero _

/-- `N` is invertible in the residue field at `x` iff it is invertible in the residue field at
`f x`. -/
theorem Scheme.Hom.natCast_residueField_ne_zero_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X}
    {N : ℕ} : (N : X.residueField x) ≠ 0 ↔ (N : Y.residueField (f x)) ≠ 0 := by
  exact_mod_cast f.intCast_residueField_ne_zero_iff (x := x) (m := N)

/-- If `N` is nonzero in the residue field at `x`, then `x` has an affine open neighbourhood on
which `N` is nonzero in every residue field. -/
theorem Scheme.exists_isAffineOpen_natCast_residueField_ne_zero {X : Scheme.{u}} {N : ℕ} {x : X}
    (h : (N : X.residueField x) ≠ 0) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ u : U, (N : U.toScheme.residueField u) ≠ 0 := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have hN (y : X) (hy : y ∈ V) : y ∈ X.basicOpen (N : Γ(X, V)) ↔ (N : X.residueField y) ≠ 0 := by
    rw [← X.evaluation_ne_zero_iff_mem_basicOpen y hy, map_natCast]
  refine ⟨X.basicOpen (N : Γ(X, V)), hV.basicOpen _, (hN x hxV).2 h, fun u ↦ ?_⟩
  exact (Scheme.Opens.ι _).natCast_residueField_ne_zero_iff.2
    ((hN _ (X.basicOpen_le _ u.property)).1 u.property)

/-- `N` is invertible in the residue field of `Spec K` iff it is invertible in the field `K`. -/
theorem Spec.natCast_residueField_ne_zero_iff {K : Type u} [Field K] {N : ℕ}
    (s : Spec (.of K)) : (N : (Spec (.of K)).residueField s) ≠ 0 ↔ (N : K) ≠ 0 := by
  rw [← map_natCast (Scheme.Spec.residueFieldIsoOfField s).inv.hom]
  exact map_ne_zero _

/-- An integer invertible on `X` is nonzero in every residue field of `X`. -/
theorem Scheme.intCast_residueField_ne_zero_of_isUnit {X : Scheme.{u}} {n : ℤ}
    (hn : IsUnit (n : Γ(X, ⊤))) (x : X) : (n : X.residueField x) ≠ 0 := by
  have := hn.map (X.Γevaluation x).hom
  rw [map_intCast] at this
  exact this.ne_zero

/-- The residue field of the spectrum of a separably closed field is separably closed: it is the
field itself (`AlgebraicGeometry.Scheme.Spec.residueFieldIsoOfField`). -/
instance Spec.isSepClosed_residueField {K : Type u} [Field K] [IsSepClosed K]
    (s : Spec (.of K)) : IsSepClosed ((Spec (.of K)).residueField s) :=
  IsSepClosed.of_ringEquiv (Scheme.Spec.residueFieldIsoOfField s).symm.commRingCatIsoToRingEquiv

/-- Every residue field of the spectrum of a finite ring is finite. -/
instance Spec.finite_residueField (R : CommRingCat.{u}) [Finite R] (x : Spec R) :
    Finite ((Spec R).residueField x) :=
  have := x.isPrime
  have : Finite (R ⧸ x.asIdeal) := .of_surjective _ Ideal.Quotient.mk_surjective
  .of_equiv _ (Scheme.Spec.residueFieldIso R x).commRingCatIsoToRingEquiv.symm.toEquiv

/-- For a field `k` and the point `s` of `Spec k`, the residue field `κ(s)` carries a `k`-algebra
structure under which it is finite-dimensional over `k` and the morphism `Spec κ(s) ⟶ Spec k` of
its algebra map is the canonical morphism `Spec κ(s) ⟶ Spec k` of the residue field. This moves
statements over `κ(s)` to statements over `k` through results about finite field extensions. -/
theorem Spec.exists_algebra_residueField {k : Type u} [Field k] (s : Spec (.of k)) :
    ∃ _ : Algebra k ((Spec (.of k)).residueField s),
      FiniteDimensional k ((Spec (.of k)).residueField s) ∧
        Spec.map (CommRingCat.ofHom (algebraMap k ((Spec (.of k)).residueField s))) =
          (Spec (.of k)).fromSpecResidueField s := by
  let : Algebra k ((Spec (.of k)).residueField s) :=
    (Spec.preimage ((Spec (.of k)).fromSpecResidueField s)).hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap k ((Spec (.of k)).residueField s))) =
      (Spec (.of k)).fromSpecResidueField s :=
    Spec.map_preimage _
  have hiso : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k ((Spec (.of k)).residueField s)))) :=
    he ▸ inferInstance
  exact ⟨this, .of_surjective (Algebra.linearMap k _) (isIso_SpecMap_iff.mp hiso).surjective, he⟩

section residueFieldCongr

variable {X Y Z : Scheme.{u}}

/-- Transporting a residue class along an equality of points sends it to the residue
of the stalk element transported by `stalkCongr`. -/
theorem Scheme.residue_cast (X : Scheme) {x y : X} (h : x = y)
    (a : X.presheaf.stalk x) :
    (h ▸ IsLocalRing.residue _ a : X.residueField y) =
      X.residue y ((X.presheaf.stalkCongr (.of_eq h)).hom a) := by
  subst y
  simp only [Scheme.residue, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl, ConcreteCategory.id_apply]
  rfl


/-- The residue field map of a composite, with sources identified along `f x = y` and `g y = z`,
is the composite of the residue field maps. -/
theorem Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) {x : X}
    {y : Y} {z : Z} (hf : f x = y) (hg : g y = z) (hfg : (f ≫ g) x = z) :
    (Z.residueFieldCongr hfg).inv ≫ (f ≫ g).residueFieldMap x =
      ((Z.residueFieldCongr hg).inv ≫ g.residueFieldMap y) ≫
        (Y.residueFieldCongr hf).inv ≫ f.residueFieldMap x := by
  subst hf hg
  simp

/-- If `f x = y`, the map `Spec κ(x) ⟶ Spec κ(y)` induced by the transported residue field map
commutes with the canonical morphisms to `X` and `Y` over `f`. -/
@[reassoc]
theorem Scheme.Hom.SpecMap_residueFieldCongr_inv_residueFieldMap_fromSpecResidueField
    (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    Spec.map ((Y.residueFieldCongr h).inv ≫ f.residueFieldMap x) ≫ Y.fromSpecResidueField y =
      X.fromSpecResidueField x ≫ f := by
  subst y
  simp

/-- Equal morphisms have equal residue field maps, with sources identified along `f x = y`. -/
theorem Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr {f f' : X ⟶ Y} (e : f = f')
    {x : X} {y : Y} (h : f x = y) (h' : f' x = y) :
    (Y.residueFieldCongr h).inv ≫ f.residueFieldMap x =
      (Y.residueFieldCongr h').inv ≫ f'.residueFieldMap x := by
  subst e
  rfl

/-- The residue field map of the identity, with source identified along `x = x'`, is the
identification `κ(x') ≅ κ(x)`. -/
theorem Scheme.residueFieldCongr_inv_residueFieldMap_id {x x' : X} (h : (𝟙 X : X ⟶ X) x = x') :
    (X.residueFieldCongr h).inv ≫ (𝟙 X : X ⟶ X).residueFieldMap x =
      (X.residueFieldCongr (h.symm : x' = x)).hom := by
  subst h
  simp

/-- The residue field map at `x`, with source identified along `f x = y`, sends the value at `y`
of a global function `a` to the value at `x` of its pullback `f^*(a)`. -/
theorem Scheme.Hom.residueFieldCongr_inv_residueFieldMap_Γevaluation (f : X ⟶ Y) {x : X} {y : Y}
    (h : f x = y) (a : Γ(Y, ⊤)) :
    ((Y.residueFieldCongr h).inv ≫ f.residueFieldMap x) (Y.Γevaluation y a) =
      X.Γevaluation x (f.appTop a) := by
  subst h
  simp [Scheme.Γevaluation_naturality_apply]

end residueFieldCongr

/-- The point of `Spec Γ(X, ⊤)` under `x` is the prime ideal of global functions vanishing at
`x`. -/
theorem Scheme.toSpecΓ_apply_asIdeal (X : Scheme.{u}) (x : X) :
    (X.toSpecΓ x).asIdeal = RingHom.ker (X.Γevaluation x).hom := by
  ext a
  -- A global function lies in this prime iff `x` is not in its basic open, iff its value at `x`
  -- vanishes.
  have h : x ∈ X.basicOpen a ↔ a ∉ (X.toSpecΓ x).asIdeal := by
    rw [← X.toSpecΓ_preimage_basicOpen a]
    exact PrimeSpectrum.mem_basicOpen a (X.toSpecΓ x)
  rw [RingHom.mem_ker]
  exact (not_not.symm.trans h.not.symm).trans
    (X.evaluation_eq_zero_iff_notMem_basicOpen x trivial a).symm

/-- A ring map out of a residue field of `Spec R` is determined by its values on the elements
of `R`. -/
theorem Spec.residueField_hom_ext {R : CommRingCat.{u}} {p : Spec R} {K : CommRingCat.{u}}
    {α β : (Spec R).residueField p ⟶ K}
    (h : (Spec R).Γevaluation p ≫ α = (Spec R).Γevaluation p ≫ β) : α = β := by
  rw [← cancel_epi (Scheme.Spec.residueFieldIso R p).inv]
  -- The residue field is `p.asIdeal.ResidueField`, whose ring maps are determined on `R`.
  have h' := congr((Scheme.ΓSpecIso R).inv ≫ $h)
  ext1
  have := p.isPrime
  refine Ideal.ResidueField.ringHom_ext (I := p.asIdeal) ?_
  ext a
  have e : (Scheme.Spec.residueFieldIso R p).inv (algebraMap R _ a) =
      (Spec R).Γevaluation p ((Scheme.ΓSpecIso R).inv a) :=
    congr($(Scheme.Spec.algebraMap_residueFieldIso_inv R p).hom a)
  simpa [e] using congr($(h').hom a)

/-- The closed point of `Spec κ(p)` lies over `p` in `Spec R`. -/
@[simp]
theorem Spec.map_algebraMap_residueField_closedPoint {R : Type u} [CommRing R]
    (p : PrimeSpectrum R) :
    Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
      (IsLocalRing.closedPoint p.asIdeal.ResidueField) = p :=
  -- `p` is the only point of `Spec R` in the image of `Spec κ(p)`.
  -- `Spec.map_apply` is applied as a term: `rw` cannot find it, since the closed point is typed
  -- as a point of `PrimeSpectrum κ(p)` rather than of `Spec (.of κ(p))`.
  (Spec.map_apply _ _).trans ((PrimeSpectrum.residueField_comap p).subset ⟨_, rfl⟩)

/-- On a quasi-affine scheme, a ring map out of the residue field `κ(x)` is determined by its
values on global functions evaluated at `x`. -/
theorem Scheme.residueField_hom_ext {X : Scheme.{u}} [X.IsQuasiAffine] {x : X}
    {K : CommRingCat.{u}} {α β : X.residueField x ⟶ K}
    (h : X.Γevaluation x ≫ α = X.Γevaluation x ≫ β) : α = β := by
  -- `X ⟶ Spec Γ(X, ⊤)` is an open immersion, so it induces an isomorphism of residue fields.
  have h₁ := Scheme.Γevaluation_naturality X.toSpecΓ x
  rw [Scheme.toSpecΓ_appTop] at h₁
  rw [← cancel_epi (X.toSpecΓ.residueFieldMap x)]
  refine Spec.residueField_hom_ext ?_
  rw [reassoc_of% h₁, reassoc_of% h₁, h]

namespace Scheme

/-- The value of a section at `x` does not change when the section is restricted to a smaller open
set containing `x`. -/
@[simp]
theorem evaluation_res_apply (X : Scheme.{u}) {U V : X.Opens} (i : Opposite.op U ⟶ Opposite.op V)
    (x : X) (hx : x ∈ V) (s : Γ(X, U)) :
    X.evaluation V x hx (X.presheaf.map i s) = X.evaluation U x (i.unop.le hx) s := by
  rw [← germ_residue, ← germ_residue, CommRingCat.comp_apply, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply']

/-- A section is a unit exactly when it is nonzero in each residue field of its domain. -/
theorem isUnit_iff_forall_evaluation_ne_zero (X : Scheme.{u})
    {U : X.Opens} (s : Γ(X, U)) : IsUnit s ↔ ∀ x : U, X.evaluation U x x.property s ≠ 0 := by
  constructor
  · exact fun hs x ↦ isUnit_iff_ne_zero.mp (hs.map (X.evaluation U x x.property).hom)
  · intro hs
    apply X.toRingedSpace.isUnit_of_isUnit_germ U s
    intro x hx
    exact (X.mem_basicOpen s x hx).mp
      ((X.evaluation_ne_zero_iff_mem_basicOpen x hx s).mp (hs ⟨x, hx⟩))

/-- On a reduced scheme, a section is zero if it vanishes on the intersection of its domain
with a dense subset of the scheme. -/
theorem eq_zero_of_evaluation_eq_zero_on_dense (X : Scheme.{u}) [IsReduced X]
    {U : X.Opens} (a : Γ(X, U)) {s : Set X} (hd : Dense s)
    (ha : ∀ x ∈ s, ∀ hx : x ∈ U, X.evaluation U x hx a = 0) : a = 0 := by
  refine eq_zero_of_basicOpen_eq_bot a (eq_bot_iff.mpr fun y hy ↦ ?_)
  obtain ⟨x, hx, hxs⟩ := hd.inter_open_nonempty _ (X.basicOpen a).isOpen ⟨y, hy⟩
  have hxU := X.basicOpen_le a hx
  exact ((X.evaluation_ne_zero_iff_mem_basicOpen x hxU a).mpr hx (ha x hxs hxU)).elim

/-- The values of the coordinates of `Spec R` at `x` generate its residue field. -/
@[simp↓]
theorem Spec.closure_range_Γevaluation_eq_top (R : CommRingCat.{u}) (x : Spec R) :
    Subfield.closure (Set.range ((ΓSpecIso R).inv ≫ (Spec R).Γevaluation x)) = ⊤ := by
  have : x.asIdeal.IsPrime := x.isPrime
  let e := (residueFieldIso R x).inv
  let f : R ⧸ x.asIdeal →+* (Spec R).residueField x :=
    e.hom.comp (algebraMap (R ⧸ x.asIdeal) x.asIdeal.ResidueField)
  have heval : CommRingCat.ofHom (algebraMap R x.asIdeal.ResidueField) ≫ e =
      (ΓSpecIso R).inv ≫ (Spec R).Γevaluation x :=
    algebraMap_residueFieldIso_inv R x
  have hrange : Set.range ((ΓSpecIso R).inv ≫ (Spec R).Γevaluation x) = Set.range f := by
    rw [← heval, ConcreteCategory.coe_comp]
    exact Ideal.Quotient.mk_surjective.range_comp f
  rw [hrange, ← RingHom.coe_range,
    ← IsFractionRing.ringHom_fieldRange_eq_of_comp_eq (f := e.hom) (g := f) rfl]
  exact RingHom.fieldRange_eq_top_iff.mpr
    (ConcreteCategory.bijective_of_isIso e).surjective

/-- The residue field of `Spec R` at `x` consists of the quotients `a(x) / b(x)` of values of
elements of `R`. -/
theorem Spec.exists_Γevaluation_eq_div {R : CommRingCat.{u}} (x : Spec R)
    (z : (Spec R).residueField x) :
    ∃ a b, z = (Spec R).Γevaluation x ((ΓSpecIso R).inv a) /
      (Spec R).Γevaluation x ((ΓSpecIso R).inv b) := by
  have hz : z ∈ Subfield.closure (Set.range ((ΓSpecIso R).inv ≫ (Spec R).Γevaluation x).hom) :=
    (Spec.closure_range_Γevaluation_eq_top R x).symm ▸ Subfield.mem_top z
  obtain ⟨_, ha, _, hb, rfl⟩ := Subfield.mem_closure_iff.mp hz
  rw [← RingHom.coe_range, Subring.closure_eq] at ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a, b, by simp only [CommRingCat.hom_comp, RingHom.comp_apply]⟩

/-- An element of `R` vanishes at a point `x` of `Spec R` exactly when it lies in the prime
ideal `x`. -/
@[simp]
theorem Spec.Γevaluation_eq_zero_iff {R : CommRingCat.{u}} {x : Spec R} {a : R} :
    (Spec R).Γevaluation x ((ΓSpecIso R).inv a) = 0 ↔ a ∈ x.asIdeal := by
  refine ((Spec R).evaluation_eq_zero_iff_notMem_basicOpen x trivial _).trans ?_
  rw [basicOpen_eq_of_affine]
  exact (PrimeSpectrum.mem_basicOpen a x).not.trans not_not

/-- The value at `x` of an element of `R`, seen as a section of `Spec R` over an open set `U`
containing `x`, does not depend on `U`. Not a simp lemma: `simp` already proves it through
`AlgebraicGeometry.IsAffineOpen.algebraMap_Spec_obj`. -/
theorem Spec.evaluation_algebraMap {R : CommRingCat.{u}} (U : (Spec R).Opens) (x : Spec R)
    (hx : x ∈ U) (a : R) :
    (Spec R).evaluation U x hx (algebraMap R Γ(Spec R, U) a) =
      (Spec R).Γevaluation x ((ΓSpecIso R).inv a) := by
  rw [IsAffineOpen.algebraMap_Spec_obj, CommRingCat.comp_apply, evaluation_res_apply]

/-- **Sections of `Spec R` are locally fractions.** Near a point `x` of an open set `V`, a section
`f` over `V` is a fraction `a / h ^ n` of elements of `R`: there is `h ∉ x` such that every point
`y` of `D(h)` lies in `V` and satisfies `f(y) h(y) ^ n = a(y)`. -/
theorem Spec.exists_evaluation_mul_pow_eq {R : CommRingCat.{u}} {V : (Spec R).Opens}
    (f : Γ(Spec R, V)) {x : Spec R} (hx : x ∈ V) :
    ∃ (h a : R) (n : ℕ), h ∉ x.asIdeal ∧ ∀ y : Spec R, h ∉ y.asIdeal →
      ∃ hy : y ∈ V, (Spec R).evaluation V y hy f *
        (Spec R).Γevaluation y ((ΓSpecIso R).inv h) ^ n =
          (Spec R).Γevaluation y ((ΓSpecIso R).inv a) := by
  obtain ⟨_, ⟨h, rfl⟩, hxh, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx V.isOpen
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen h
  have hDV : D ≤ V := hle
  obtain ⟨n, a, hg⟩ := IsLocalization.Away.surj h ((Spec R).presheaf.map (homOfLE hDV).op f)
  refine ⟨h, a, n, hxh, fun y hyh ↦ ?_⟩
  have hyD : y ∈ D := (PrimeSpectrum.mem_basicOpen h y).mpr hyh
  refine ⟨hDV hyD, ?_⟩
  have := congrArg ((Spec R).evaluation D y hyD) hg
  rwa [map_mul, map_pow, evaluation_res_apply, Spec.evaluation_algebraMap,
    Spec.evaluation_algebraMap] at this

namespace Hom

/-- The section over `g ''ᵁ U` corresponding to a section `f` over `U` along an open immersion `g`
has the same values as `f`, through the maps of residue fields. -/
theorem residueFieldMap_evaluation_appIso_inv {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {U : X.Opens} (f : Γ(X, U)) (x : X) (hx : x ∈ U) (hgx : g x ∈ g ''ᵁ U) :
    g.residueFieldMap x (Y.evaluation _ _ hgx ((g.appIso U).inv f)) = X.evaluation U x hx f := by
  rw [evaluation_naturality_apply, appIso_inv_app_apply]
  exact evaluation_res_apply _ _ x hgx f

/-- Affine coordinate values commute with the induced maps on residue fields. -/
theorem Γevaluation_naturality_of_Spec {R S : CommRingCat.{u}} {Y : Scheme.{u}}
    (g : Y ⟶ Spec S) (φ : R ⟶ S) {h : Y ⟶ Spec R}
    (hg : g ≫ Spec.map φ = h) (y : Y) :
    φ ≫ (ΓSpecIso S).inv ≫ (Spec S).Γevaluation (g y) ≫ g.residueFieldMap y =
      (ΓSpecIso R).inv ≫ (Spec R).Γevaluation (h y) ≫
        h.residueFieldMap y := by
  simp only [ΓSpecIso_inv_naturality_assoc,
    ← Scheme.Hom.comp_appTop_assoc, hg, Scheme.Γevaluation_naturality]

/-- Through `g : Y ⟶ Spec R`, the values at `y` of the elements of `R` vanish exactly on the
prime `g y`. -/
theorem ker_Γevaluation_residueFieldMap {R : CommRingCat.{u}} {Y : Scheme.{u}} (g : Y ⟶ Spec R)
    (y : Y) :
    RingHom.ker ((ΓSpecIso R).inv ≫ (Spec R).Γevaluation (g y) ≫ g.residueFieldMap y).hom =
      (g y).asIdeal := by
  have : (g y).asIdeal.IsPrime := (g y).isPrime
  -- Through `κ(g y) ≅ Frac (R ⧸ g y)`, the values are the images in the residue field of `g y`.
  have heval : CommRingCat.ofHom (algebraMap R (g y).asIdeal.ResidueField) ≫
      (Spec.residueFieldIso R (g y)).inv = (ΓSpecIso R).inv ≫ (Spec R).Γevaluation (g y) :=
    Spec.algebraMap_residueFieldIso_inv R (g y)
  ext s
  rw [RingHom.mem_ker, ← Category.assoc, ← heval,
    CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply,
    map_eq_zero_iff _ (g.residueFieldMap y).hom.injective, map_eq_zero_iff _
      (ConcreteCategory.bijective_of_isIso (Spec.residueFieldIso R (g y)).inv).injective]
  exact Ideal.algebraMap_residueField_eq_zero

/-- Through `g : Y ⟶ Spec R` inducing an isomorphism of residue fields at `y`, the values at `y` of
the elements of `R` generate the residue field `κ(y)`. This applies, for example, if `g` is an
open immersion. -/
theorem closure_range_Γevaluation_residueFieldMap_eq_top {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (g : Y ⟶ Spec R) (y : Y) [IsIso (g.residueFieldMap y)] :
    Subfield.closure
      (Set.range ((ΓSpecIso R).inv ≫ (Spec R).Γevaluation (g y) ≫ g.residueFieldMap y)) = ⊤ := by
  rw [← Category.assoc, ConcreteCategory.coe_comp, Set.range_comp,
    ← RingHom.map_field_closure (g.residueFieldMap y).hom,
    Spec.closure_range_Γevaluation_eq_top, Subfield.map_top]
  exact RingHom.fieldRange_eq_top_iff.mpr
    (ConcreteCategory.bijective_of_isIso (g.residueFieldMap y)).surjective

/-- The values of algebra generators of `B` over `A` generate the residue field at `y` over
that at its image in `Spec A`, provided `g : Y ⟶ Spec B` identifies the residue fields at
`y` and `g y`. This applies, for example, if `g` is an open immersion. -/
theorem adjoin_residueField_eq_top_of_isIso_residueFieldMap {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of B)) {h : Y ⟶ Spec (.of A)}
    (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = h)
    (y : Y) [IsIso (g.residueFieldMap y)] {s : Set B} (hs : Algebra.adjoin A s = ⊤) :
    letI := (h.residueFieldMap y).hom.toAlgebra
    IntermediateField.adjoin ((Spec (.of A)).residueField (h y))
      (((ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).Γevaluation (g y) ≫ g.residueFieldMap y) '' s) =
      ⊤ := by
  let := (h.residueFieldMap y).hom.toAlgebra
  let baseValue := (ΓSpecIso (.of A)).inv ≫ (Spec (.of A)).Γevaluation (h y)
  let sourceValue :=
    (ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).Γevaluation (g y) ≫ g.residueFieldMap y
  have hvalue : CommRingCat.ofHom (algebraMap A B) ≫ sourceValue =
      baseValue ≫ h.residueFieldMap y := by
    exact g.Γevaluation_naturality_of_Spec (CommRingCat.ofHom (algebraMap A B)) hg y
  let : Algebra A ((Spec (.of A)).residueField (h y)) := baseValue.hom.toAlgebra
  let : Algebra A (Y.residueField y) := (baseValue ≫ h.residueFieldMap y).hom.toAlgebra
  have : IsScalarTower A ((Spec (.of A)).residueField (h y)) (Y.residueField y) :=
    .of_algebraMap_eq fun a ↦ by
      simp only [RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp, RingHom.comp_apply]
  have hclosure : Subfield.closure (Set.range sourceValue) = ⊤ :=
    g.closure_range_Γevaluation_residueFieldMap_eq_top y
  let : Algebra B (Y.residueField y) := sourceValue.hom.toAlgebra
  have : IsScalarTower A B (Y.residueField y) := .of_algebraMap_eq fun a ↦ by
    simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom]
      using (ConcreteCategory.congr_hom hvalue a).symm
  exact TauCeti.IntermediateField.adjoin_image_eq_top_of_algebra_adjoin_eq_top_of_closure_range
    (K := (Spec (.of A)).residueField (h y)) hclosure hs

end Hom

end Scheme

/-- The geometric point of `X` over `x`: the morphism `Spec κ(x)ᵃˡᵍ ⟶ X` from the spectrum of an
algebraic closure of the residue field at `x`, through `X.fromSpecResidueField x`. -/
noncomputable def Scheme.fromSpecAlgebraicClosure (X : Scheme.{u}) (x : X) :
    Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) _)) ≫ X.fromSpecResidueField x

/-- The geometric point over `x` factors through `X.fromSpecResidueField x`. -/
theorem Scheme.fromSpecAlgebraicClosure_def (X : Scheme.{u}) (x : X) :
    X.fromSpecAlgebraicClosure x =
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) _)) ≫
        X.fromSpecResidueField x :=
  (rfl)

/-- Every point of `Spec κ(x)ᵃˡᵍ` maps to `x` under the geometric point over `x`. -/
@[simp]
theorem Scheme.fromSpecAlgebraicClosure_apply (X : Scheme.{u}) (x : X)
    (p : Spec (.of (AlgebraicClosure (X.residueField x)))) :
    X.fromSpecAlgebraicClosure x p = x :=
  Scheme.fromSpecResidueField_apply x _

/-- The geometric point over `x` has image exactly `{x}`. -/
@[simp]
theorem Scheme.range_fromSpecAlgebraicClosure (X : Scheme.{u}) (x : X) :
    Set.range (X.fromSpecAlgebraicClosure x) = {x} :=
  Set.range_eq_singleton (X.fromSpecAlgebraicClosure_apply x)

/-- **Geometric points of the spectrum of an algebra.** Each point `P` of the spectrum of a
`k`-algebra `B` is the image of the spectrum of an algebraically closed `k`-algebra `E` under a
homomorphism `B →ₐ[k] E`. Unlike `Scheme.fromSpecAlgebraicClosure`, this keeps the `k`-algebra
structure. -/
theorem Spec.exists_forall_specMap_apply_eq (k : Type*) {B : Type u} [CommRing k] [CommRing B]
    [Algebra k B] (P : Spec (.of B)) :
    ∃ (E : Type u) (_ : Field E) (_ : IsAlgClosed E) (_ : Algebra k E) (φ : B →ₐ[k] E),
      ∀ z : Spec (.of E), Spec.map (CommRingCat.ofHom φ.toRingHom) z = P := by
  have := P.isPrime
  let i := IsScalarTower.toAlgHom k P.asIdeal.ResidueField (AlgebraicClosure P.asIdeal.ResidueField)
  refine ⟨_, inferInstance, inferInstance, inferInstance,
    i.comp (IsScalarTower.toAlgHom k B P.asIdeal.ResidueField), fun z ↦ PrimeSpectrum.ext ?_⟩
  rw [Spec.map_apply, CommRingCat.hom_ofHom, Subsingleton.elim (α := PrimeSpectrum _) z ⊥,
    PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot, ← RingHom.ker_eq_comap_bot,
    AlgHom.toRingHom_eq_coe, Ideal.ker_residueEmbedding_comp]

/-- **Geometric points lift along surjective morphisms** after an extension of fields: for a
surjective `g : T ⟶ S` and a point `x : Spec Ω ⟶ S`, there are an algebraically closed extension
`Ω'` of `Ω` and a geometric point `y : Spec Ω' ⟶ T` over `Spec Ω' ⟶ Spec Ω ⟶ S`. Here `Ω'` is an
algebraic closure of the residue field of a point of `Spec Ω ×_S T`. -/
theorem Scheme.Hom.exists_comp_eq_specMap_comp_of_surjective {S T : Scheme.{u}} (g : T ⟶ S)
    [Surjective g] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ S) :
    ∃ (Ω' : Type u) (_ : Field Ω') (_ : IsAlgClosed Ω') (_ : Algebra Ω Ω')
      (y : Spec (.of Ω') ⟶ T), y ≫ g = Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) ≫ x := by
  obtain ⟨z, -⟩ := (Limits.pullback.fst x g).surjective default
  let e := (Limits.pullback x g).fromSpecAlgebraicClosure z
  let : Algebra Ω (AlgebraicClosure ((Limits.pullback x g).residueField z)) :=
    (Spec.preimage (e ≫ Limits.pullback.fst x g)).hom.toAlgebra
  refine ⟨_, inferInstance, inferInstance, this, e ≫ Limits.pullback.snd x g, ?_⟩
  rw [show Spec.map (CommRingCat.ofHom (algebraMap Ω _)) = e ≫ Limits.pullback.fst x g from
    Spec.map_preimage _, Category.assoc, Category.assoc, Limits.pullback.condition]

/-- A scheme morphism is surjective when each geometric point of the target lifts over its
field. -/
theorem Scheme.Hom.surjective_of_geometricPoint_lifts
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (p : Spec (.of K) ⟶ Y),
      ∃ x : Spec (.of K) ⟶ X, x ≫ f = p) : Surjective f := by
  constructor
  intro y
  let K := AlgebraicClosure (Y.residueField y)
  obtain ⟨x, hx⟩ := h K (Y.fromSpecAlgebraicClosure y)
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  exact ⟨x s, by
    rw [← Scheme.Hom.comp_apply, hx, Scheme.fromSpecAlgebraicClosure_apply]⟩

/-- Two ring maps out of the residue field `κ(x)` agree once their spectra agree after
composition with the canonical morphism `Spec κ(x) ⟶ X`. -/
theorem Scheme.eq_of_SpecMap_comp_fromSpecResidueField {X : Scheme.{u}} {x : X}
    {R : CommRingCat.{u}} {a b : X.residueField x ⟶ R}
    (h : Spec.map a ≫ X.fromSpecResidueField x = Spec.map b ≫ X.fromSpecResidueField x) :
    a = b :=
  Spec.map_injective ((cancel_mono _).mp h)

/-- The homomorphism `κ(f x) → κ(x)` induced by a morphism of schemes is an isomorphism if and only
if it is surjective. Here it is written as the homomorphism of residue fields induced by the stalk
map. -/
theorem Scheme.Hom.isIso_residueFieldMap_iff_surjective_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) : IsIso (f.residueFieldMap x) ↔
      Function.Surjective (IsLocalRing.ResidueField.map (f.stalkMap x).hom) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  -- `f.residueFieldMap x` is by definition `IsLocalRing.ResidueField.map` of the stalk map.
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(f.residueFieldMap x).hom.injective, h⟩⟩

/-- A morphism surjective on stalks induces isomorphisms on residue fields. -/
instance Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks {X Y : Scheme.{u}}
    (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) : IsIso (f.residueFieldMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ((f.residueDegree_eq_one_iff x).mp
      (f.residueDegree_eq_one_of_surjectiveOnStalks x))

/-- A morphism inducing an isomorphism of residue fields at `x` lifts the inclusion
`Spec κ(y) ⟶ Y` of the point `y = f x`. This holds at every point for a morphism surjective on
stalks, for instance a preimmersion
(`AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks`). It is the converse
of `AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_comp_eq_fromSpecResidueField`. -/
theorem Scheme.Hom.exists_comp_eq_fromSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y)
    {x : X} {y : Y} (h : f x = y) [IsIso (f.residueFieldMap x)] :
    ∃ s : Spec (Y.residueField y) ⟶ X, s ≫ f = Y.fromSpecResidueField y := by
  subst h
  refine ⟨Spec.map (inv (f.residueFieldMap x)) ≫ X.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc,
    IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

/-- If a composite preserves the residue field at a point, the second morphism preserves
the residue field at the image point. In particular, this cancels an open immersion from
a composite. -/
theorem Scheme.Hom.isIso_residueFieldMap_of_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    [IsIso ((f ≫ g).residueFieldMap x)] : IsIso (g.residueFieldMap (f x)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(g.residueFieldMap (f x)).hom.injective, ?_⟩
  have h := (ConcreteCategory.bijective_of_isIso ((f ≫ g).residueFieldMap x)).surjective
  rw [Scheme.residueFieldMap_comp] at h
  -- Identify the source fields at (f ≫ g) x and g (f x), so function cancellation applies.
  change Function.Surjective ((f.residueFieldMap x).hom ∘
    (g.residueFieldMap (f x)).hom) at h
  exact h.of_comp_left (f.residueFieldMap x).hom.injective

open IsLocalRing in
/-- A lift of a morphism `Spec A ⟶ X` inducing an isomorphism of residue fields passes through a
point with unchanged residue field: if `A` is local, `φ : 𝒪_{X,x} → A` is a local homomorphism
inducing an isomorphism of residue fields, and `s : Spec A ⟶ U` lifts the morphism
`Spec A ⟶ X` given by `φ` along `f`, then `s` maps the closed point to a preimage of `x` at which
`f` induces an isomorphism of residue fields. -/
theorem Scheme.Hom.isIso_residueFieldMap_of_lift {X U : Scheme.{u}} (f : U ⟶ X) {x : X}
    {A : Type u} [CommRing A] [IsLocalRing A] (φ : X.presheaf.stalk x ⟶ CommRingCat.of A)
    [IsLocalHom φ.hom]
    (hφ : Function.Bijective (ResidueField.map φ.hom)) (s : Spec (.of A) ⟶ U)
    (hs : s ≫ f = Spec.map φ ≫ X.fromSpecStalk x) :
    f (s (closedPoint A)) = x ∧ IsIso (f.residueFieldMap (s (closedPoint A))) := by
  -- Read off the point and the local homomorphism of `s ≫ f` from `Spec A`.
  have h : SpecToEquivOfLocalRing X (.of A) (s ≫ f) = ⟨x, φ, ‹_›⟩ := by
    rw [← Equiv.eq_symm_apply, SpecToEquivOfLocalRing_symm_apply]
    exact hs
  obtain ⟨hx, hφ'⟩ := SpecToEquivOfLocalRing_eq_iff.mp h
  -- The components of `SpecToEquivOfLocalRing` are by definition the image of the closed point
  -- and `stalkClosedPointTo`; the identification of stalks is along `(s ≫ f) c = f (s c)`.
  change f (s (closedPoint A)) = x at hx
  subst hx
  change Scheme.stalkClosedPointTo (s ≫ f) =
    (X.presheaf.stalkCongr (.refl (f (s (closedPoint A))))).hom ≫ φ at hφ'
  rw [Scheme.stalkClosedPointTo_comp, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at hφ'
  -- `κ(f (s c)) → κ(s c) → κ(A)` is the bijection induced by `φ`.
  have key (y) : ResidueField.map (Scheme.stalkClosedPointTo s).hom
      (f.residueFieldMap (s (closedPoint A)) y) = ResidueField.map φ.hom y := by
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
    -- `f.residueFieldMap` is by definition the map of residue fields induced by `f.stalkMap`.
    change ResidueField.map _ (ResidueField.map _ (IsLocalRing.residue _ y)) =
      ResidueField.map _ (IsLocalRing.residue _ y)
    rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue,
      ← CommRingCat.comp_apply, hφ']
  refine ⟨rfl, (ConcreteCategory.isIso_iff_bijective _).mpr ⟨RingHom.injective _, ?_⟩⟩
  refine Function.Surjective.of_comp_left (f := ResidueField.map
    (Scheme.stalkClosedPointTo s).hom) (fun z ↦ ?_) (RingHom.injective _)
  obtain ⟨y, rfl⟩ := hφ.2 z
  exact ⟨y, key y⟩

namespace Scheme.Pullback

open Limits

variable {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}

/-- Tensoring with an unchanged residue field leaves the other residue field unchanged. -/
instance Triplet.isIso_tensorInl (T : Triplet f g) [IsIso (g.residueFieldMap T.y)] :
    IsIso T.tensorInl := by
  -- Expose the pushout inclusion so that stability of isomorphisms under pushout applies.
  dsimp only [Triplet.tensorInl, Triplet.tensor]
  infer_instance

/-- If the residue field of `y` is unchanged over the base, a pair `(x, y)` has at most one
lift to the fibre product. -/
theorem eq_of_fst_eq_snd_eq_of_isIso {z z' : ↑(pullback f g)}
    (hx : pullback.fst f g z = pullback.fst f g z')
    (hy : pullback.snd f g z = pullback.snd f g z')
    [IsIso (g.residueFieldMap (pullback.snd f g z'))] : z = z' := by
  let T := Triplet.ofPoint z'
  have : IsIso (g.residueFieldMap T.y) := by
    rw [show T.y = _ from Triplet.ofPoint_y z']
    infer_instance
  have : Subsingleton (Spec T.tensor) :=
    (Scheme.homeoOfIso (asIso (Spec.map T.tensorInl))).injective.subsingleton
  have H (T' : Triplet f g) (p : Spec T'.tensor) (hT : T' = T) :
      T'.SpecTensorTo p = z' := by
    subst T'
    exact (congrArg T.SpecTensorTo (Subsingleton.elim p (SpecOfPoint z'))).trans
      (SpecTensorTo_SpecOfPoint z')
  exact (SpecTensorTo_SpecOfPoint z).symm.trans
    (H _ (SpecOfPoint z) (Triplet.ext hx hy))

/-- Base change by a point with unchanged residue field preserves the residue field at every
point above it. No finiteness or étaleness hypothesis is needed. -/
theorem isIso_residueFieldMap_fst (z : ↑(pullback f g))
    [IsIso (g.residueFieldMap (pullback.snd f g z))] :
    IsIso ((pullback.fst f g).residueFieldMap z) := by
  let T := Triplet.ofPoint z
  have : IsIso (g.residueFieldMap T.y) := by
    rw [show T.y = _ from Triplet.ofPoint_y z]
    infer_instance
  have : SurjectiveOnStalks (T.SpecTensorTo ≫ pullback.fst f g) := by
    rw [T.specTensorTo_fst]
    infer_instance
  have : SurjectiveOnStalks T.SpecTensorTo := .of_comp _ (pullback.fst f g)
  have h := T.SpecTensorTo.isIso_residueFieldMap_of_comp (pullback.fst f g) (SpecOfPoint z)
  have hz : T.SpecTensorTo (SpecOfPoint z) = z := SpecTensorTo_SpecOfPoint z
  rwa [hz] at h

/-- If `f` preserves the residue field at `pullback.fst f g z`, then its base change
`pullback.snd f g` along `g` preserves the residue field at `z`: the mirror image of
`isIso_residueFieldMap_fst`. -/
theorem isIso_residueFieldMap_snd (z : ↑(pullback f g))
    [IsIso (f.residueFieldMap (pullback.fst f g z))] :
    IsIso ((pullback.snd f g).residueFieldMap z) := by
  have : IsIso (f.residueFieldMap (pullback.snd g f ((pullbackSymmetry f g).hom z))) := by
    rw [show pullback.snd g f ((pullbackSymmetry f g).hom z) = pullback.fst f g z by
      rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_snd]]
    infer_instance
  have := isIso_residueFieldMap_fst (f := g) (g := f) ((pullbackSymmetry f g).hom z)
  have h : IsIso (((pullbackSymmetry f g).hom ≫ pullback.fst g f).residueFieldMap z) := by
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' this inferInstance
  rwa [pullbackSymmetry_hom_comp_fst] at h

end Scheme.Pullback

section FromSpecResidueField

variable {X : Scheme.{u}} (x : X)

/-- Every point of a scheme is the image of the point of the spectrum of a field, for instance of
its residue field. -/
lemma Scheme.exists_specField_apply_eq :
    ∃ (K : Type u) (_ : Field K) (p : Spec (.of K) ⟶ X) (s : Spec (.of K)), p s = x :=
  ⟨X.residueField x, inferInstance, X.fromSpecResidueField x, IsLocalRing.closedPoint _,
    X.fromSpecResidueField_apply x _⟩

omit x in
/-- **A family of morphisms covers a scheme if every field-valued point factors through a member**
of the family. -/
theorem Scheme.exists_mem_range_of_forall_field {ι : Type*} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ X)
    (h : ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ X), ∃ i, ∃ q : Spec (.of K) ⟶ Y i,
      q ≫ f i = p) (x : X) :
    ∃ i, x ∈ Set.range (f i) := by
  obtain ⟨K, _, p, s, rfl⟩ := exists_specField_apply_eq x
  obtain ⟨i, q, rfl⟩ := h K p
  exact ⟨i, q s, (Scheme.Hom.comp_apply q (f i) s).symm⟩

/-- The closed point of `Spec κ(x)` maps to `x`, so it lies over every open containing `x`. -/
lemma Scheme.fromSpecResidueField_closedPoint_mem {V : X.Opens} (hx : x ∈ V) :
    X.fromSpecResidueField x (IsLocalRing.closedPoint (X.residueField x)) ∈ V := by
  convert hx using 1
  exact Scheme.fromSpecResidueField_apply x (IsLocalRing.closedPoint (X.residueField x))

/-- The inverse image of an open containing `x` under `Spec κ(x) ⟶ X` is everything. -/
lemma Scheme.fromSpecResidueField_preimage_eq_top {V : X.Opens} (hx : x ∈ V) :
    X.fromSpecResidueField x ⁻¹ᵁ V = ⊤ :=
  Scheme.preimage_eq_top_of_closedPoint_mem _ (fromSpecResidueField_closedPoint_mem x hx)

/-- On an open `V` containing `x`, the morphism `Spec κ(x) ⟶ X` sends a function to its value at
`x`, as a global function on `Spec κ(x)`. -/
lemma Scheme.fromSpecResidueField_appLE {V : X.Opens} (hx : x ∈ V)
    (h : (⊤ : (Spec (X.residueField x)).Opens) ≤ X.fromSpecResidueField x ⁻¹ᵁ V) :
    (X.fromSpecResidueField x).appLE V ⊤ h =
      X.evaluation V x hx ≫ (Scheme.ΓSpecIso (X.residueField x)).inv := by
  have hV := fromSpecResidueField_closedPoint_mem x hx
  have : IsLocalHom (X.residue x).hom := inferInstanceAs (IsLocalHom (IsLocalRing.residue _))
  -- `Spec κ(x) ⟶ X` is `Spec κ(x) ⟶ Spec 𝒪_{X,x} ⟶ X`, whose action on sections near the
  -- closed point is computed by Mathlib's `Scheme.germ_stalkClosedPointTo`.
  rw [Iso.eq_comp_inv, ← X.germ_residue x hx,
    ← Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (X.residue x) V hV]
  refine Eq.trans ?_ (Scheme.germ_stalkClosedPointTo
    (Spec.map (X.residue x) ≫ X.fromSpecStalk x) V hV).symm
  rw [Scheme.Hom.appLE, Category.assoc, Iso.trans_hom, Functor.mapIso_hom]
  congr 2

/-- For an open `V` containing `x`, the functions on `ι⁻¹ V = Spec κ(x)` are `κ(x)`, where
`ι : Spec κ(x) ⟶ X`. -/
noncomputable def Scheme.residueFieldSectionsIso {V : X.Opens} (hx : x ∈ V) :
    Γ(Spec (X.residueField x), X.fromSpecResidueField x ⁻¹ᵁ V) ≅ X.residueField x :=
  ((Spec (X.residueField x)).presheaf.mapIso
    (eqToIso (fromSpecResidueField_preimage_eq_top x hx)).op).symm ≪≫
    Scheme.ΓSpecIso (X.residueField x)

/-- The inverse of `Scheme.residueFieldSectionsIso` is restriction from `⊤` to `ι⁻¹ V`. -/
lemma Scheme.residueFieldSectionsIso_inv {V : X.Opens} (hx : x ∈ V) :
    (X.residueFieldSectionsIso x hx).inv = (Scheme.ΓSpecIso (X.residueField x)).inv ≫
      (Spec (X.residueField x)).presheaf.map (homOfLE le_top).op := by
  rw [residueFieldSectionsIso, Iso.trans_inv]
  rfl

/-- The identifications `Scheme.residueFieldSectionsIso` commute with restriction. -/
@[reassoc (attr := simp)]
lemma Scheme.residueFieldSectionsIso_map {U V : X.Opens} (hU : x ∈ U) (hV : x ∈ V)
    (j : X.fromSpecResidueField x ⁻¹ᵁ U ⟶ X.fromSpecResidueField x ⁻¹ᵁ V) :
    (Spec (X.residueField x)).presheaf.map j.op ≫ (X.residueFieldSectionsIso x hU).hom =
      (X.residueFieldSectionsIso x hV).hom := by
  rw [residueFieldSectionsIso, residueFieldSectionsIso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc]
  rfl

/-- On an open `V` containing `x`, the morphism `ι : Spec κ(x) ⟶ X` acts on sections by
evaluation at `x`. -/
@[reassoc (attr := simp)]
lemma Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom {V : X.Opens} (hx : x ∈ V) :
    (X.fromSpecResidueField x).app V ≫ (X.residueFieldSectionsIso x hx).hom =
      X.evaluation V x hx := by
  rw [← Iso.eq_comp_inv, residueFieldSectionsIso_inv, ← Category.assoc,
    ← fromSpecResidueField_appLE x hx (fromSpecResidueField_preimage_eq_top x hx).ge,
    Scheme.Hom.appLE_map]
  rfl

end FromSpecResidueField

end AlgebraicGeometry

namespace RingHom

open AlgebraicGeometry

universe u

/-- For a ring map `φ : R →+* S` and a point `x` of `Spec S`, the residue field map of
`Spec.map φ` at `x` is an isomorphism iff the induced map `κ(p) → κ(x)` is bijective, where
`p = φ⁻¹ x` is the image point. -/
theorem isIso_SpecMap_residueFieldMap_iff {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : Spec (.of S)) (p : Ideal R) [p.IsPrime] (hp : p = x.asIdeal.comap φ) :
    haveI := x.isPrime
    IsIso ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap x) ↔
      Function.Bijective (Ideal.ResidueField.map p x.asIdeal φ hp) := by
  have := x.isPrime
  -- The residue field isomorphisms of `Spec R` are indexed by the image point, which is
  -- `x.asIdeal.comap φ` by `Spec.map_apply`.
  have hp' : p = ((Spec.map (CommRingCat.ofHom φ)) x).asIdeal :=
    hp.trans (congrArg PrimeSpectrum.asIdeal (Spec.map_apply (CommRingCat.ofHom φ) x)).symm
  subst hp'
  -- Up to the residue field isomorphisms, the residue field map is `Ideal.ResidueField.map`.
  have key : (Spec.map (CommRingCat.ofHom φ)).residueFieldMap x =
      (Scheme.Spec.residueFieldIso (.of R) _).hom ≫
        CommRingCat.ofHom (Ideal.ResidueField.map _ x.asIdeal φ hp) ≫
        (Scheme.Spec.residueFieldIso (.of S) x).inv := by
    ext y
    obtain ⟨a, rfl⟩ := (Spec (.of R)).residue_surjective _ y
    have h := congr($(Scheme.residue_residueFieldMap (Spec.map (CommRingCat.ofHom φ)) x) a)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
    exact h.trans (congrArg (IsLocalRing.residue _)
      (Scheme.localRingHom_comp_stalkIso_apply (CommRingCat.ofHom φ) x a).symm)
  rw [key, isIso_comp_left_iff, isIso_comp_right_iff, ConcreteCategory.isIso_iff_bijective]
  rfl

/-- For a homomorphism of fields `φ : k →+* K`, the residue field map of `Spec K ⟶ Spec k` at the
point of `Spec K` is an isomorphism iff `φ` is surjective. -/
theorem isIso_SpecMap_residueFieldMap_iff_surjective {k K : Type u} [Field k] [Field K]
    (φ : k →+* K) (x : Spec (.of K)) :
    IsIso ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap x) ↔ Function.Surjective φ := by
  have := x.isPrime
  rw [φ.isIso_SpecMap_residueFieldMap_iff x _ rfl,
    ← Function.Bijective.of_comp_iff _ (Ideal.algEquivResidueFieldOfField _).bijective]
  -- Both residue fields are the fields themselves, through their algebra maps.
  have hc : ⇑(Ideal.ResidueField.map _ x.asIdeal φ rfl) ∘
      ⇑(Ideal.algEquivResidueFieldOfField (x.asIdeal.comap φ)) =
        ⇑(Ideal.algEquivResidueFieldOfField x.asIdeal) ∘ φ :=
    funext fun r ↦ Ideal.ResidueField.map_algebraMap _ _ _ _ r
  rw [hc, Function.Bijective.of_comp_iff' (Ideal.algEquivResidueFieldOfField _).bijective]
  exact and_iff_right φ.injective

end RingHom

namespace AlgebraicGeometry

universe u

/-- The residue-field spectrum at a point of an affine open is the spectrum of the residue
field of its corresponding prime ideal in the coordinate ring. -/
noncomputable def IsAffineOpen.specResidueFieldIso {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    Spec (S.residueField (hU.fromSpec p)) ≅ Spec (.of p.asIdeal.ResidueField) :=
  haveI := hU.isOpenImmersion_fromSpec
  -- State the point as a point of the spectrum for residue-field instance search.
  let q : Spec (.of Γ(S, U)) := p
  (Scheme.Spec.mapIso (asIso (hU.fromSpec.residueFieldMap q)).op).symm ≪≫
    Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (.of Γ(S, U)) p).symm.op

/-- The comparison of residue-field spectra over an affine chart commutes with the maps to
the ambient scheme. -/
@[reassoc (attr := simp)]
theorem IsAffineOpen.specResidueFieldIso_hom_comp_fromSpec {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    (hU.specResidueFieldIso p).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField)) ≫ hU.fromSpec =
      S.fromSpecResidueField (hU.fromSpec p) := by
  have := hU.isOpenImmersion_fromSpec
  let q : Spec (.of Γ(S, U)) := p
  let e := Scheme.Spec.mapIso (asIso (hU.fromSpec.residueFieldMap q)).op
  simp only [specResidueFieldIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  refine (congrArg (e.inv ≫ ·) (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField_assoc
    (.of Γ(S, U)) p hU.fromSpec)).trans ?_
  exact e.inv_comp_eq.2
    (hU.fromSpec.SpecMap_residueFieldMap_fromSpecResidueField p).symm

/-- The inverse comparison of residue-field spectra also commutes with the maps to the
ambient scheme. -/
@[reassoc (attr := simp)]
theorem IsAffineOpen.specResidueFieldIso_inv_comp_fromSpecResidueField
    {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) :
    (hU.specResidueFieldIso p).inv ≫ S.fromSpecResidueField (hU.fromSpec p) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField)) ≫ hU.fromSpec :=
  (hU.specResidueFieldIso p).inv_comp_eq.2 (hU.specResidueFieldIso_hom_comp_fromSpec p).symm

/-- The map `Spec R ⟶ U ⊆ S` induced by the structure map of a `Γ(S, U)`-algebra `R` on an
affine open `U` induces an isomorphism of residue fields at a point `u` as soon as the induced map
`κ(p) → κ(u)` is bijective, where `u` lies over the prime `p` of `Γ(S, U)` corresponding to `s`. -/
theorem IsAffineOpen.isIso_residueFieldMap_spec_algebraMap_comp_fromSpec {S : Scheme.{u}}
    {U : S.Opens} (hU : IsAffineOpen U) {s : S} (hs : s ∈ U) (R : Type u) [CommRing R]
    [Algebra Γ(S, U) R] (u : Spec ↧R)
    [u.asIdeal.LiesOver (hU.primeIdealOf ⟨s, hs⟩).asIdeal]
    (hres : haveI := u.isPrime
      Function.Bijective (Ideal.ResidueField.mapₐ (hU.primeIdealOf ⟨s, hs⟩).asIdeal
        u.asIdeal (Algebra.ofId _ _) (u.asIdeal.over_def _))) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R)) ≫ hU.fromSpec).residueFieldMap
      u) := by
  have := u.isPrime
  -- The residue field map of the open immersion `hU.fromSpec` is an isomorphism, and that of
  -- `Spec R ⟶ Spec Γ(S, U)` is one by `hres`.
  have := ((algebraMap Γ(S, U) R).isIso_SpecMap_residueFieldMap_iff u _
    (u.asIdeal.over_def _)).mpr hres
  rw [Scheme.residueFieldMap_comp]
  have h₁ : IsIso (hU.fromSpec.residueFieldMap
    ((Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R))) u)) := inferInstance
  exact IsIso.comp_isIso' h₁ this

/-- On an affine open `U` around `x`, the canonical point `Spec κ(x) ⟶ X` is induced by the
evaluation `Γ(X, U) ⟶ κ(x)` at `x`. -/
@[reassoc (attr := simp)]
theorem IsAffineOpen.SpecMap_evaluation_fromSpec {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Spec.map (X.evaluation U x hx) ≫ hU.fromSpec = X.fromSpecResidueField x := by
  rw [Scheme.fromSpecResidueField, ← hU.fromSpecStalk_eq_fromSpecStalk hx,
    IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc, Scheme.germ_residue]

/-- Evaluation on an affine open is essentially of finite type: it is the composite of the
localization at the point and the residue field quotient. -/
theorem IsAffineOpen.essFiniteType_evaluation {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) : (X.evaluation U x hx).hom.EssFiniteType := by
  rw [← X.germ_residue, CommRingCat.hom_comp]
  refine .comp ?_ (RingHom.FiniteType.of_surjective _ (X.residue_surjective _)).essFiniteType
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  rw [← TopCat.Presheaf.stalk_open_algebraMap X.presheaf (⟨x, hx⟩ : U),
    RingHom.essFiniteType_algebraMap]
  exact .of_isLocalization _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl

/-- For a morphism `f : X ⟶ Y` locally of finite type, the extension `κ(f x) ⟶ κ(x)` of residue
fields is essentially of finite type, that is, `κ(x)` is finitely generated as a field over
`κ(f x)`. -/
theorem Scheme.Hom.essFiniteType_residueFieldMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (x : X) : (f.residueFieldMap x).hom.EssFiniteType :=
  (LocallyOfFiniteType.stalkMap f x).residueFieldMap

/-- The functions on an affine open `U` around `x` generate the residue field `κ(x)` as a field:
every element of `κ(x)` is a quotient of values at `x` of functions on `U`. This holds because the
stalk at `x` is a localization of `Γ(X, U)`. -/
theorem IsAffineOpen.closure_range_evaluation {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Subfield.closure (Set.range (X.evaluation U x hx).hom) = ⊤ := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨t, rfl⟩ := X.residue_surjective x z
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl t
  have hb := IsLocalization.map_units (X.presheaf.stalk x) b
  rw [TopCat.Presheaf.stalk_open_algebraMap X.presheaf (⟨x, hx⟩ : U)] at hab hb
  have hab' := congr((X.residue x).hom $hab)
  rw [map_mul] at hab'
  simp only [← CommRingCat.comp_apply, Scheme.germ_residue] at hab'
  have hb' : (X.evaluation U x hx).hom b ≠ 0 := by
    rw [← Scheme.germ_residue, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (hb.map (X.residue x).hom).ne_zero
  rw [eq_div_of_mul_eq hb' hab']
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

/-- If the canonical point `Spec κ(x) ⟶ X` factors as `Q ≫ σ` through a morphism `σ : W ⟶ X`, then
`σ` induces an isomorphism from `κ(x)` onto the residue field of `W` at the image `w` of `Q`. -/
theorem Scheme.Hom.isIso_residueFieldMap_of_comp_eq_fromSpecResidueField {W X : Scheme.{u}}
    (σ : W ⟶ X) {x : X} (Q : Spec (.of (X.residueField x)) ⟶ W)
    (hQ : Q ≫ σ = X.fromSpecResidueField x) :
    IsIso (σ.residueFieldMap (Q (IsLocalRing.closedPoint (X.residueField x)))) := by
  -- The canonical point is a preimmersion, hence surjective on stalks, so it preserves residue
  -- fields; cancel `Q` from the composite.
  have : IsIso ((Q ≫ σ).residueFieldMap (IsLocalRing.closedPoint _)) := by
    rw [hQ]
    exact (X.fromSpecResidueField x).isIso_residueFieldMap_of_surjectiveOnStalks _
  exact Scheme.Hom.isIso_residueFieldMap_of_comp Q σ _

end AlgebraicGeometry
