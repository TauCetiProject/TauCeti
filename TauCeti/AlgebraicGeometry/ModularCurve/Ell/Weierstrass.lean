/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Geom

/-!
# Weierstrass equations in the category of elliptic curves

An elliptic Weierstrass equation over `R` gives an object of `Ell/Spec R` over the identity
(`toEllObj`). Changes of variables induce isomorphisms of these objects
(`toEllObjVariableChangeIso`). Every arrow between them comes from a unique change of variables
(`EllObj.Hom.existsUnique_variableChange_of_toEllObj_hom`). The formulas for the isomorphism and
its inverse identify their maps on total spaces with the maps on projective models. In particular a
change of variables carrying an equation to itself induces the identity only if it is trivial
(`eqToHom_comp_toEllObjVariableChangeIso_hom_eq_id_iff`).

An elliptic Weierstrass equation over a `K`-algebra `A` gives an object of `Ell/Spec K` with base
`Spec A` (`toEllObjOver`), and base change along a homomorphism of `K`-algebras gives an arrow
(`toEllObjOverMap`), compatibly with composition. For an `A`-algebra `B` the object of the base
change of the equation to `B` is isomorphic to the base change of the object along `Spec B ⟶ Spec A`
(`toEllObjOverBaseChangeIso`).

More generally, an equation `W` over `A` with any morphism `Spec A ⟶ B` gives an object of `Ell/B`.
An arrow between two such objects over `Spec φ` is a change of variables `C` with `C • W.map φ = V`
(`EllObj.equationArrow`, `EllObj.Hom.existsUnique_eq_equationArrow`). Every chart of the curve of an
object `X` of `Ell/B` gives an arrow to `X` from the curve of its equation (`EllObj.chartArrow`), so
that the objects given by equations cover every object.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4, for `Ell`.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1,
  for changes of Weierstrass coordinates.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

-- Arrows below need the base and the total space to reduce to Spec R and the Weierstrass model.
/-- The elliptic curve of a Weierstrass equation over the identity of `Spec R`. -/
@[simps]
noncomputable abbrev toEllObj : EllObj (Spec (.of R)) :=
  ⟨_, 𝟙 _, W.toEllipticCurveGeom⟩

/-- Equal Weierstrass equations have equal objects of `Ell/Spec R`. -/
theorem toEllObj_congr {V W : WeierstrassCurve R} [V.IsElliptic] [W.IsElliptic] (h : V = W) :
    V.toEllObj = W.toEllObj := by
  subst h
  rfl

variable (C : VariableChange R)

/-- The pointed isomorphism from the transformed equation to the original in `Ell/Spec R`, given on
total spaces by `toEllipticCurveGeomVariableChangeIso`. -/
noncomputable def toEllObjVariableChangeIso : (C • W).toEllObj ≅ W.toEllObj :=
  EllObj.isoOfPointedIso (𝟙 _) (toEllipticCurveGeomVariableChangeIso rfl) (by simp) (by simp)

/-- On projective models the isomorphism is the usual coordinate substitution. -/
@[reassoc (attr := simp)]
theorem toEllObjVariableChangeIso_hom_total :
    (W.toEllObjVariableChangeIso C).hom.total ≫ W.toEllipticCurveGeomIso.hom =
      (C • W).toEllipticCurveGeomIso.hom ≫ (W.projModelVariableChangeIso C).hom := by
  simp [toEllObjVariableChangeIso]

/-- On projective models the inverse isomorphism undoes the coordinate substitution. -/
@[reassoc (attr := simp)]
theorem toEllObjVariableChangeIso_inv_total :
    (W.toEllObjVariableChangeIso C).inv.total ≫ (C • W).toEllipticCurveGeomIso.hom =
      W.toEllipticCurveGeomIso.hom ≫ (W.projModelVariableChangeIso C).inv := by
  apply (cancel_mono (W.projModelVariableChangeIso C).hom).mp
  rw [Category.assoc, ← toEllObjVariableChangeIso_hom_total,
    ← Category.assoc, ← EllObj.comp_total]
  simp

/-- On projective models, the identification of the objects of equal Weierstrass equations is the
identification of their models. -/
private theorem eqToHom_total_comp_toEllipticCurveGeomIso_hom {V W : WeierstrassCurve R}
    [V.IsElliptic] [W.IsElliptic] (h : V = W) :
    (eqToHom (toEllObj_congr h)).total ≫ W.toEllipticCurveGeomIso.hom =
      V.toEllipticCurveGeomIso.hom ≫ eqToHom (congrArg projModel h) := by
  subst h
  simp

/-- The identity change of variables induces the identity in `Ell/Spec R`, up to `1 • W = W`. -/
@[simp]
theorem toEllObjVariableChangeIso_one :
    W.toEllObjVariableChangeIso 1 = eqToIso (toEllObj_congr (one_smul _ W)) := by
  refine Iso.ext (EllObj.hom_ext ((cancel_mono W.toEllipticCurveGeomIso.hom).mp ?_))
  rw [toEllObjVariableChangeIso_hom_total, projModelVariableChangeIso_one, eqToIso.hom,
    eqToIso.hom, eqToHom_total_comp_toEllipticCurveGeomIso_hom (one_smul _ W)]

/-! ### Equations over a `K`-algebra -/

section Algebra

variable (K : Type u) [CommRing K] {A : Type u} [CommRing A] [Algebra K A]

/-- The elliptic curve of a Weierstrass equation over a `K`-algebra `A`, as an object of
`Ell/Spec K` with base `Spec A`. -/
@[simps]
noncomputable abbrev toEllObjOver (W : WeierstrassCurve A) [W.IsElliptic] : EllObj (Spec (.of K)) :=
  ⟨Spec (.of A), Spec.map (CommRingCat.ofHom (algebraMap K A)), W.toEllipticCurveGeom⟩

/-- For `A = K` this is the object `toEllObj` over the identity. -/
@[simp]
theorem toEllObjOver_self (W : WeierstrassCurve A) [W.IsElliptic] :
    W.toEllObjOver A = W.toEllObj := by
  simp [Algebra.algebraMap_self]

end Algebra

end WeierstrassCurve

/-! ### Equations over a base and charts -/

namespace TauCeti.AlgebraicGeometry.EllObj

open WeierstrassCurve

noncomputable section

variable {B : Scheme.{u}}

/-- **The arrow of a chart.** A pointed Weierstrass chart `c` of the curve of `X` gives an arrow of
`Ell/B` to `X` from the elliptic curve of the equation of `c`, over the inclusion of the base of `c`
into the base of `X`. -/
def chartArrow (X : EllObj B) (c : PointedWeierstrassChart X.curve.structureMap X.curve.zero) :
    (⟨Spec c.ring, (c.baseIso.inv ≫ c.baseMap) ≫ X.structureMap,
      c.equation.toEllipticCurveGeom⟩ : EllObj B) ⟶ X where
  base := c.baseIso.inv ≫ c.baseMap
  base_structureMap := rfl
  total := c.equation.toEllipticCurveGeomIso.hom ≫ c.modelIso.inv ≫ c.toTotal
  isPullback := c.isPullback_modelIso_inv_toTotal.of_iso c.equation.toEllipticCurveGeomIso.symm
    (.refl _) (.refl _) (.refl _) (by simp) (by simp [Iso.eq_inv_comp]) (by simp) (by simp)
  zero_total := (c.equation.zero_toEllipticCurveGeomIso_hom_assoc _).trans
    c.projModelZero_modelIso_inv_toTotal

@[simp]
theorem chartArrow_base (X : EllObj B)
    (c : PointedWeierstrassChart X.curve.structureMap X.curve.zero) :
    (X.chartArrow c).base = c.baseIso.inv ≫ c.baseMap :=
  (rfl)

@[simp]
theorem chartArrow_total (X : EllObj B)
    (c : PointedWeierstrassChart X.curve.structureMap X.curve.zero) :
    (X.chartArrow c).total =
      c.equation.toEllipticCurveGeomIso.hom ≫ c.modelIso.inv ≫ c.toTotal :=
  (rfl)

variable {A A' : Type u} [CommRing A] [CommRing A'] {W : WeierstrassCurve A} [W.IsElliptic]
  {V : WeierstrassCurve A'} [V.IsElliptic]

/-- The arrow `(V/A') ⟶ (W/A)` of `Ell/B` over `Spec φ` given by a homomorphism `φ : A →+* A'` and a
change of variables `C` with `C • W.map φ = V`. -/
def equationArrow (φ : A →+* A') (C : VariableChange A') (hC : C • W.map φ = V)
    {b : Spec (.of A) ⟶ B} {b' : Spec (.of A') ⟶ B}
    (hb : Spec.map (CommRingCat.ofHom φ) ≫ b = b') :
    (⟨_, b', V.toEllipticCurveGeom⟩ : EllObj B) ⟶ ⟨_, b, W.toEllipticCurveGeom⟩ where
  base := Spec.map (CommRingCat.ofHom φ)
  base_structureMap := hb
  total := V.toEllipticCurveGeomIso.hom ≫ projModelHom φ C hC ≫ W.toEllipticCurveGeomIso.inv
  isPullback := (isPullback_projModelHom φ C hC).of_iso V.toEllipticCurveGeomIso.symm
    W.toEllipticCurveGeomIso.symm (.refl _) (.refl _) (by simp) (by simp [Iso.eq_inv_comp])
    (by simp [Iso.eq_inv_comp]) (by simp)
  zero_total := by simp [reassoc_of% V.zero_toEllipticCurveGeomIso_hom,
    projModelZero_projModelHom_assoc, Iso.comp_inv_eq]

@[simp]
theorem equationArrow_base (φ : A →+* A') (C : VariableChange A') (hC : C • W.map φ = V)
    {b : Spec (.of A) ⟶ B} {b' : Spec (.of A') ⟶ B}
    (hb : Spec.map (CommRingCat.ofHom φ) ≫ b = b') :
    (equationArrow φ C hC hb).base = Spec.map (CommRingCat.ofHom φ) :=
  (rfl)

@[simp]
theorem equationArrow_total (φ : A →+* A') (C : VariableChange A') (hC : C • W.map φ = V)
    {b : Spec (.of A) ⟶ B} {b' : Spec (.of A') ⟶ B}
    (hb : Spec.map (CommRingCat.ofHom φ) ≫ b = b') :
    (equationArrow φ C hC hb).total =
      V.toEllipticCurveGeomIso.hom ≫ projModelHom φ C hC ≫ W.toEllipticCurveGeomIso.inv :=
  (rfl)

/-- The arrow given by the identity and the trivial change of variables is the identity. -/
@[simp]
theorem equationArrow_id {b : Spec (.of A) ⟶ B} (hC : (1 : VariableChange A) • W.map (.id A) = W)
    (hb : Spec.map (CommRingCat.ofHom (.id A)) ≫ b = b) :
    equationArrow (.id A) 1 hC hb = 𝟙 (⟨_, b, W.toEllipticCurveGeom⟩ : EllObj B) :=
  hom_ext (by simp)

/-- **Composition of arrows between equations.** The composite of the arrows given by `(ψ, C')` and
`(φ, C)` is the one given by `(ψ.comp φ, C' * C.map ψ)`. -/
@[reassoc (attr := simp)]
theorem equationArrow_comp {A'' : Type u} [CommRing A''] {U : WeierstrassCurve A''} [U.IsElliptic]
    {φ : A →+* A'} {C : VariableChange A'} (hC : C • W.map φ = V) {ψ : A' →+* A''}
    {C' : VariableChange A''} (hC' : C' • V.map ψ = U) {b : Spec (.of A) ⟶ B}
    {b' : Spec (.of A') ⟶ B} {b'' : Spec (.of A'') ⟶ B}
    (hb : Spec.map (CommRingCat.ofHom φ) ≫ b = b')
    (hb' : Spec.map (CommRingCat.ofHom ψ) ≫ b' = b'') :
    equationArrow ψ C' hC' hb' ≫ equationArrow φ C hC hb =
      equationArrow (ψ.comp φ) (C' * C.map ψ)
        (by rw [mul_smul, ← W.map_map φ ψ, map_variableChange, hC, hC'])
        (by rw [← hb', ← hb, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]) :=
  hom_ext (by simp [projModelHom_comp_assoc hC hC'])

/-- **Arrows between equations are changes of variables.** Every arrow of `Ell/B` from the curve of
`V` to the curve of `W` over `Spec φ` is the one given by a unique change of variables `C` with
`C • W.map φ = V`. -/
theorem Hom.existsUnique_eq_equationArrow {b : Spec (.of A) ⟶ B} {b' : Spec (.of A') ⟶ B}
    (f : (⟨_, b', V.toEllipticCurveGeom⟩ : EllObj B) ⟶ ⟨_, b, W.toEllipticCurveGeom⟩)
    {φ : A →+* A'} (hφ : f.base = Spec.map (CommRingCat.ofHom φ)) :
    ∃! C : VariableChange A', ∃ (hC : C • W.map φ = V)
      (hb : Spec.map (CommRingCat.ofHom φ) ≫ b = b'), f = equationArrow φ C hC hb := by
  have hg := f.isPullback
  have h0 := f.zero_total
  rw [hφ] at hg h0
  obtain ⟨C, ⟨hC, h⟩, hu⟩ := existsUnique_eq_projModelHom
    (g := V.toEllipticCurveGeomIso.inv ≫ f.total ≫ W.toEllipticCurveGeomIso.hom) (φ := φ)
    (hg.of_iso V.toEllipticCurveGeomIso W.toEllipticCurveGeomIso (.refl _) (.refl _)
      (by simp) (by simp) (by simp) (by simp))
    (by rw [← V.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
      reassoc_of% h0, W.zero_toEllipticCurveGeomIso_hom])
  refine ⟨C, ⟨hC, hφ ▸ f.base_structureMap, hom_ext (by simp [← h])⟩, ?_⟩
  rintro C' ⟨hC', hb', h'⟩
  exact hu C' ⟨hC', by simp [h']⟩

end

/-- Over the identity of `Spec R`, the arrow given by a change of variables is the isomorphism
`toEllObjVariableChangeIso`. -/
theorem equationArrow_id_eq_eqToHom_comp_toEllObjVariableChangeIso_hom
    {R : Type u} [CommRing R] {W V : WeierstrassCurve R} [W.IsElliptic]
    [V.IsElliptic] {C : VariableChange R} (h : C • W = V) :
    equationArrow (.id R) C (by rwa [W.map_id]) (b := 𝟙 _) (b' := 𝟙 _) (by simp) =
      eqToHom (toEllObj_congr h.symm) ≫ (W.toEllObjVariableChangeIso C).hom := by
  subst h
  refine hom_ext ((cancel_mono W.toEllipticCurveGeomIso.hom).mp ?_)
  rw [eqToHom_refl, Category.id_comp, toEllObjVariableChangeIso_hom_total, equationArrow_total]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, projModelHom_def,
    projModelBaseChange_id]
  rw [eqToHom_iso_hom_naturality (fun W' : WeierstrassCurve R ↦ W'.projModelVariableChangeIso C)
    W.map_id]
  simp

end TauCeti.AlgebraicGeometry.EllObj

/-! ### Base change of equations over a `K`-algebra -/

namespace WeierstrassCurve

variable {K : Type u} [CommRing K] {A B C : Type u} [CommRing A] [Algebra K A] [CommRing B]
  [Algebra K B] [CommRing C] [Algebra K C] {W : WeierstrassCurve A} [W.IsElliptic]
  {W' : WeierstrassCurve B} [W'.IsElliptic] {W'' : WeierstrassCurve C} [W''.IsElliptic]

/-- The arrow of `Ell/Spec K` given by base change of a Weierstrass equation along a homomorphism
`φ : A → B` of `K`-algebras, that is, the `EllObj.equationArrow` of the trivial change of variables.
The equation `W'` over `B` need only be propositionally equal to `W.map φ`. -/
noncomputable def toEllObjOverMap (φ : A →ₐ[K] B) (h : W' = W.map (φ : A →+* B)) :
    W'.toEllObjOver K ⟶ W.toEllObjOver K :=
  EllObj.equationArrow (φ : A →+* B) 1 (by rw [one_smul, h]) (Spec.map_algHom_comp_map_algebraMap φ)

/-- The arrow of a base change is the one given by the trivial change of variables. -/
theorem toEllObjOverMap_eq_equationArrow (φ : A →ₐ[K] B) (h : W' = W.map (φ : A →+* B)) :
    toEllObjOverMap φ h = EllObj.equationArrow (φ : A →+* B) 1 (by rw [one_smul, h])
      (Spec.map_algHom_comp_map_algebraMap φ) :=
  (rfl)

@[simp]
theorem toEllObjOverMap_base (φ : A →ₐ[K] B) (h : W' = W.map (φ : A →+* B)) :
    (toEllObjOverMap φ h).base = Spec.map (CommRingCat.ofHom (φ : A →+* B)) :=
  EllObj.equationArrow_base _ _ _ _

@[simp]
theorem toEllObjOverMap_total (φ : A →ₐ[K] B) (h : W' = W.map (φ : A →+* B)) :
    (toEllObjOverMap φ h).total = W'.toEllipticCurveGeomIso.hom ≫
      eqToHom (congrArg projModel h) ≫ W.projModelBaseChange (φ : A →+* B) ≫
        W.toEllipticCurveGeomIso.inv := by
  subst h
  simp [toEllObjOverMap]

/-- Base change along the identity is the identity. -/
@[simp]
theorem toEllObjOverMap_id (h : W = W.map (AlgHom.id K A : A →+* A)) :
    toEllObjOverMap (AlgHom.id K A) h = 𝟙 (W.toEllObjOver K) := by
  simp [toEllObjOverMap, AlgHom.id_toRingHom]

/-- Base change along `φ` and then along `ψ` is base change along `ψ.comp φ`. -/
@[reassoc (attr := simp)]
theorem toEllObjOverMap_comp {φ : A →ₐ[K] B} {ψ : B →ₐ[K] C}
    (h : W' = W.map (φ : A →+* B)) (h' : W'' = W'.map (ψ : B →+* C)) :
    toEllObjOverMap ψ h' ≫ toEllObjOverMap φ h =
      toEllObjOverMap (ψ.comp φ) (by rw [h', h, map_map, AlgHom.comp_toRingHom]) := by
  simp [toEllObjOverMap, AlgHom.comp_toRingHom]

section BaseChange

variable (K) (W) [Algebra A B] [IsScalarTower K A B] [Algebra A C] [IsScalarTower K A C]

variable (B) in
/-- The arrow of `Ell/Spec K` from the base change of a Weierstrass equation `W` over `A` to an
`A`-algebra `B` to `W`: the arrow `toEllObjOverMap` of the structure homomorphism `A → B`. -/
noncomputable def toEllObjOverBaseChange :
    (W.map (algebraMap A B)).toEllObjOver K ⟶ W.toEllObjOver K :=
  toEllObjOverMap (IsScalarTower.toAlgHom K A B) (by rw [IsScalarTower.coe_toAlgHom])

/-- The arrow `toEllObjOverBaseChange` is an instance of `toEllObjOverMap`. -/
theorem toEllObjOverBaseChange_def :
    W.toEllObjOverBaseChange K B =
      toEllObjOverMap (IsScalarTower.toAlgHom K A B) (by rw [IsScalarTower.coe_toAlgHom]) :=
  (rfl)

/-- The arrow `toEllObjOverBaseChange` lies over `Spec B ⟶ Spec A`. -/
@[simp]
theorem toEllObjOverBaseChange_base :
    (W.toEllObjOverBaseChange K B).base = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  rw [toEllObjOverBaseChange_def, toEllObjOverMap_base, IsScalarTower.coe_toAlgHom]

/-- On projective models the arrow `toEllObjOverBaseChange` is the base change of the model. -/
@[simp]
theorem toEllObjOverBaseChange_total :
    (W.toEllObjOverBaseChange K B).total =
      (W.map (algebraMap A B)).toEllipticCurveGeomIso.hom ≫
        W.projModelBaseChange (algebraMap A B) ≫ W.toEllipticCurveGeomIso.inv := by
  have h (f : A →+* B) (hf : f = algebraMap A B) :
      eqToHom (by rw [hf]) ≫ W.projModelBaseChange f = W.projModelBaseChange (algebraMap A B) := by
    subst hf
    simp
  rw [toEllObjOverBaseChange_def, toEllObjOverMap_total,
    reassoc_of% h _ (IsScalarTower.coe_toAlgHom K A B)]

variable {K} in
/-- Base change along a homomorphism `φ : B → C` of `A`-algebras is an arrow over `W`. -/
theorem toEllObjOverMap_comp_toEllObjOverBaseChange (φ : B →ₐ[K] C)
    (hφ : (φ : B →+* C).comp (algebraMap A B) = algebraMap A C)
    (h : W.map (algebraMap A C) = (W.map (algebraMap A B)).map (φ : B →+* C)) :
    toEllObjOverMap φ h ≫ W.toEllObjOverBaseChange K B = W.toEllObjOverBaseChange K C := by
  have h' : φ.comp (IsScalarTower.toAlgHom K A B) = IsScalarTower.toAlgHom K A C :=
    AlgHom.ext fun x ↦ RingHom.congr_fun hφ x
  simp only [toEllObjOverBaseChange_def, toEllObjOverMap_comp, h']

variable {T : Over (Spec (.of A))}

/-- Let `T` be a scheme over `Spec A` which is isomorphic to `Spec B` for an `A`-algebra `B`. The
base change of the object `W.toEllObjOver K` to `T` is isomorphic to the object of the base change
of the equation `W` to `B`. -/
noncomputable def toEllObjOverBaseChangeIso (e : Spec (.of B) ≅ T.left)
    (he : e.hom ≫ T.hom = Spec.map (CommRingCat.ofHom (algebraMap A B))) :
    (W.map (algebraMap A B)).toEllObjOver K ≅ (W.toEllObjOver K).baseChangeFunctor.obj T :=
  EllObj.isoBaseChange (W.toEllObjOverBaseChange K B) ≪≫
    (W.toEllObjOver K).baseChangeFunctor.mapIso (Over.isoMk e (by simpa using he))

variable (e : Spec (.of B) ≅ T.left)
  (he : e.hom ≫ T.hom = Spec.map (CommRingCat.ofHom (algebraMap A B)))

/-- The isomorphism `toEllObjOverBaseChangeIso` lies over the given isomorphism of bases. -/
@[simp]
theorem toEllObjOverBaseChangeIso_hom_base :
    (W.toEllObjOverBaseChangeIso K e he).hom.base = e.hom := by
  rw [toEllObjOverBaseChangeIso, Iso.trans_hom, EllObj.comp_base, EllObj.isoBaseChange_hom_base,
    Functor.mapIso_hom, EllObj.baseChangeFunctor_map_base]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact (Category.id_comp _).trans (Over.isoMk_hom_left _ _)

/-- The isomorphism `toEllObjOverBaseChangeIso` is compatible with the arrows to `W`. -/
@[reassoc (attr := simp)]
theorem toEllObjOverBaseChangeIso_hom_comp :
    (W.toEllObjOverBaseChangeIso K e he).hom ≫ (W.toEllObjOver K).baseChangeFunctorHom T =
      W.toEllObjOverBaseChange K B := by
  simp [toEllObjOverBaseChangeIso]

/-- The inverse of `toEllObjOverBaseChangeIso` lies over the inverse isomorphism of bases. -/
@[simp]
theorem toEllObjOverBaseChangeIso_inv_base :
    (W.toEllObjOverBaseChangeIso K e he).inv.base = e.inv := by
  have h := congrArg EllObj.Hom.base (W.toEllObjOverBaseChangeIso K e he).hom_inv_id
  rw [EllObj.comp_base, toEllObjOverBaseChangeIso_hom_base, EllObj.id_base] at h
  exact e.hom_comp_eq_id.mp h

/-- The inverse of `toEllObjOverBaseChangeIso` is compatible with the arrows to `W`. -/
@[reassoc (attr := simp)]
theorem toEllObjOverBaseChangeIso_inv_comp :
    (W.toEllObjOverBaseChangeIso K e he).inv ≫ W.toEllObjOverBaseChange K B =
      (W.toEllObjOver K).baseChangeFunctorHom T := by
  rw [Iso.inv_comp_eq, toEllObjOverBaseChangeIso_hom_comp]

end BaseChange

end WeierstrassCurve

/-! ### Arrows over the identity -/

namespace TauCeti.AlgebraicGeometry.EllObj.Hom

open WeierstrassCurve

variable {R : Type u} [CommRing R] {W V : WeierstrassCurve R} [W.IsElliptic] [V.IsElliptic]

/-- An arrow between Weierstrass objects over the identity fixes the base. -/
@[simp]
theorem toEllObj_hom_base (f : V.toEllObj ⟶ W.toEllObj) : f.base = 𝟙 _ := by
  simpa only [toEllObj_structureMap, Category.comp_id] using f.base_structureMap

/-- Every arrow over the identity between Weierstrass objects in `Ell/Spec R`
is the isomorphism induced by a unique change of variables. -/
theorem existsUnique_variableChange_of_toEllObj_hom (f : V.toEllObj ⟶ W.toEllObj) :
    ∃! C : VariableChange R, ∃ h : C • W = V,
      f = eqToHom (toEllObj_congr h.symm) ≫ (W.toEllObjVariableChangeIso C).hom := by
  have key := existsUnique_eq_equationArrow (φ := .id R) f
    (by rw [f.toEllObj_hom_base, CommRingCat.ofHom_id, Spec.map_id])
  refine (existsUnique_congr fun C ↦ ⟨?_, ?_⟩).mp key
  · rintro ⟨hC, hb, hf⟩
    have h : C • W = V := by rwa [W.map_id] at hC
    exact ⟨h, hf.trans
      (equationArrow_id_eq_eqToHom_comp_toEllObjVariableChangeIso_hom h)⟩
  · rintro ⟨h, hf⟩
    exact ⟨by rwa [W.map_id], by simp, hf.trans
      (equationArrow_id_eq_eqToHom_comp_toEllObjVariableChangeIso_hom h).symm⟩

end TauCeti.AlgebraicGeometry.EllObj.Hom

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

/-- A change of variables `C` with `C • W = W` induces the identity of `W` in `Ell/Spec R` only if
it is trivial. -/
theorem eqToHom_comp_toEllObjVariableChangeIso_hom_eq_id_iff {C : VariableChange R}
    (h : C • W = W) :
    eqToHom (toEllObj_congr h.symm) ≫ (W.toEllObjVariableChangeIso C).hom = 𝟙 W.toEllObj ↔
      C = 1 := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · exact (EllObj.Hom.existsUnique_variableChange_of_toEllObj_hom (𝟙 W.toEllObj)).unique
      ⟨h, hC.symm⟩ ⟨one_smul _ W, by simp⟩
  · rintro rfl
    simp

end WeierstrassCurve
