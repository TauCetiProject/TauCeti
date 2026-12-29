/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Geom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.PrimitiveRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison

/-!
# Weierstrass curves with a multiplicative marking

Fix `N ≥ 1`. A `μ_N`-marked Weierstrass curve over a commutative ring `A`
(`TauCeti.MuMarkedWeierstrassCurve A N`) is an elliptic Weierstrass curve `E` over `A` together with
a closed immersion of group schemes `α : μ_N ↪ E[N]` over `Spec A`. The markings are the level
structures of the multiplicative level problem (`ModuliProblem.multiplicativeLevelEquiv`) on `E`.
Bundling them with an equation makes two operations available, both of them instances of pullback
along a pullback square of elliptic curves (`MuMarkedWeierstrassCurve.pullback`):

* changes of variables act: `C • (E, α)` is `C • E` with the pullback of `α` along `C • E ≅ E`, and
  the orbits are the isomorphism classes of marked curves over `A` which have an equation;
* a ring homomorphism `φ : A →+* B` gives the base change `(E, α).map φ`, functorially in `φ` and
  compatibly with changes of variables.

These generate all pullbacks: the pullback of `(E, α)` along the morphism of curves over `Spec φ`
given by a change of variables `C` is `C • (E, α).map φ`
(`MuMarkedWeierstrassCurve.pullback_eq_smul_map`).

Over a base with a primitive section `ζ` of `μ_N`, a marking is the same as a point of exact order
`N`, the image of `ζ` (`MuMarkedWeierstrassCurve.ofSection`,
`MuMarkedWeierstrassCurve.exists_eq_ofSection`). Over a field this identifies the marked curves with
the pointed curves of exact order `N`, compatibly with changes of variables
(`MuMarkedWeierstrassCurve.ofPoint`, `MuMarkedWeierstrassCurve.ofPoint_bijective`), with base change
(`MuMarkedWeierstrassCurve.map_ofPoint`) and with powers of `ζ`
(`MuMarkedWeierstrassCurve.ofPoint_eq_of_eq_pow`). At level one the marking is no datum: every
elliptic Weierstrass curve has exactly one (`MuMarkedWeierstrassCurve.ofCurve`,
`MuMarkedWeierstrassCurve.eq_of_curve_eq`).

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry WeierstrassCurve
open scoped MonObj
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

universe u

namespace TauCeti

/-- A **`μ_N`-marked Weierstrass curve** over `A`: an elliptic Weierstrass curve `E` over `A`
together with a closed immersion of group schemes `μ_N ↪ E[N]` over `Spec A`. -/
structure MuMarkedWeierstrassCurve (A : Type u) [CommRing A] (N : ℕ) [NeZero N] where
  /-- The underlying Weierstrass curve. -/
  curve : WeierstrassCurve A
  /-- The underlying curve is elliptic. -/
  [isElliptic : curve.IsElliptic]
  /-- The marking `μ_N ⟶ E[N]`. -/
  marking : (mu (Spec (.of A)) N).X ⟶ (curve.toEllipticCurveGeom.torsion N).X
  /-- The marking is a homomorphism of group schemes. -/
  [isMonHom : IsMonHom marking]
  /-- The marking is a closed immersion. -/
  [isClosedImmersion : IsClosedImmersion marking.left]

namespace MuMarkedWeierstrassCurve

attribute [instance] isElliptic isMonHom isClosedImmersion

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D] {N : ℕ} [NeZero N]

/-- Two marked curves are equal when their curves are equal and the transport of the first marking
along this equality is the second marking. -/
theorem ext_eqToHom {X Y : MuMarkedWeierstrassCurve A N} (h : X.curve = Y.curve)
    (hα : X.marking ≫ eqToHom (by simp only [h]) = Y.marking) : X = Y := by
  obtain ⟨W, α⟩ := X
  obtain ⟨W', α'⟩ := Y
  dsimp only at h hα
  subst h
  simp_all

/-- Marked curves with the same underlying curve are equal exactly when their markings are. This is
`MuMarkedWeierstrassCurve.mk.injEq` without the heterogeneous equality. -/
theorem mk_inj {W : WeierstrassCurve A} [W.IsElliptic]
    {α β : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X} [IsMonHom α]
    [IsClosedImmersion α.left] [IsMonHom β] [IsClosedImmersion β.left] :
    (⟨W, α⟩ : MuMarkedWeierstrassCurve A N) = ⟨W, β⟩ ↔ α = β := by
  simp

-- `pullback` and `ofSection` are exposed since the statements about their markings, such as
-- `pullback_marking`, `pullback_pullback` and `comp_ofSection_marking`, are well typed only if the
-- underlying curve of the result unfolds to the given curve. For the same reason the proofs below
-- that compose pullbacks identify `(X.pullback W hg h0).curve` with `W` by unfolding: a rewrite
-- with `pullback_curve` would change the types of the markings.
/-- **Pullback of a marked curve** along a morphism `g : E' ⟶ E` of elliptic curves which forms a
pullback square over `f : Spec B ⟶ Spec A` and carries zero to zero. Both changes of variables and
base change along a ring homomorphism are of this form. -/
@[expose] noncomputable def pullback (X : MuMarkedWeierstrassCurve A N) (W : WeierstrassCurve B)
    [W.IsElliptic] {g : W.toEllipticCurveGeom.carrier ⟶ X.curve.toEllipticCurveGeom.carrier}
    {f : Spec (.of B) ⟶ Spec (.of A)}
    (hg : IsPullback g W.toEllipticCurveGeom.structureMap X.curve.toEllipticCurveGeom.structureMap
      f) (h0 : W.toEllipticCurveGeom.zero ≫ g = f ≫ X.curve.toEllipticCurveGeom.zero) :
    MuMarkedWeierstrassCurve B N where
  curve := W
  marking := EllipticCurveGeom.muHomPullback N hg h0 X.marking

section Pullback

variable (X : MuMarkedWeierstrassCurve A N) {W W' : WeierstrassCurve B} [W.IsElliptic]
  [W'.IsElliptic] {g : W.toEllipticCurveGeom.carrier ⟶ X.curve.toEllipticCurveGeom.carrier}
  {g' : W'.toEllipticCurveGeom.carrier ⟶ X.curve.toEllipticCurveGeom.carrier}
  {f f' : Spec (.of B) ⟶ Spec (.of A)}
  (hg : IsPullback g W.toEllipticCurveGeom.structureMap X.curve.toEllipticCurveGeom.structureMap f)
  (h0 : W.toEllipticCurveGeom.zero ≫ g = f ≫ X.curve.toEllipticCurveGeom.zero)
  (hg' : IsPullback g' W'.toEllipticCurveGeom.structureMap
    X.curve.toEllipticCurveGeom.structureMap f')
  (h0' : W'.toEllipticCurveGeom.zero ≫ g' = f' ≫ X.curve.toEllipticCurveGeom.zero)

@[simp]
theorem pullback_curve : (X.pullback W hg h0).curve = W := (rfl)

/-- The marking of the pullback is the base change of the marking. -/
theorem pullback_marking : (X.pullback W hg h0).marking =
    EllipticCurveGeom.muHomPullback N hg h0 X.marking := (rfl)

/-- The pullback of a marked curve depends only on the curve `W` and the morphism of projective
models, which determines the morphism of bases. -/
theorem pullback_congr (h : W = W')
    (h' : W.toEllipticCurveGeomIso.inv ≫ g ≫ X.curve.toEllipticCurveGeomIso.hom =
      eqToHom (congrArg projModel h) ≫ W'.toEllipticCurveGeomIso.inv ≫ g' ≫
        X.curve.toEllipticCurveGeomIso.hom) :
    X.pullback W hg h0 = X.pullback W' hg' h0' := by
  subst h
  rw [eqToHom_refl, Category.id_comp, cancel_epi, cancel_mono] at h'
  subst h'
  obtain rfl : f = f' := by
    simpa only [Category.assoc, EllipticCurveGeom.zero_comp, Category.comp_id] using
      congr($(h0.symm.trans h0') ≫ X.curve.toEllipticCurveGeom.structureMap)
  rfl

/-- Pulling back along an identity does not change a marked curve. -/
theorem pullback_id :
    X.pullback X.curve (f := 𝟙 _) (g := 𝟙 _) (.of_horiz_isIso ⟨by simp⟩) (by simp) = X := by
  obtain ⟨W, α⟩ := X
  simp only [pullback, EllipticCurveGeom.muHomPullback_id]

/-- Pulling back twice is pulling back along the composite. -/
theorem pullback_pullback {V : WeierstrassCurve D} [V.IsElliptic]
    {i : V.toEllipticCurveGeom.carrier ⟶ W.toEllipticCurveGeom.carrier}
    {j : Spec (.of D) ⟶ Spec (.of B)}
    (hi : IsPullback i V.toEllipticCurveGeom.structureMap W.toEllipticCurveGeom.structureMap j)
    (hi0 : V.toEllipticCurveGeom.zero ≫ i = j ≫ W.toEllipticCurveGeom.zero) :
    (X.pullback W hg h0).pullback V hi hi0 =
      X.pullback V (hi.paste_horiz hg) (by rw [reassoc_of% hi0, h0, Category.assoc]) := by
  simp only [pullback, EllipticCurveGeom.muHomPullback_comp N hg h0 X.marking hi hi0]

end Pullback

/-! ### Changes of variables -/

section VariableChange

/-- Changes of variables act on marked curves: `C` sends `(E, α)` to `C • E` with the pullback of
`α` along the isomorphism `C • E ≅ E`. -/
noncomputable instance instSMulVariableChange :
    SMul (VariableChange A) (MuMarkedWeierstrassCurve A N) where
  smul C X := X.pullback (C • X.curve) (f := 𝟙 _)
    (g := (toEllipticCurveGeomVariableChangeIso rfl).hom) (.of_horiz_isIso ⟨by simp⟩) (by simp)

variable (C : VariableChange A) (X : MuMarkedWeierstrassCurve A N)

/-- The action of a change of variables is pullback along the isomorphism it defines. -/
theorem smul_def : C • X = X.pullback (C • X.curve) (f := 𝟙 _)
    (g := (toEllipticCurveGeomVariableChangeIso rfl).hom) (.of_horiz_isIso ⟨by simp⟩) (by simp) :=
  (rfl)

@[simp]
theorem smul_curve : (C • X).curve = C • X.curve := (rfl)

/-- **Changes of variables act on marked curves.** -/
noncomputable instance instMulActionVariableChange :
    MulAction (VariableChange A) (MuMarkedWeierstrassCurve A N) where
  one_smul X := by
    rw [smul_def]
    refine Eq.trans ?_ X.pullback_id
    refine pullback_congr _ _ _ _ _ (one_smul _ X.curve) ?_
    simp [projModelVariableChangeIso_one]
  mul_smul C C' X := by
    rw [smul_def (C * C'), smul_def C, smul_def C']
    refine Eq.trans ?_ (X.pullback_pullback (W := C' • X.curve) (V := C • C' • X.curve)
      (g := (toEllipticCurveGeomVariableChangeIso rfl).hom)
      (i := (toEllipticCurveGeomVariableChangeIso rfl).hom) (f := 𝟙 _) (j := 𝟙 _) _ _
      (.of_horiz_isIso ⟨by simp⟩) (by simp)).symm
    refine pullback_congr _ _ _ _ _ (mul_smul C C' X.curve) ?_
    simp [projModelVariableChangeIso_mul]

end VariableChange

/-! ### Base change -/

section Map

/-- **Base change of a marked curve** along a ring homomorphism `φ : A →+* B`. -/
noncomputable def map (X : MuMarkedWeierstrassCurve A N) (φ : A →+* B) :
    MuMarkedWeierstrassCurve B N :=
  X.pullback (X.curve.map φ)
    (X.curve.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
    (X.curve.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ)

variable (X : MuMarkedWeierstrassCurve A N) (φ : A →+* B) (ψ : B →+* D)

/-- The base change of a marked curve along `φ` is its pullback along `Spec φ`. -/
theorem map_def : X.map φ = X.pullback (X.curve.map φ)
    (X.curve.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
    (X.curve.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ) :=
  (rfl)

@[simp]
theorem map_curve : (X.map φ).curve = X.curve.map φ := (rfl)

/-- Base change along the identity. -/
@[simp]
theorem map_id : X.map (RingHom.id A) = X := by
  rw [map_def]
  refine Eq.trans ?_ X.pullback_id
  exact pullback_congr _ _ _ _ _ X.curve.map_id (by
    simp only [projModelBaseChange_id, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, Category.id_comp])

/-- Base change along a composite is iterated base change. -/
@[simp]
theorem map_map : (X.map φ).map ψ = X.map (ψ.comp φ) := by
  rw [map_def (X.map φ), map_def X φ, map_def X (ψ.comp φ)]
  refine (X.pullback_pullback (W := X.curve.map φ) _ _
    ((X.curve.map φ).isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange ψ)
    ((X.curve.map φ).zero_toEllipticCurveGeomIso_hom_projModelBaseChange ψ)).trans ?_
  exact pullback_congr _ _ _ _ _ (X.curve.map_map φ ψ) (by simp)

variable {X φ} in
/-- **Pullbacks of marked curves are base changes followed by changes of variables.** A morphism `g`
from the elliptic curve of `V` to that of `X` over `Spec φ` is given by a change of variables `C`
with `C • X.curve.map φ = V` (`WeierstrassCurve.existsUnique_eq_projModelHom`); the pullback of `X`
along `g` is `C • X.map φ`. -/
theorem pullback_eq_smul_map {V : WeierstrassCurve B} [V.IsElliptic]
    {g : V.toEllipticCurveGeom.carrier ⟶ X.curve.toEllipticCurveGeom.carrier}
    {f : Spec (.of B) ⟶ Spec (.of A)}
    (hg : IsPullback g V.toEllipticCurveGeom.structureMap X.curve.toEllipticCurveGeom.structureMap
      f) (h0 : V.toEllipticCurveGeom.zero ≫ g = f ≫ X.curve.toEllipticCurveGeom.zero)
    {C : VariableChange B} (hC : C • X.curve.map φ = V)
    (h : g ≫ X.curve.toEllipticCurveGeomIso.hom =
      V.toEllipticCurveGeomIso.hom ≫ projModelHom φ C hC) :
    X.pullback V hg h0 = C • X.map φ := by
  rw [smul_def, map_def]
  refine Eq.trans ?_ (X.pullback_pullback (W := X.curve.map φ) (V := C • X.curve.map φ)
    (i := (toEllipticCurveGeomVariableChangeIso rfl).hom) (j := 𝟙 _) _ _
    (.of_horiz_isIso ⟨by simp⟩) (by simp)).symm
  refine pullback_congr _ _ _ _ _ hC.symm ?_
  rw [h, projModelHom_def]
  simp

/-- Base change commutes with changes of variables. -/
theorem map_variableChange (C : VariableChange A) : (C • X).map φ = C.map φ • X.map φ := by
  rw [map_def (C • X), smul_def C]
  refine (X.pullback_pullback (W := C • X.curve) _ _
    ((C • X.curve).isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
    ((C • X.curve).zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ)).trans
    (pullback_eq_smul_map _ _ (X.curve.map_variableChange C φ) ?_)
  simp [projModelHom_def, projModelVariableChangeIso_hom_projModelBaseChange]

end Map

/-! ### Markings given by points -/

section OfSection

variable {ζ : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X}

/-- **The marking given by a point of exact order `N`**: for a primitive section `ζ` of `μ_N`, the
curve `W` with the closed immersion `μ_N ↪ W[N]` which carries `ζ` to `P`. -/
@[expose] noncomputable def ofSection (hζ : IsPrimitiveSection ζ) (W : WeierstrassCurve A)
    [W.IsElliptic]
    (P : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap)
    (hP : W.toEllipticCurveGeom.IsOfExactOrder P N) : MuMarkedWeierstrassCurve A N :=
  let α := (EllipticCurveGeom.muImmersionEquivExactOrder hζ).symm ⟨P, hP⟩
  have := α.property.1
  have := α.property.2
  { curve := W, marking := α.val }

variable (hζ : IsPrimitiveSection ζ) (W : WeierstrassCurve A) [W.IsElliptic]
    (P : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap)
    (hP : W.toEllipticCurveGeom.IsOfExactOrder P N)

@[simp]
theorem ofSection_curve : (ofSection hζ W P hP).curve = W := (rfl)

variable {W P hP} in
/-- The marked curve given by a point depends only on `ζ` and on the point. -/
theorem ofSection_congr {ζ' : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X}
    {hζ' : IsPrimitiveSection ζ'}
    {P' : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap}
    {hP' : W.toEllipticCurveGeom.IsOfExactOrder P' N} (h : ζ = ζ') (h' : P = P') :
    ofSection hζ W P hP = ofSection hζ' W P' hP' := by
  subst h h'
  rfl

/-- The marking of `ofSection hζ W P hP` carries `ζ` to `P`. -/
@[simp]
theorem comp_ofSection_marking :
    ζ ≫ (ofSection hζ W P hP).marking ≫ W.toEllipticCurveGeom.torsionι N = P :=
  EllipticCurveGeom.comp_muImmersionEquivExactOrder_symm hζ ⟨P, hP⟩

/-- **A marking is determined by the image of a primitive section `ζ`**: the marked curve `(W, α)`
is the one given by the point `P` exactly when `α(ζ) = P`. -/
theorem mk_eq_ofSection_iff (α : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X)
    [IsMonHom α] [IsClosedImmersion α.left] :
    ⟨W, α⟩ = ofSection hζ W P hP ↔ ζ ≫ α ≫ W.toEllipticCurveGeom.torsionι N = P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [ofSection, mk_inj] at h
    rw [h, EllipticCurveGeom.comp_muImmersionEquivExactOrder_symm]
  · have hα : (⟨α, ‹_›, ‹_›⟩ : {α : (mu (Spec (.of A)) N).X ⟶
        (W.toEllipticCurveGeom.torsion N).X // IsMonHom α ∧ IsClosedImmersion α.left}) =
          (EllipticCurveGeom.muImmersionEquivExactOrder hζ).symm ⟨P, hP⟩ :=
      (Equiv.eq_symm_apply _).mpr (Subtype.ext <| by
        rwa [EllipticCurveGeom.coe_muImmersionEquivExactOrder_apply])
    simp only [ofSection, ← hα]

/-- Points with the same marked curve are equal. -/
@[simp]
theorem ofSection_inj {P' : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap}
    {hP' : W.toEllipticCurveGeom.IsOfExactOrder P' N} :
    ofSection hζ W P hP = ofSection hζ W P' hP' ↔ P = P' := by
  refine ⟨fun h ↦ ?_, ofSection_congr hζ rfl⟩
  simp only [ofSection, mk_inj] at h
  simpa using Subtype.ext h

/-- Every marked curve is given by a point of exact order `N`, the image of `ζ`. -/
theorem exists_eq_ofSection (X : MuMarkedWeierstrassCurve A N) :
    ∃ (P : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk X.curve.toEllipticCurveGeom.structureMap)
      (hP : X.curve.toEllipticCurveGeom.IsOfExactOrder P N), X = ofSection hζ X.curve P hP := by
  obtain ⟨W, α⟩ := X
  have hP := (EllipticCurveGeom.isClosedImmersion_left_iff_isOfExactOrder hζ α).mp ‹_›
  exact ⟨ζ ≫ α ≫ W.toEllipticCurveGeom.torsionι N, hP, (mk_eq_ofSection_iff hζ W _ hP α).mpr rfl⟩

/-- The marked curve given by a point is pulled back by pulling back the point. -/
theorem pullback_ofSection (V : WeierstrassCurve B) [V.IsElliptic]
    {g : V.toEllipticCurveGeom.carrier ⟶ W.toEllipticCurveGeom.carrier}
    {f : Spec (.of B) ⟶ Spec (.of A)}
    (hg : IsPullback g V.toEllipticCurveGeom.structureMap W.toEllipticCurveGeom.structureMap f)
    (h0 : V.toEllipticCurveGeom.zero ≫ g = f ≫ W.toEllipticCurveGeom.zero) :
    (ofSection hζ W P hP).pullback V hg h0 = ofSection (hζ.pullback f) V
      (EllipticCurveGeom.pointsPullback hg h0 P) (hP.pointsPullback hg h0) := by
  -- the marking ends in `W[N]`, since the curve underlying `ofSection hζ W P hP` unfolds to `W`
  let α : (mu (Spec (.of A)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X :=
    (ofSection hζ W P hP).marking
  have : IsMonHom α := (ofSection hζ W P hP).isMonHom
  have : IsClosedImmersion α.left := (ofSection hζ W P hP).isClosedImmersion
  simp only [pullback]
  refine (mk_eq_ofSection_iff _ V _ _ (EllipticCurveGeom.muHomPullback N hg h0 α)).mpr ?_
  rw [← EllipticCurveGeom.pointsPullback_comp_torsionι N hg h0 α ζ]
  exact congrArg _ (comp_ofSection_marking hζ W P hP)

/-- Base change of the marked curve given by a point. -/
theorem map_ofSection (φ : A →+* B) :
    (ofSection hζ W P hP).map φ =
      ofSection (hζ.pullback (Spec.map (CommRingCat.ofHom φ))) (W.map φ)
        (EllipticCurveGeom.pointsPullback
          (W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ)
          (W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ) P)
        (hP.pointsPullback _ _) := by
  rw [map_def]
  exact pullback_ofSection ..

/-- A change of variables acts on the marked curve given by a point by pulling back the point. -/
theorem smul_ofSection (C : VariableChange A) :
    C • ofSection hζ W P hP = ofSection hζ (C • W)
      (EllipticCurveGeom.pointsPullback (f := 𝟙 _)
        (g := (toEllipticCurveGeomVariableChangeIso rfl).hom) (.of_horiz_isIso ⟨by simp⟩)
        (by simp) P) (hP.pointsPullback _ _) := by
  rw [smul_def]
  exact (pullback_ofSection ..).trans (ofSection_congr _ (muSectionPullback_id ζ) rfl)

/-- **Changes of variables between marked curves given by affine coordinates.** If `C • W = W'` for
`C = (u, r, s, t)`, then `C` carries `W`, marked by a point `[x : y : 1]` of exact order `N`, to
`W'`, marked by `[x' : y' : 1]`, exactly when `x = u²x' + r` and `y = u³y' + u²sx' + t`. -/
theorem smul_ofSection_affineSection_eq_iff {W W' : WeierstrassCurve A} [W.IsElliptic]
    [W'.IsElliptic] {C : VariableChange A} (hC : C • W = W') {x y x' y' : A}
    (h : W.toAffine.Equation x y) (h' : W'.toAffine.Equation x' y')
    (hP : W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection h) N)
    (hP' : W'.toEllipticCurveGeom.IsOfExactOrder (W'.affineSection h') N) :
    C • ofSection hζ W (W.affineSection h) hP = ofSection hζ W' (W'.affineSection h') hP' ↔
      C.u ^ 2 * x' + C.r = x ∧ C.u ^ 3 * y' + C.u ^ 2 * C.s * x' + C.t = y := by
  subst hC
  rw [smul_ofSection, ofSection_inj, eq_comm, EllipticCurveGeom.eq_pointsPullback_iff,
    affineSection_left_toEllipticCurveGeomVariableChangeIso_hom, Category.id_comp,
    ← Over.OverMorphism.ext_iff, affineSection_inj]

end OfSection

/-! ### Marked curves over a field -/

section Field

variable {F : Type u} [Field F] [DecidableEq F]
  {ζ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) N).X} (hζ : IsPrimitiveSection ζ)

/-- **Marked curves over a field are pointed curves.** For a primitive section `ζ` of `μ_N` over a
field `F`, this sends an elliptic curve with a point `P` of exact order `N` to the same curve with
the marking which carries `ζ` to `P`. It commutes with changes of variables. -/
noncomputable def ofPoint :
    PointedWeierstrassCurve.exactOrder F N →[VariableChange F] MuMarkedWeierstrassCurve F N where
  toFun X :=
    have := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp X.property).1
    ofSection hζ X.val.curve (X.val.curve.toEllipticCurveGeomPointsMulEquiv.symm
      (.ofAdd X.val.point)) ((isOfExactOrder_toEllipticCurveGeomPointsMulEquiv_symm_iff _
        hζ.isUnit_natCast.ne_zero).mpr
          ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp X.property).2)
  map_smul' C X := by
    have := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp X.property).1
    have := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp (C • X).property).1
    -- by definition of `toFun`, the right side is the action of `C` on a value of `ofSection`
    refine Eq.trans ?_ (smul_ofSection hζ X.val.curve _ _ C).symm
    refine ofSection_congr _ rfl ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr ?_)
    rw [← cancel_mono X.val.curve.toEllipticCurveGeomIso.hom]
    simp [toEllipticCurveGeomPointsMulEquiv_symm_apply_left]

/-- The curve underlying the marked curve of a pointed curve is the same curve. -/
@[simp]
theorem ofPoint_curve (X : PointedWeierstrassCurve.exactOrder F N) :
    (ofPoint hζ X).curve = X.val.curve := (rfl)

/-- The defining equation of `ofPoint`. -/
theorem ofPoint_mk {W : WeierstrassCurve F} [W.IsElliptic] {P : W.toAffine.Point}
    (h : (⟨W, P⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F N) :
    ofPoint hζ ⟨⟨W, P⟩, h⟩ = ofSection hζ W (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P))
      ((W.isOfExactOrder_toEllipticCurveGeomPointsMulEquiv_symm_iff
        hζ.isUnit_natCast.ne_zero).mpr
          ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp h).2) :=
  (rfl)

/-- **The marking given by a point**: the marked curve `(W, α)` is the one given by the pointed
curve `(W, P)` exactly when `α(ζ) = P`. -/
theorem mk_eq_ofPoint_iff {W : WeierstrassCurve F} [W.IsElliptic] {P : W.toAffine.Point}
    (h : (⟨W, P⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F N)
    (α : (mu (Spec (.of F)) N).X ⟶ (W.toEllipticCurveGeom.torsion N).X)
    [IsMonHom α] [IsClosedImmersion α.left] :
    ⟨W, α⟩ = ofPoint hζ ⟨⟨W, P⟩, h⟩ ↔ ζ ≫ α ≫ W.toEllipticCurveGeom.torsionι N =
      W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P) := by
  rw [ofPoint_mk, mk_eq_ofSection_iff]

/-- **Every marked curve over a field is given by exactly one pointed curve.** -/
theorem ofPoint_bijective : Function.Bijective (ofPoint (N := N) hζ) := by
  refine ⟨fun ⟨⟨W, P⟩, hX⟩ ⟨⟨W', Q⟩, hY⟩ h ↦ ?_, fun X ↦ ?_⟩
  · obtain rfl : W = W' := by simpa only [ofPoint_curve] using congrArg curve h
    have := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hX).1
    rw [ofPoint_mk, ofPoint_mk, ofSection_inj, EmbeddingLike.apply_eq_iff_eq,
      Multiplicative.ofAdd.apply_eq_iff_eq] at h
    exact Subtype.ext (PointedWeierstrassCurve.mk_inj.mpr h)
  · obtain ⟨P, hP, hX⟩ := exists_eq_ofSection hζ X
    obtain ⟨Q, rfl⟩ := (Multiplicative.ofAdd.trans
      X.curve.toEllipticCurveGeomPointsMulEquiv.symm.toEquiv).surjective P
    exact ⟨⟨⟨X.curve, Q⟩, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨X.isElliptic,
      (X.curve.isOfExactOrder_toEllipticCurveGeomPointsMulEquiv_symm_iff
        hζ.isUnit_natCast.ne_zero).mp hP⟩⟩,
      hX.symm⟩

/-- The marked curve given by the section with affine coordinates `(x, y)` is the one given by the
point `(x, y)`. The curve is allowed to be presented by two equal Weierstrass equations. -/
theorem ofSection_affineSection_eq_ofPoint {W W' : WeierstrassCurve F} [W.IsElliptic]
    (hW : W = W') {x y : F} (h : W.toAffine.Equation x y) (h' : W'.toAffine.Nonsingular x y)
    (hP : W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection h) N)
    (hX : (⟨W', .some x y h'⟩ : PointedWeierstrassCurve F) ∈
      PointedWeierstrassCurve.exactOrder F N) :
    ofSection hζ W (W.affineSection h) hP = ofPoint hζ ⟨⟨W', .some x y h'⟩, hX⟩ := by
  subst hW
  rw [ofPoint_mk]
  exact ofSection_congr _ rfl ((MulEquiv.eq_symm_apply _).mpr
    (W.toEllipticCurveGeomPointsMulEquiv_affineSection h'))

/-- **Base change to a field of the marked curve given by affine coordinates.** For a homomorphism
`φ : A → F` to a field, the marked curve given by `ξ` and the section `(x, y)` of `W` maps to the
one given by the image `ζ` of `ξ` and the point `(φ x, φ y)`. All images are allowed to be presented
by equal data. -/
theorem map_ofSection_affineSection {ξ : 𝟙_ (Over (Spec (.of A))) ⟶ (mu (Spec (.of A)) N).X}
    (hξ : IsPrimitiveSection ξ) {W : WeierstrassCurve A} [W.IsElliptic] {x y : A}
    (h : W.toAffine.Equation x y)
    (hP : W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection h) N) (φ : A →+* F)
    (hφ : muSectionPullback N (Spec.map (CommRingCat.ofHom φ)) ξ = ζ) {W' : WeierstrassCurve F}
    (hW : W.map φ = W') {x' y' : F} (hx : φ x = x') (hy : φ y = y')
    (h' : W'.toAffine.Nonsingular x' y')
    (hX : (⟨W', .some x' y' h'⟩ : PointedWeierstrassCurve F) ∈
      PointedWeierstrassCurve.exactOrder F N) :
    (ofSection hξ W (W.affineSection h) hP).map φ = ofPoint hζ ⟨⟨W', .some x' y' h'⟩, hX⟩ := by
  subst hx hy
  have hsec := W.pointsPullback_affineSection φ h
  rw [map_ofSection]
  exact (ofSection_congr _ (hζ' := hζ) (hP' := hsec ▸ hP.pointsPullback _ _) hφ hsec).trans
    (ofSection_affineSection_eq_ofPoint hζ hW _ h' _ hX)

/-- **Base change of the marked curve given by an affine point** along a homomorphism of fields. -/
theorem map_ofPoint_some {F' : Type u} [Field F'] [DecidableEq F']
    {ξ : 𝟙_ (Over (Spec (.of F'))) ⟶ (mu (Spec (.of F')) N).X} (hξ : IsPrimitiveSection ξ)
    {W : WeierstrassCurve F'} {x y : F'} (h : W.toAffine.Nonsingular x y)
    (hP : (⟨W, .some x y h⟩ : PointedWeierstrassCurve F') ∈
      PointedWeierstrassCurve.exactOrder F' N) (φ : F' →+* F)
    (hφ : muSectionPullback N (Spec.map (CommRingCat.ofHom φ)) ξ = ζ) {W' : WeierstrassCurve F}
    (hW : W.map φ = W') {x' y' : F} (hx : φ x = x') (hy : φ y = y')
    (h' : W'.toAffine.Nonsingular x' y')
    (hX : (⟨W', .some x' y' h'⟩ : PointedWeierstrassCurve F) ∈
      PointedWeierstrassCurve.exactOrder F N) :
    (ofPoint hξ ⟨⟨W, .some x y h⟩, hP⟩).map φ = ofPoint hζ ⟨⟨W', .some x' y' h'⟩, hX⟩ := by
  have := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hP).1
  have hsec : W.affineSection h.1 =
      W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (.some x y h)) :=
    (MulEquiv.eq_symm_apply _).mpr (W.toEllipticCurveGeomPointsMulEquiv_affineSection h)
  rw [← ofSection_affineSection_eq_ofPoint hξ rfl h.1 h (hsec ▸
    (W.isOfExactOrder_toEllipticCurveGeomPointsMulEquiv_symm_iff
      hξ.isUnit_natCast.ne_zero).mpr ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hP).2) hP]
  exact map_ofSection_affineSection hζ hξ _ _ φ hφ hW hx hy h' hX

/-- **Change of the primitive section**: the marking which carries `ζ` to `P` carries `ζ ^ d` to
`d • P`. -/
theorem ofPoint_eq_of_eq_pow {d : ℕ} {ξ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) N).X}
    (hξ : IsPrimitiveSection ξ) (hd : ξ = ζ ^ d) {W : WeierstrassCurve F} {P Q : W.toAffine.Point}
    (hP : (⟨W, P⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F N)
    (hQ : (⟨W, Q⟩ : PointedWeierstrassCurve F) ∈ PointedWeierstrassCurve.exactOrder F N)
    (h : Q = d • P) : ofPoint hξ ⟨⟨W, Q⟩, hQ⟩ = ofPoint hζ ⟨⟨W, P⟩, hP⟩ := by
  generalize hX : ofPoint hζ ⟨⟨W, P⟩, hP⟩ = X
  obtain ⟨V, α⟩ := X
  obtain rfl : W = V := by simpa only [ofPoint_curve] using congrArg curve hX
  refine ((mk_eq_ofPoint_iff hξ hQ α).mpr ?_).symm
  rw [hd, h, MonObj.pow_comp, (mk_eq_ofPoint_iff hζ hP α).mp hX.symm, ← map_pow, ofAdd_nsmul]

end Field

/-! ### Level one -/

/-- **At level one the marking is no datum**: marked curves with the same underlying curve are
equal. -/
theorem eq_of_curve_eq {X Y : MuMarkedWeierstrassCurve A 1} (h : X.curve = Y.curve) : X = Y := by
  obtain ⟨P, hP, hX⟩ := exists_eq_ofSection (isPrimitiveSection_mu_one 1) X
  obtain ⟨Q, hQ, hY⟩ := exists_eq_ofSection (isPrimitiveSection_mu_one 1) Y
  obtain ⟨W, α⟩ := X
  obtain ⟨W', β⟩ := Y
  dsimp only at h
  subst h
  rw [hX, hY]
  exact ofSection_congr _ rfl <| (EllipticCurveGeom.isOfExactOrder_one_iff.mp hP).trans
    (EllipticCurveGeom.isOfExactOrder_one_iff.mp hQ).symm

/-- **The marked curve of level one** with underlying curve `W`. Its marking `μ₁ ↪ W[1]` is the only
one. -/
noncomputable def ofCurve (W : WeierstrassCurve A) [W.IsElliptic] : MuMarkedWeierstrassCurve A 1 :=
  ofSection (isPrimitiveSection_mu_one 1) W 1 (EllipticCurveGeom.isOfExactOrder_one_iff.mpr rfl)

@[simp]
theorem ofCurve_curve (W : WeierstrassCurve A) [W.IsElliptic] : (ofCurve W).curve = W := (rfl)

/-- Every marked curve of level one is the one given by its underlying curve. -/
@[simp]
theorem ofCurve_curve_eq_self (X : MuMarkedWeierstrassCurve A 1) : ofCurve X.curve = X :=
  eq_of_curve_eq (ofCurve_curve _)

/-- Changes of variables act on marked curves of level one through the underlying curves. -/
theorem smul_ofCurve (C : VariableChange A) (W : WeierstrassCurve A) [W.IsElliptic] :
    C • ofCurve W = ofCurve (C • W) :=
  eq_of_curve_eq (by simp)

/-- Base change of marked curves of level one is base change of the underlying curves. -/
theorem map_ofCurve (φ : A →+* B) (W : WeierstrassCurve A) [W.IsElliptic] :
    (ofCurve W).map φ = ofCurve (W.map φ) :=
  eq_of_curve_eq (by simp)

/-! ### Base change of the marked curve given by a point -/

/-- **Base change of the marked curve given by a point** along a homomorphism of fields. The point
at infinity occurs at level one. -/
theorem map_ofPoint {F F' : Type u} [Field F] [DecidableEq F] [Field F'] [DecidableEq F']
    {ζ : 𝟙_ (Over (Spec (.of F))) ⟶ (mu (Spec (.of F)) N).X} (hζ : IsPrimitiveSection ζ)
    {ξ : 𝟙_ (Over (Spec (.of F'))) ⟶ (mu (Spec (.of F')) N).X} (hξ : IsPrimitiveSection ξ)
    {W : WeierstrassCurve F'} {P : W.toAffine.Point}
    (hP : (⟨W, P⟩ : PointedWeierstrassCurve F') ∈ PointedWeierstrassCurve.exactOrder F' N)
    (φ : F' →+* F) (hφ : muSectionPullback N (Spec.map (CommRingCat.ofHom φ)) ξ = ζ) :
    (ofPoint hξ ⟨⟨W, P⟩, hP⟩).map φ = ofPoint hζ ⟨⟨W.map φ, P.mapAlong φ φ.injective⟩,
      (PointedWeierstrassCurve.mk_mapAlong_mem_exactOrder_iff φ φ.injective).mpr hP⟩ := by
  have hX := (PointedWeierstrassCurve.mk_mapAlong_mem_exactOrder_iff φ φ.injective).mpr hP
  cases P with
  | zero =>
    obtain rfl : N = 1 := by
      simpa [← Affine.Point.zero_def] using
        ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hP).2.symm
    exact eq_of_curve_eq (by simp)
  | some x y h =>
    simp only [Affine.Point.mapAlong_some] at hX ⊢
    exact map_ofPoint_some hζ hξ h hP φ hφ rfl rfl rfl _ hX

end MuMarkedWeierstrassCurve

end TauCeti
