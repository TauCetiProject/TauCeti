/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# The differential of a cochain complex as a cochain

Mathlib's `CochainComplex.HomComplex.Cochain.diff K` is the differential of a cochain complex `K`
read as a degree `1` cochain from `K` to itself, and `CochainComplex.HomComplex.δ` is the
differential of the Hom complex.  This file records the elementary calculus relating the two:
`δ` is composition with the differential cochains on either side, a cochain is a cocycle exactly
when it commutes with them up to sign (in particular a morphism of cochain complexes commutes with
them), and the differential cochains square to zero. It also reads off the components of the
homotopy that Mathlib's `CochainComplex.HomComplex.Cochain.equivHomotopy` builds from a cochain,
and records how the components of a cochain absorb the identifications `K.X p ≅ K.X p'` of
`HomologicalComplex.XIsoOfEq` on the source side, complementing Mathlib's
`CochainComplex.HomComplex.Cochain.v_comp_XIsoOfEq_hom` on the target side.

For an object `G` in a preadditive category with a zero object, the Hom complex from `G` placed
in degree zero is isomorphic to the degreewise preadditive coyoneda complex. For an adjunction
from abelian groups with additive right adjoint, the resulting comparison identifies the Hom
complex from the image of the lifted integers in degree zero with the termwise right-adjoint
complex, lifted to the target morphism universe. This specializes to global sections for the
constant-sheaf adjunction.

The single-source constructions are adapted from Paul-Lez/HodgeConjecture, commit
2ead713179628a3c738197d5996f51c8a9c886ac,
HodgeConjecture/Mathlib/Algebra/Homology/HomComplexSingle.lean.

The indexing type `CochainComplex.HomComplex.Triplet n` is countable, since its second
coordinate is determined by its first.

These are general facts about Mathlib's Hom complex, independent of any particular use.

## Main results

* `TauCeti.δ_eq_comp_diff_add_diff_comp`: the differential of the Hom complex is
  `δ z = z d + (-1)^(n+1) d z`.
* `TauCeti.δ_eq_zero_iff_comp_diff_eq_diff_comp`: a cochain of degree `n` is a cocycle exactly
  when `z d = (-1)^n d z`.
* `TauCeti.ofHom_comp_diff`: a morphism of cochain complexes commutes with the differential
  cochains.
* `TauCeti.diff_comp_diff`: the differential cochain squares to zero.
* `TauCeti.equivHomotopy_symm_hom`: the homotopy built by Mathlib's
  `CochainComplex.HomComplex.Cochain.equivHomotopy` from a cochain `z` of degree `-1` has the
  components of `z`.
* `CochainComplex.HomComplex.Cochain.XIsoOfEq_hom_comp_v`: precomposing a component of a
  cochain with an `XIsoOfEq` identification of its source.
* `CochainComplex.HomComplex.Cochain.v_eq_zero_of_isZero`: a cochain vanishes on a zero term of
  its source.
* `CochainComplex.HomComplex.Cochain.ofHomotopy_compLeft` and `ofHomotopy_compRight`: the cochain
  of a homotopy composed with a morphism is the composite of the cochains.
-/

public section

open CategoryTheory CochainComplex CochainComplex.HomComplex

universe v u

/-- The pairs `(p, q)` with `p + n = q` form a countable type: `q` is determined by `p`. -/
instance CochainComplex.HomComplex.Triplet.instCountable (n : ℤ) : Countable (Triplet n) :=
  Function.Injective.countable (f := Triplet.p) fun T T' h ↦ by
    obtain ⟨p, q, rfl⟩ := T
    obtain ⟨p', q', rfl⟩ := T'
    obtain rfl : p = p' := h
    rfl

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {F G : CochainComplex C ℤ}

-- The output degree argument of `Cochain.comp` is not always inferable from its cochain arguments.
-- The typed proof terms below pin that index while keeping the arithmetic proof routine.

/-- The differential of the Hom complex, written through composition with the differential
cochains of the source and of the target: `δ z = z d + (-1)^(n+1) d z`. -/
theorem δ_eq_comp_diff_add_diff_comp (n m : ℤ) (hnm : n + 1 = m) (z : Cochain F G n) :
    δ n m z = z.comp (Cochain.diff G) (by lia) +
      m.negOnePow • (Cochain.diff F).comp z (by lia) := by
  ext p q hpq
  rw [δ_v n m hnm z p q hpq (q - 1) (p + 1) rfl rfl, Cochain.add_v,
    Cochain.comp_v z (Cochain.diff G) (by lia) p (q - 1) q (by lia) (by lia),
    Cochain.units_smul_v,
    Cochain.comp_v (Cochain.diff F) z (by lia) p (p + 1) q (by lia) (by lia),
    Cochain.diff_v, Cochain.diff_v]

/-- A cochain `z` of degree `n` is a cocycle exactly when it commutes with the differential
cochains up to the sign `(-1)^n`: `δ z = 0 ↔ z d = (-1)^n d z`. -/
theorem δ_eq_zero_iff_comp_diff_eq_diff_comp (n m : ℤ) (hnm : n + 1 = m) (z : Cochain F G n) :
    δ n m z = 0 ↔
      z.comp (Cochain.diff G) hnm = n.negOnePow • (Cochain.diff F).comp z (by lia) := by
  subst hnm
  rw [δ_eq_comp_diff_add_diff_comp n _ rfl, Int.negOnePow_succ, Units.neg_smul,
    ← sub_eq_add_neg, sub_eq_zero]

/-- A morphism of cochain complexes commutes with the differential cochains. -/
theorem ofHom_comp_diff (φ : F ⟶ G) :
    (Cochain.ofHom φ).comp (Cochain.diff G) (zero_add 1) =
      (Cochain.diff F).comp (Cochain.ofHom φ) (add_zero 1) := by
  simpa using (δ_eq_zero_iff_comp_diff_eq_diff_comp 0 1 (zero_add 1) _).mp (δ_ofHom φ)

variable (F) in
/-- The differential cochain squares to zero. -/
@[simp]
theorem diff_comp_diff :
    (Cochain.diff F).comp (Cochain.diff F) (by lia : (1 : ℤ) + 1 = 2) = 0 := by
  ext p q hpq
  rw [Cochain.comp_v (Cochain.diff F) (Cochain.diff F) (by lia : (1 : ℤ) + 1 = 2)
      p (p + 1) q (by lia) (by lia),
    Cochain.diff_v, Cochain.diff_v, Cochain.zero_v, HomologicalComplex.d_comp_d]

/-- The homotopy built from a cochain `z` of degree `-1` by Mathlib's `Cochain.equivHomotopy` has
the components of `z`. -/
theorem equivHomotopy_symm_hom {φ₁ φ₂ : F ⟶ G}
    (z : { z : Cochain F G (-1) // Cochain.ofHom φ₁ = δ (-1) 0 z + Cochain.ofHom φ₂ })
    (p q : ℤ) (hpq : p + -1 = q) :
    ((Cochain.equivHomotopy φ₁ φ₂).symm z).hom p q = z.val.v p q hpq :=
  -- The components of `(Cochain.equivHomotopy φ₁ φ₂).symm z` are defined by cases on `p + -1 = q`.
  dite_eq_left hpq

end TauCeti

namespace CochainComplex.HomComplex.Cochain

variable {C : Type u} [Category.{v} C] [Preadditive C] {F G : CochainComplex C ℤ}

/-- Precomposing a component of a cochain with an identification `K.X p₁ ≅ K.X p₂` along an
equality `p₁ = p₂` gives the component at `p₁`. -/
@[reassoc]
lemma XIsoOfEq_hom_comp_v {n : ℤ} (z : Cochain F G n) {p₁ p₂ q : ℤ} (h : p₁ = p₂)
    (hpq : p₂ + n = q) :
    (F.XIsoOfEq h).hom ≫ z.v p₂ q hpq = z.v p₁ q (by rw [h, hpq]) := by
  subst h
  simp

/-- A cochain vanishes on every term of its source that is a zero object. -/
theorem v_eq_zero_of_isZero {n i j : ℤ} (hij : i + n = j) (hF : Limits.IsZero (F.X i))
    (z : Cochain F G n) : z.v i j hij = 0 :=
  hF.eq_of_src _ _

/-- The cochain of a homotopy precomposed with a morphism is the composite of the two cochains. -/
@[simp]
lemma ofHomotopy_compLeft {K : CochainComplex C ℤ} {φ₁ φ₂ : F ⟶ G} (h : Homotopy φ₁ φ₂)
    (g : K ⟶ F) :
    ofHomotopy (h.compLeft g) = (ofHom g).comp (ofHomotopy h) (zero_add (-1)) := by
  ext p q hpq
  simp [ofHomotopy]

/-- The cochain of a homotopy postcomposed with a morphism is the composite of the two cochains. -/
@[simp]
lemma ofHomotopy_compRight {K : CochainComplex C ℤ} {φ₁ φ₂ : F ⟶ G} (h : Homotopy φ₁ φ₂)
    (g : G ⟶ K) :
    ofHomotopy (h.compRight g) = (ofHomotopy h).comp (ofHom g) (add_zero (-1)) := by
  ext p q hpq
  simp [ofHomotopy]

end CochainComplex.HomComplex.Cochain

open CategoryTheory CategoryTheory.Limits ZeroObject HomologicalComplex

universe w d

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The Hom complex from an object in degree zero is the degreewise preadditive coyoneda complex.
Its differential is postcomposition with the differential of the target. -/
noncomputable def fromSingleZeroIsoPreadditiveCoyoneda (X : C) (K : CochainComplex C ℤ) :
    HomComplex ((singleFunctor C 0).obj X) K ≅
      ((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex (.up ℤ)).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.fromSingleEquiv (zero_add n)).toAddCommGrpIso)
    (fun i j _ ↦ by
      apply AddCommGrpCat.hom_ext
      ext z
      obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z i (zero_add i)
      -- isoOfComponents hides the two degreewise maps behind bundled Hom-complex morphisms.
      -- Expose their defining equivalences so the cochain differential lemma applies directly.
      change Cochain.fromSingleEquiv (zero_add i) (Cochain.fromSingleMk f (zero_add i)) ≫
          K.d i j =
        Cochain.fromSingleEquiv (zero_add j) (δ i j (Cochain.fromSingleMk f (zero_add i)))
      rw [Cochain.δ_fromSingleMk f (zero_add i) j j (zero_add j)]
      simp only [Cochain.fromSingleEquiv_fromSingleMk])

/-- The comparison evaluates a cochain at its only possible nonzero source component. -/
@[simp]
lemma fromSingleZeroIsoPreadditiveCoyoneda_hom_f_apply
    (X : C) (K : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain ((singleFunctor C 0).obj X) K n) :
    DFunLike.coe (F := Cochain ((singleFunctor C 0).obj X) K n →+ (X ⟶ K.X n))
      ((fromSingleZeroIsoPreadditiveCoyoneda X K).hom.f n).hom z =
      Cochain.fromSingleEquiv (zero_add n) z := by
  -- isoOfComponents defines this component by the displayed fromSingleEquiv.
  rfl

/-- The comparison commutes with postcomposition by a morphism of complexes. -/
lemma fromSingleZeroIsoPreadditiveCoyoneda_hom_f_naturality
    (X : C) (K L : CochainComplex C ℤ) (g : K ⟶ L) (n : ℤ)
    (z : Cochain ((singleFunctor C 0).obj X) K n) :
    (((Functor.mapHomologicalComplex
      (preadditiveCoyoneda.obj (Opposite.op X)) (.up ℤ)).map g).f n).hom
        (((fromSingleZeroIsoPreadditiveCoyoneda X K).hom.f n).hom z) =
      ((fromSingleZeroIsoPreadditiveCoyoneda X L).hom.f n).hom
        (z.comp (.ofHom g) (add_zero n)) := by
  -- The degreewise map of isoOfComponents is the fromSingleEquiv in its definition.
  change Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n =
    Cochain.fromSingleEquiv (zero_add n) (z.comp (.ofHom g) (add_zero n))
  have h := Cochain.fromSingleMk_postcomp
    (Cochain.fromSingleEquiv (zero_add n) z) (zero_add n) g
  simpa using (congrArg (Cochain.fromSingleEquiv (zero_add n)) h)

/-- The inverse comparison forms a cochain supported on the degree-zero source term. -/
@[simp]
lemma fromSingleZeroIsoPreadditiveCoyoneda_inv_f_apply
    (X : C) (K : CochainComplex C ℤ) (n : ℤ) (f : X ⟶ K.X n) :
    DFunLike.coe (F := (X ⟶ K.X n) →+ Cochain ((singleFunctor C 0).obj X) K n)
      ((fromSingleZeroIsoPreadditiveCoyoneda X K).inv.f n).hom f =
      Cochain.fromSingleMk f (zero_add n) := by
  -- isoOfComponents defines the inverse component by the inverse equivalence.
  change (Cochain.fromSingleEquiv (zero_add n)).symm f = _
  exact Cochain.fromSingleEquiv_symm_apply (h := zero_add n) f

end CochainComplex.HomComplex

namespace CategoryTheory.Adjunction

variable {D : Type d} [Category.{max v w} D] [Preadditive D] [HasZeroObject D]
  {L : AddCommGrpCat.{w} ⥤ D} {R : D ⥤ AddCommGrpCat.{w}} [hR : R.Additive]

include hR

/-- For an adjunction L ⊣ R from abelian groups with R additive, the Hom complex from
L.obj (AddCommGrpCat.of (ULift.{w} ℤ)), placed in degree zero, is isomorphic to the complex
obtained by applying R termwise to K and lifting its values to the universe of morphisms in D.
This holds for every cochain complex K. -/
noncomputable def homComplexULiftIntIso (adj : L ⊣ R)
    (K : CochainComplex D ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor D 0).obj
          (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K ≅
      (Functor.mapHomologicalComplex
        (R ⋙ AddCommGrpCat.uliftFunctor.{v}) (.up ℤ)).obj K :=
  (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
      (L.obj (AddCommGrpCat.of (ULift.{w} ℤ))) K) ≪≫
    (NatIso.mapHomologicalComplex (preadditiveCoyonedaObjULiftIntIso.{w, v, d} adj) (.up ℤ)).app K

/-- The comparison evaluates the adjoint of the degree-zero source component at one. -/
@[simp]
lemma homComplexULiftIntIso_hom_f_apply (adj : L ⊣ R)
    (K : CochainComplex D ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor D 0).obj
        (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    DFunLike.coe
      (F := CochainComplex.HomComplex.Cochain
        ((CochainComplex.singleFunctor D 0).obj
          (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n →+ ULift.{v} (R.obj (K.X n)))
      ((homComplexULiftIntIso.{v, w, d} adj K).hom.f n).hom z =
      ULift.up ((adj.homEquiv _ _
        (Cochain.fromSingleEquiv (zero_add n) z)) (ULift.up 1)) := by
  -- Expose the component of the composite iso so the two component formulas apply in order.
  change ((preadditiveCoyonedaObjULiftIntIso.{w, v, d} adj).hom.app (K.X n)).hom
    (((CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda
      (L.obj (AddCommGrpCat.of (ULift.{w} ℤ))) K).hom.f n).hom z) = _
  exact (congrArg
    (((preadditiveCoyonedaObjULiftIntIso.{w, v, d} adj).hom.app (K.X n)).hom)
    (CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_hom_f_apply
      (L.obj (AddCommGrpCat.of (ULift.{w} ℤ))) K n z)).trans
    (preadditiveCoyonedaObjULiftIntIso_hom_app_apply.{w, v, d} adj (K.X n)
      (Cochain.fromSingleEquiv (zero_add n) z))

/-- The inverse comparison forms the cochain corresponding to the adjoint of a section. -/
@[simp]
lemma homComplexULiftIntIso_inv_f_apply (adj : L ⊣ R)
    (K : CochainComplex D ℤ) (n : ℤ) (s : ULift.{v} (R.obj (K.X n))) :
    DFunLike.coe
      (F := ULift.{v} (R.obj (K.X n)) →+
        CochainComplex.HomComplex.Cochain
          ((CochainComplex.singleFunctor D 0).obj
            (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n)
      ((homComplexULiftIntIso.{v, w, d} adj K).inv.f n).hom s =
      Cochain.fromSingleMk
        ((adj.homEquiv _ _).symm
          ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm s.down)) (zero_add n) := by
  -- The composite inverse exposes the additive inverse first, then the single-cochain inverse.
  change (Cochain.fromSingleEquiv (zero_add n)).symm
    (((preadditiveCoyonedaObjULiftIntIso.{w, v, d} adj).inv.app (K.X n)).hom s) = _
  exact (Cochain.fromSingleEquiv_symm_apply (h := zero_add n) _).trans
    (congrArg (fun f ↦ Cochain.fromSingleMk f (zero_add n))
      (preadditiveCoyonedaObjULiftIntIso_inv_app_apply adj (K.X n) s))

/-- The comparison commutes with postcomposition by morphisms of complexes. -/
lemma homComplexULiftIntIso_hom_f_naturality (adj : L ⊣ R)
    (K K' : CochainComplex D ℤ) (g : K ⟶ K') (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor D 0).obj
        (L.obj (AddCommGrpCat.of (ULift.{w} ℤ)))) K n) :
    (R.map (g.f n)).hom (((homComplexULiftIntIso.{v, w, d} adj K).hom.f n).hom z).down =
      (((homComplexULiftIntIso.{v, w, d} adj K').hom.f n).hom
        (z.comp (.ofHom g) (add_zero n))).down := by
  have hSingle : Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n =
      Cochain.fromSingleEquiv (zero_add n) (z.comp (.ofHom g) (add_zero n)) :=
    CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda_hom_f_naturality
      (L.obj (AddCommGrpCat.of (ULift.{w} ℤ))) K K' g n z
  have h₁ := homComplexULiftIntIso_hom_f_apply.{v, w, d} adj K n z
  have h₂ := homComplexULiftIntIso_hom_f_apply.{v, w, d} adj K' n
    (z.comp (.ofHom g) (add_zero n))
  calc
    _ = (R.map (g.f n)).hom
        ((adj.homEquiv _ _ (Cochain.fromSingleEquiv (zero_add n) z)) (ULift.up 1)) := by
          exact congrArg (fun t : ULift.{v} (R.obj (K.X n)) ↦
            (R.map (g.f n)).hom t.down) h₁
    _ = (adj.homEquiv _ _
        (Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n)) (ULift.up 1) := by
          simpa only [ConcreteCategory.comp_apply] using
            (congrArg (fun f ↦ f (ULift.up 1))
              (adj.homEquiv_naturality_right
                (Cochain.fromSingleEquiv (zero_add n) z) (g.f n))).symm
    _ = (adj.homEquiv _ _
        (Cochain.fromSingleEquiv (zero_add n) (z.comp (.ofHom g) (add_zero n)))) (ULift.up 1) := by
          rw [hSingle]
    _ = _ := by
      exact (congrArg ULift.down h₂).symm

end CategoryTheory.Adjunction
