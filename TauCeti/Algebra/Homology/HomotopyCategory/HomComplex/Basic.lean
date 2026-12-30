/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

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

The indexing type `CochainComplex.HomComplex.Triplet n` is countable, since its second
coordinate is determined by its first.

These are general facts about Mathlib's Hom complex, independent of any particular use.

The single-source comparison identifies the Hom complex from a degree-zero object with
termwise preadditive coyoneda. Its components are natural in the target.

Adapted from [HodgeConjecture/HomComplexSingle.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/Algebra/Homology/HomComplexSingle.lean).

## Main results

* `CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda`: comparison with coyoneda.
* `CochainComplex.HomComplex.Cochain.fromSingleEquiv_postcomp`: naturality under postcomposition.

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

section SingleSource

open CategoryTheory CategoryTheory.Limits ZeroObject HomologicalComplex
open CochainComplex CochainComplex.HomComplex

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

/-- The degreewise comparison from a single complex commutes with postcomposition. -/
@[simp]
lemma Cochain.fromSingleEquiv_postcomp
    {X : C} {K L : CochainComplex C ℤ} (g : K ⟶ L) {p q n : ℤ} (h : p + n = q)
    (z : Cochain ((singleFunctor C p).obj X) K n) :
    Cochain.fromSingleEquiv h (z.comp (.ofHom g) (add_zero n)) =
      Cochain.fromSingleEquiv h z ≫ g.f q := by
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z q h
  rw [← Cochain.fromSingleMk_postcomp f h g]
  simp only [Cochain.fromSingleEquiv_fromSingleMk]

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
  exact (Cochain.fromSingleEquiv_postcomp g (zero_add n) z).symm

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

end SingleSource
