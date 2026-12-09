/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.AlgebraicGeometry.EllipticCurve.Invariants.Hartogs
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Cobar.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Groupoid

/-!
# Localization of the weighted Weierstrass cobar complex

A weight-`w` integral modular form `s` determines an invariant distinguished open of the
Weierstrass groupoid. In simplicial degree `n` we invert its value at the last vertex of the
universal string of arrows. All the cosimplicial structure maps extend because the section
transforms by a unit between vertices. The same Hodge character defines the weighted maps
after localization.

Inverting `Δ` gives the smooth Weierstrass nerve. Inverting `c₄` and `Δ` separately,
then inverting their product, gives the two charts and the overlap of the smooth-or-nodal
nerve. The original weighted cochain complex is the pullback of their complexes by
degreewise Hartogs gluing.

The Weierstrass cobar convention is that of T. Bauer, *Computation of the homotopy of the
spectrum tmf*, Geom. Topol. Monogr. 13 (2008), §3.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MvPolynomial Simplicial
open _root_.WeierstrassCurve

namespace TauCeti.WeierstrassHopfAlgebroid

/-- A coefficient polynomial evaluated at the last vertex of a universal string of arrows. -/
def cobarLastVertex (n : SimplexCategory) : MvPolynomial Coeff ℤ →+* cobarRing n.len :=
  cobarMap (SimplexCategory.const ⦋0⦌ n (Fin.last n.len))

@[simp]
theorem cobarLastVertex_zero (s : MvPolynomial Coeff ℤ) : cobarLastVertex ⦋0⦌ s = s := by
  simp [cobarLastVertex]

/-- A modular form pulled back to the last vertex transforms by the Hodge character under
any simplex map. -/
theorem weightedCobarMap_cobarLastVertex {w : ℕ} {s : MvPolynomial Coeff ℤ}
    (hs : IsIntegralModularForm w s) {m n : SimplexCategory} (f : m ⟶ n) :
    weightedCobarMap (w : ℤ) f (cobarLastVertex m s) = cobarLastVertex n s := by
  let e := SimplexCategory.mkOfLe (f.toOrderHom (Fin.last m.len)) (Fin.last n.len)
    (Fin.le_last _)
  have h₀ : SimplexCategory.δ (n := 0) 0 ≫ e =
      SimplexCategory.const ⦋0⦌ n (Fin.last n.len) :=
    SimplexCategory.Hom.ext_zero_left _ _
  have h₁ : SimplexCategory.δ (n := 0) 1 ≫ e =
      SimplexCategory.const ⦋0⦌ m (Fin.last m.len) ≫ f :=
    SimplexCategory.Hom.ext_zero_left _ _
  have h := isIntegralModularForm_iff_rightUnit.mp hs
  have hu : (weightCharacter (w : ℤ) : ArrowRing) =
      ↑(WeierstrassChange.ChangeRing.universalChange (MvPolynomial Coeff ℤ)).u⁻¹ ^ w := by
    simp [weightCharacter_def, zpow_neg, zpow_natCast]
  rw [← hu, ← cobarMap_δ_zero_eq_rightUnit, ← cobarMap_δ_one_eq_algebraMap] at h
  have h' := congrArg (cobarMap e) h
  rw [map_mul, ← RingHom.comp_apply (cobarMap e), ← cobarMap_comp, h₀] at h'
  rw [← RingHom.comp_apply (cobarMap e), ← cobarMap_comp,
    h₁, cobarMap_comp, RingHom.comp_apply] at h'
  rw [weightedCobarMap_apply, cobarWeight_def, cobarLastVertex, cobarLastVertex]
  exact h'.symm

/-- The ring of the principal open obtained by inverting `s` at the last vertex. -/
abbrev CobarAwayRing (s : MvPolynomial Coeff ℤ) (n : SimplexCategory) :=
  Localization.Away (cobarLastVertex n s)

variable {w : ℕ} {s : MvPolynomial Coeff ℤ}

private theorem isUnit_cobarMap_cobarLastVertex (hs : IsIntegralModularForm w s)
    {m n : SimplexCategory} (f : m ⟶ n) :
    IsUnit
      (algebraMap (cobarRing n.len) (CobarAwayRing s n) (cobarMap f (cobarLastVertex m s))) := by
  have h := weightedCobarMap_cobarLastVertex hs f
  rw [weightedCobarMap_apply] at h
  have hu := IsLocalization.Away.algebraMap_isUnit (S := CobarAwayRing s n) (cobarLastVertex n s)
  refine isUnit_of_mul_isUnit_right
    (x := algebraMap (cobarRing n.len) (CobarAwayRing s n) (cobarWeight (w : ℤ) f)) ?_
  rw [← map_mul]
  exact (congrArg (fun a ↦ IsUnit (algebraMap (cobarRing n.len) (CobarAwayRing s n) a)) h).mpr hu

/-- The cosimplicial structure map on the principal opens of the Weierstrass nerve. -/
def cobarAwayMap (hs : IsIntegralModularForm w s) {m n : SimplexCategory} (f : m ⟶ n) :
    CobarAwayRing s m →+* CobarAwayRing s n :=
  IsLocalization.Away.lift (cobarLastVertex m s)
    (g := (algebraMap (cobarRing n.len) (CobarAwayRing s n)).comp (cobarMap f))
    (isUnit_cobarMap_cobarLastVertex hs f)

@[simp]
theorem cobarAwayMap_algebraMap (hs : IsIntegralModularForm w s)
    {m n : SimplexCategory} (f : m ⟶ n) (x : cobarRing m.len) :
    cobarAwayMap hs f (algebraMap (cobarRing m.len) (CobarAwayRing s m) x) =
      algebraMap (cobarRing n.len) (CobarAwayRing s n) (cobarMap f x) :=
  IsLocalization.Away.lift_eq _ _ _

@[simp]
theorem cobarAwayMap_id (hs : IsIntegralModularForm w s) (n : SimplexCategory) :
    cobarAwayMap hs (𝟙 n) = RingHom.id (CobarAwayRing s n) := by
  apply IsLocalization.ringHom_ext (.powers (cobarLastVertex n s))
  ext x
  simp

theorem cobarAwayMap_comp (hs : IsIntegralModularForm w s) {l m n : SimplexCategory}
    (f : l ⟶ m) (g : m ⟶ n) :
    cobarAwayMap hs (f ≫ g) = (cobarAwayMap hs g).comp (cobarAwayMap hs f) := by
  apply IsLocalization.ringHom_ext (.powers (cobarLastVertex l s))
  ext x
  simp

/-- The localized structure map for cochains of weight `k` transports the same Hodge
trivializations as the polynomial cobar complex. -/
def weightedCobarAwayMap (hs : IsIntegralModularForm w s) (k : ℤ)
    {m n : SimplexCategory} (f : m ⟶ n) : CobarAwayRing s m →+ CobarAwayRing s n :=
  (AddMonoidHom.mulLeft (algebraMap (cobarRing n.len) (CobarAwayRing s n) (cobarWeight k f))).comp
    (cobarAwayMap hs f).toAddMonoidHom

theorem weightedCobarAwayMap_apply (hs : IsIntegralModularForm w s) (k : ℤ)
    {m n : SimplexCategory} (f : m ⟶ n) (x : CobarAwayRing s m) :
    weightedCobarAwayMap hs k f x =
      algebraMap (cobarRing n.len) (CobarAwayRing s n) (cobarWeight k f) *
        cobarAwayMap hs f x :=
  (rfl)

@[simp]
theorem weightedCobarAwayMap_algebraMap (hs : IsIntegralModularForm w s) (k : ℤ)
    {m n : SimplexCategory} (f : m ⟶ n) (x : cobarRing m.len) :
    weightedCobarAwayMap hs k f (algebraMap (cobarRing m.len) (CobarAwayRing s m) x) =
      algebraMap (cobarRing n.len) (CobarAwayRing s n) (weightedCobarMap k f x) := by
  rw [weightedCobarAwayMap_apply, cobarAwayMap_algebraMap, weightedCobarMap_apply, map_mul]

/-- Localizing the rings of the Weierstrass nerve at `s` gives a cosimplicial group of
weight-`k` cochains on the invariant open where `s` is invertible. Its object types are exposed
so that the cofaces and codegeneracies can be applied directly to fractions. -/
@[expose]
def weightedCobarAwayObject (hs : IsIntegralModularForm w s) (k : ℤ) :
    CosimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (CobarAwayRing s n)
  map f := AddCommGrpCat.ofHom (weightedCobarAwayMap hs k f)
  map_id _ := by
    ext x
    simp [weightedCobarAwayMap_apply]
  map_comp f g := by
    ext x
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
      weightedCobarAwayMap_apply, cobarWeight_comp, cobarAwayMap_comp, RingHom.comp_apply, map_mul,
      cobarAwayMap_algebraMap]
    ring

@[simp]
theorem weightedCobarAwayObject_map_hom (hs : IsIntegralModularForm w s) (k : ℤ)
    {m n : SimplexCategory} (f : m ⟶ n) :
    ((weightedCobarAwayObject hs k).map f).hom = weightedCobarAwayMap hs k f :=
  (rfl)

/-- The weight-`k` restriction from polynomial to localized cochains. -/
def weightedCobarToAway (hs : IsIntegralModularForm w s) (k : ℤ) :
    weightedCobarObject k ⟶ weightedCobarAwayObject hs k where
  app n := AddCommGrpCat.ofHom (algebraMap (cobarRing n.len) (CobarAwayRing s n)).toAddMonoidHom
  naturality _ _ f := by
    ext x
    exact (weightedCobarAwayMap_algebraMap hs k f x).symm

@[simp]
theorem weightedCobarToAway_app_hom (hs : IsIntegralModularForm w s) (k : ℤ)
    (n : SimplexCategory) :
    ((weightedCobarToAway hs k).app n).hom =
      (algebraMap (cobarRing n.len) (CobarAwayRing s n)).toAddMonoidHom :=
  (rfl)

/-- The alternating coface complex on the invariant open where `s` is invertible. The body
identifies its cochain types with the localizations so differentials can be applied to fractions. -/
@[expose]
def localizedWeightedCobarComplex (hs : IsIntegralModularForm w s) (k : ℤ) :
    CochainComplex AddCommGrpCat.{0} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (weightedCobarAwayObject hs k)

/-- Restriction of weighted cobar cochains to the principal open of an integral modular form. -/
def localizedWeightedCobarRestriction (hs : IsIntegralModularForm w s) (k : ℤ) :
    weightedCobarComplex k ⟶ localizedWeightedCobarComplex hs k :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map (weightedCobarToAway hs k)

@[simp]
theorem localizedWeightedCobarRestriction_f_hom (hs : IsIntegralModularForm w s) (k : ℤ)
    (n : ℕ) :
    ((localizedWeightedCobarRestriction hs k).f n).hom =
      (algebraMap (cobarRing n) (CobarAwayRing s ⦋n⦌)).toAddMonoidHom :=
  (rfl)

/-- The differential on the principal open is the alternating sum of localized cofaces. -/
theorem localizedWeightedCobarComplex_d_hom_apply (hs : IsIntegralModularForm w s) (k : ℤ)
    (n : ℕ) (x : CobarAwayRing s ⦋n⦌) :
    ((localizedWeightedCobarComplex hs k).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • weightedCobarAwayMap hs k (SimplexCategory.δ i) x :=
  AlgebraicTopology.AlternatingCofaceMapComplex.obj_d_hom_apply (weightedCobarAwayObject hs k) n x

section Restriction

variable {v : ℕ} {t : MvPolynomial Coeff ℤ}

/-- Restriction to a smaller principal open whose denominator is a multiple of the original
denominator. -/
def cobarAwayRestrictionMap (h : s ∣ t) (n : SimplexCategory) :
    CobarAwayRing s n →+* CobarAwayRing t n :=
  IsLocalization.Away.lift (cobarLastVertex n s)
    (g := algebraMap (cobarRing n.len) (CobarAwayRing t n))
    (IsLocalization.Away.isUnit_of_dvd (S := CobarAwayRing t n) (cobarLastVertex n t)
      (map_dvd (cobarLastVertex n) h))

@[simp]
theorem cobarAwayRestrictionMap_algebraMap (h : s ∣ t) (n : SimplexCategory)
    (x : cobarRing n.len) :
    cobarAwayRestrictionMap h n (algebraMap (cobarRing n.len) (CobarAwayRing s n) x) =
      algebraMap (cobarRing n.len) (CobarAwayRing t n) x :=
  IsLocalization.Away.lift_eq _ _ _

private theorem cobarAwayRestrictionMap_natural (hs : IsIntegralModularForm w s)
    (ht : IsIntegralModularForm v t) (h : s ∣ t) {m n : SimplexCategory} (f : m ⟶ n) :
    (cobarAwayRestrictionMap h n).comp (cobarAwayMap hs f) =
      (cobarAwayMap ht f).comp (cobarAwayRestrictionMap h m) := by
  apply IsLocalization.ringHom_ext (.powers (cobarLastVertex m s))
  ext x
  simp

/-- Restriction from the `s`-open to the `t`-open is natural in the Weierstrass nerve. -/
def weightedCobarAwayRestriction (hs : IsIntegralModularForm w s) (ht : IsIntegralModularForm v t)
    (h : s ∣ t) (k : ℤ) : weightedCobarAwayObject hs k ⟶ weightedCobarAwayObject ht k where
  app n := AddCommGrpCat.ofHom (cobarAwayRestrictionMap h n).toAddMonoidHom
  naturality m n f := by
    have H (x : CobarAwayRing s m) :
        cobarAwayRestrictionMap h n (weightedCobarAwayMap hs k f x) =
          weightedCobarAwayMap ht k f (cobarAwayRestrictionMap h m x) := by
      simp only [weightedCobarAwayMap_apply, map_mul, cobarAwayRestrictionMap_algebraMap]
      rw [← RingHom.comp_apply, cobarAwayRestrictionMap_natural hs ht h f, RingHom.comp_apply]
    ext x
    exact H x

@[simp]
theorem weightedCobarAwayRestriction_app_hom (hs : IsIntegralModularForm w s)
    (ht : IsIntegralModularForm v t) (h : s ∣ t) (k : ℤ) (n : SimplexCategory) :
    ((weightedCobarAwayRestriction hs ht h k).app n).hom =
      (cobarAwayRestrictionMap h n).toAddMonoidHom :=
  (rfl)

@[reassoc]
theorem weightedCobarToAway_comp_restriction (hs : IsIntegralModularForm w s)
    (ht : IsIntegralModularForm v t) (h : s ∣ t) (k : ℤ) :
    weightedCobarToAway hs k ≫ weightedCobarAwayRestriction hs ht h k =
      weightedCobarToAway ht k := by
  ext n x
  exact cobarAwayRestrictionMap_algebraMap h n x

/-- The cochain restriction from the `s`-open to the `t`-open. In particular, taking `t = c₄ * Δ`
gives the restrictions to the intersection of the smooth and the `c₄`-invertible charts. -/
def localizedWeightedCobarRestrictionOfDvd (hs : IsIntegralModularForm w s)
    (ht : IsIntegralModularForm v t) (h : s ∣ t) (k : ℤ) :
    localizedWeightedCobarComplex hs k ⟶ localizedWeightedCobarComplex ht k :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map (weightedCobarAwayRestriction hs ht h k)

@[simp]
theorem localizedWeightedCobarRestrictionOfDvd_f_hom (hs : IsIntegralModularForm w s)
    (ht : IsIntegralModularForm v t) (h : s ∣ t) (k : ℤ) (n : ℕ) :
    ((localizedWeightedCobarRestrictionOfDvd hs ht h k).f n).hom =
      (cobarAwayRestrictionMap h ⦋n⦌).toAddMonoidHom :=
  (rfl)

@[reassoc]
theorem localizedWeightedCobarRestriction_comp_ofDvd (hs : IsIntegralModularForm w s)
    (ht : IsIntegralModularForm v t) (h : s ∣ t) (k : ℤ) :
    localizedWeightedCobarRestriction hs k ≫
      localizedWeightedCobarRestrictionOfDvd hs ht h k =
        localizedWeightedCobarRestriction ht k := by
  let F := AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat
  exact (F.map_comp _ _).symm.trans
    (congrArg F.map (weightedCobarToAway_comp_restriction hs ht h k))

end Restriction

section Compactified

private theorem flat_cobarMap_δ_zero :
    ∀ n : ℕ, (cobarMap (SimplexCategory.δ (n := n) 0)).Flat
  | 0 => by
    rw [cobarMap_δ_zero_eq_rightUnit]
    exact flat_rightUnit
  | n + 1 => by
    have h := cobarMap_δ_castSucc_castSucc n 0
    simp only [Fin.castSucc_zero] at h
    rw [h]
    exact WeierstrassChange.ChangeRing.flat_map (flat_cobarMap_δ_zero n)

/-- Projection of the affine Weierstrass nerve to its last vertex is flat. -/
theorem flat_cobarLastVertex : ∀ n : ℕ, (cobarLastVertex ⦋n⦌).Flat
  | 0 => by
    simp only [cobarLastVertex, Fin.last_zero, SimplexCategory.const_eq_id, cobarMap_id]
    exact RingHom.Flat.of_bijective Function.bijective_id
  | n + 1 => by
    have h : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)) =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n) ≫ SimplexCategory.δ (n := n) 0 := by
      apply SimplexCategory.Hom.ext_zero_left
      simp [SimplexCategory.δ, Fin.succAbove]
    simp only [cobarLastVertex, h, cobarMap_comp]
    exact (flat_cobarLastVertex n).comp (flat_cobarMap_δ_zero n)

/-- At the last vertex of each Weierstrass nerve term, the two invariants cutting out the
cuspidal locus remain a weakly regular sequence. -/
theorem isWeaklyRegular_cobarLastVertex_c₄_Δ (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (cobarRing n)
      [cobarLastVertex ⦋n⦌ Universal.curve.c₄, cobarLastVertex ⦋n⦌ Universal.curve.Δ] := by
  let := (cobarLastVertex ⦋n⦌).toAlgebra
  have : Module.Flat (MvPolynomial Coeff ℤ) (cobarRing n) :=
    RingHom.flat_algebraMap_iff.mp (flat_cobarLastVertex n)
  exact Universal.isWeaklyRegular_c₄_Δ.of_flat

/-- **Hartogs gluing on the Weierstrass nerve.** In every degree, functions on the `c₄`-open
and on the discriminant-open that agree on their intersection extend uniquely to the cubic
nerve. The same formula applies to Hodge-weight cochains in the last-vertex trivialization. -/
theorem existsUnique_glue_cobarAway_c₄_Δ (n : ℕ)
    (x : CobarAwayRing Universal.curve.c₄ ⦋n⦌) (y : CobarAwayRing Universal.curve.Δ ⦋n⦌)
    (h :
      cobarAwayRestrictionMap (dvd_mul_right Universal.curve.c₄ Universal.curve.Δ) ⦋n⦌ x =
      cobarAwayRestrictionMap (dvd_mul_left Universal.curve.Δ Universal.curve.c₄) ⦋n⦌ y) :
    ∃! z : cobarRing n,
      algebraMap (cobarRing n) (CobarAwayRing Universal.curve.c₄ ⦋n⦌) z = x ∧
      algebraMap (cobarRing n) (CobarAwayRing Universal.curve.Δ ⦋n⦌) z = y := by
  let a := cobarLastVertex ⦋n⦌ Universal.curve.c₄
  let b := cobarLastVertex ⦋n⦌ Universal.curve.Δ
  let P := CobarAwayRing (Universal.curve.c₄ * Universal.curve.Δ) ⦋n⦌
  have : IsLocalization.Away (a * b) P := by
    rw [← map_mul]
    infer_instance
  have h₁ : IsLocalization.Away.awayToAwayRight a b (P := P) =
      cobarAwayRestrictionMap (dvd_mul_right Universal.curve.c₄ Universal.curve.Δ) ⦋n⦌ := by
    apply IsLocalization.ringHom_ext (.powers a)
    ext z
    exact (IsLocalization.Away.awayToAwayRight_eq a b z).trans
      (cobarAwayRestrictionMap_algebraMap (dvd_mul_right Universal.curve.c₄ Universal.curve.Δ)
        _ z).symm
  have h₂ : IsLocalization.Away.awayToAwayLeft b a (P := P) =
      cobarAwayRestrictionMap (dvd_mul_left Universal.curve.Δ Universal.curve.c₄) ⦋n⦌ := by
    apply IsLocalization.ringHom_ext (.powers b)
    ext z
    exact (IsLocalization.Away.awayToAwayLeft_eq b a z).trans
      (cobarAwayRestrictionMap_algebraMap (dvd_mul_left Universal.curve.Δ Universal.curve.c₄)
        _ z).symm
  refine (isWeaklyRegular_cobarLastVertex_c₄_Δ n).existsUnique_algebraMap_eq (Rab := P) x y ?_
  rwa [h₁, h₂]

/-- The polynomial weighted cobar complex is the pullback of the two localized complexes
over their common localization. This assembles Hartogs gluing with the weight-dependent
differentials in every degree. -/
theorem isPullback_localizedWeightedCobarRestriction_c₄_Δ (k : ℤ) :
    IsPullback
      (localizedWeightedCobarRestriction isIntegralModularForm_c₄ k)
      (localizedWeightedCobarRestriction isIntegralModularForm_Δ k)
      (localizedWeightedCobarRestrictionOfDvd isIntegralModularForm_c₄
        (isIntegralModularForm_c₄.mul isIntegralModularForm_Δ)
        (dvd_mul_right Universal.curve.c₄ Universal.curve.Δ) k)
      (localizedWeightedCobarRestrictionOfDvd isIntegralModularForm_Δ
        (isIntegralModularForm_c₄.mul isIntegralModularForm_Δ)
        (dvd_mul_left Universal.curve.Δ Universal.curve.c₄) k) := by
  have e := (localizedWeightedCobarRestriction_comp_ofDvd isIntegralModularForm_c₄
    (isIntegralModularForm_c₄.mul isIntegralModularForm_Δ)
    (dvd_mul_right Universal.curve.c₄ Universal.curve.Δ) k).trans
    (localizedWeightedCobarRestriction_comp_ofDvd isIntegralModularForm_Δ
      (isIntegralModularForm_c₄.mul isIntegralModularForm_Δ)
      (dvd_mul_left Universal.curve.Δ Universal.curve.c₄) k).symm
  refine ⟨⟨e⟩, ⟨HomologicalComplex.isLimitOfEval _ _ fun n ↦ ?_⟩⟩
  refine (PullbackCone.isLimitMapConeEquiv _ _).symm ?_
  apply isLimitOfReflects (forget AddCommGrpCat)
  refine (PullbackCone.isLimitMapConeEquiv _ _).symm ?_
  refine (PullbackCone.isLimitEquivBijective _).symm ?_
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨⟨x, y⟩, h⟩
  have H := existsUnique_glue_cobarAway_c₄_Δ n x y h
  refine (existsUnique_congr fun z ↦ ?_).mp H
  constructor
  · rintro ⟨hx, hy⟩
    exact Subtype.ext (Prod.ext hx hy)
  · intro hxy
    exact ⟨congrArg (fun p ↦ p.val.1) hxy, congrArg (fun p ↦ p.val.2) hxy⟩

end Compactified

end TauCeti.WeierstrassHopfAlgebroid
