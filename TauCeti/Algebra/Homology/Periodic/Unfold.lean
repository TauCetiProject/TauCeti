/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Homology.Periodic.Shift

/-!
# Unfolding periodic complexes

Unfolding repeats a cyclically indexed complex along the integers. In degree `i`, the
unfolded complex has the term indexed by the residue of `i`, and its differential is the
corresponding cyclic differential. Differentials between nonconsecutive integers are zero,
even if their residues are consecutive.

The unfolding functor preserves homotopies and compares ordinary homology in degree `i`
with cyclic homology in degree `i mod n`. It preserves and reflects acyclicity and
quasi-isomorphisms. This allows an exact periodic tail to be used as an ordinary complex.
Unfolding commutes with shifts (`TauCeti.PeriodicComplex.unfoldFunctorObjShiftIso`) and with
mapping cones (`TauCeti.PeriodicComplex.unfoldFunctorObjHomotopyCofiberIso`).
The construction also works for `n = 0`, when `ZMod 0` is integer indexing; only positive
`n` describes a finite period.

## References

* T. Stai, *The triangulated hull of periodic complexes*, Sections 3.1–3.2.

The complex constructor and short-complex homology comparisons are Mathlib's
`CochainComplex.of` and `HomologicalComplex.homologyFunctorIso'`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace TauCeti.PeriodicComplex

variable (C : Type u) [Category.{v} C] (n : ℕ)

section

variable [HasZeroMorphisms C]

/-- Repeat a `ZMod n`-indexed complex along the integers, retaining only consecutive
integer differentials. -/
-- Expose the object builder so the dependent component formulas have literal endpoints.
@[expose, implicit_reducible]
def unfoldFunctor : HomologicalComplex C (ComplexShape.up (ZMod n)) ⥤ CochainComplex C ℤ where
  obj K := CochainComplex.of (fun i : ℤ ↦ K.X (i : ZMod n))
    (fun i ↦ K.d (i : ZMod n) ((i + 1 : ℤ) : ZMod n))
    (fun i ↦ K.d_comp_d _ _ _)
  map f := CochainComplex.ofHom (fun i ↦ f.f (i : ZMod n)) (fun i ↦ by
    simpa only [CochainComplex.of_d] using (f.comm (i : ZMod n) ((i + 1 : ℤ) : ZMod n)).symm)

/-- Unfolding reads the term at the residue of the integer degree. -/
@[simp]
theorem unfoldFunctor_obj_X (K : HomologicalComplex C (ComplexShape.up (ZMod n))) (i : ℤ) :
    ((unfoldFunctor C n).obj K).X i = K.X (i : ZMod n) := (rfl)

/-- The consecutive differential of the unfolding is the cyclic differential. -/
@[simp]
theorem unfoldFunctor_obj_d (K : HomologicalComplex C (ComplexShape.up (ZMod n))) (i : ℤ) :
    ((unfoldFunctor C n).obj K).d i (i + 1) =
      K.d (i : ZMod n) ((i + 1 : ℤ) : ZMod n) :=
  CochainComplex.of_d (fun i : ℤ ↦ K.X (i : ZMod n))
    (fun i ↦ K.d (i : ZMod n) ((i + 1 : ℤ) : ZMod n)) i

/-- A consecutive differential of the unfolding is the cyclic differential, with the target
degree given by any integer equal to the successor of the source degree. -/
theorem unfoldFunctor_obj_d_of_add_one_eq (K : HomologicalComplex C (ComplexShape.up (ZMod n)))
    {i i' : ℤ} (h : i + 1 = i') :
    ((unfoldFunctor C n).obj K).d i i' = K.d (i : ZMod n) (i' : ZMod n) := by
  subst h
  exact unfoldFunctor_obj_d C n K i

/-- Unfolding reads a morphism at the residue of the integer degree. -/
@[simp]
theorem unfoldFunctor_map_f {K L : HomologicalComplex C (ComplexShape.up (ZMod n))}
    (f : K ⟶ L) (i : ℤ) : ((unfoldFunctor C n).map f).f i = f.f (i : ZMod n) := (rfl)

instance : (unfoldFunctor C n).Faithful where
  map_injective {K L} f g h := by
    ext j
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
    exact congr_hom h i

/-- The three-term complexes computing unfolded and cyclic homology agree, naturally in
chain maps. The outer terms are transported along the integer-cast identities. -/
private noncomputable def unfoldShortComplexIso (i : ℤ) :
    unfoldFunctor C n ⋙ shortComplexFunctor' C (ComplexShape.up ℤ) (i - 1) i (i + 1) ≅
      shortComplexFunctor' C (ComplexShape.up (ZMod n))
        ((i : ZMod n) - 1) (i : ZMod n) ((i : ZMod n) + 1) :=
  NatIso.ofComponents (fun K ↦ ShortComplex.isoMk
    (K.XIsoOfEq (by simp)) (Iso.refl _) (K.XIsoOfEq (by simp))
    (by
      simp [shortComplexFunctor',
        unfoldFunctor_obj_d_of_add_one_eq C n K (Int.sub_add_cancel i 1)])
    (by simp [shortComplexFunctor'])) (fun f ↦ by
        ext <;> simp [shortComplexFunctor', XIsoOfEq_hom_naturality])

/-- Compare the canonical short complexes, allowing homology to be assumed locally. -/
private noncomputable def unfoldCanonicalShortComplexIso (i : ℤ) :
    unfoldFunctor C n ⋙ shortComplexFunctor C (ComplexShape.up ℤ) i ≅
      shortComplexFunctor C (ComplexShape.up (ZMod n)) (i : ZMod n) :=
  Functor.isoWhiskerLeft _
      (natIsoSc' C (ComplexShape.up ℤ) (i - 1) i (i + 1) (by simp) (by simp)) ≪≫
    unfoldShortComplexIso C n i ≪≫
    (natIsoSc' C (ComplexShape.up (ZMod n))
      ((i : ZMod n) - 1) (i : ZMod n) ((i : ZMod n) + 1) (by simp) (by simp)).symm

/-- Homology at a cyclic degree supplies homology at each integer degree lying over it. -/
instance (K : HomologicalComplex C (ComplexShape.up (ZMod n))) (i : ℤ)
    [K.HasHomology (i : ZMod n)] : ((unfoldFunctor C n).obj K).HasHomology i :=
  ShortComplex.hasHomology_of_iso ((unfoldCanonicalShortComplexIso C n i).app K).symm

/-- Ordinary homology of the unfolding is cyclic homology at the residue of the degree. -/
noncomputable def unfoldHomologyIso [CategoryWithHomology C] (i : ℤ) :
    unfoldFunctor C n ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i ≅
      HomologicalComplex.homologyFunctor C (ComplexShape.up (ZMod n)) (i : ZMod n) :=
  Functor.isoWhiskerLeft _
      (HomologicalComplex.homologyFunctorIso' C (ComplexShape.up ℤ) (i - 1) i (i + 1)
        (by simp) (by simp)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (unfoldShortComplexIso C n i) _ ≪≫
    (HomologicalComplex.homologyFunctorIso' C (ComplexShape.up (ZMod n))
      ((i : ZMod n) - 1) (i : ZMod n) ((i : ZMod n) + 1) (by simp) (by simp)).symm

/-- Unfolding preserves and reflects exactness at the corresponding residue. -/
@[simp]
theorem unfoldFunctor_exactAt_iff (K : HomologicalComplex C (ComplexShape.up (ZMod n)))
    (i : ℤ) : ((unfoldFunctor C n).obj K).ExactAt i ↔ K.ExactAt (i : ZMod n) := by
  rw [exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    exactAt_iff' _ ((i : ZMod n) - 1) (i : ZMod n) ((i : ZMod n) + 1)
      (by simp) (by simp)]
  exact ShortComplex.exact_iff_of_iso ((unfoldShortComplexIso C n i).app K)

/-- The unfolding is acyclic exactly when the cyclic complex is acyclic. -/
@[simp]
theorem unfoldFunctor_acyclic_iff (K : HomologicalComplex C (ComplexShape.up (ZMod n))) :
    ((unfoldFunctor C n).obj K).Acyclic ↔ K.Acyclic := by
  simp only [acyclic_iff, unfoldFunctor_exactAt_iff]
  exact ZMod.intCast_surjective.forall.symm

/-- Unfolding preserves and reflects quasi-isomorphisms at the corresponding residue. -/
@[simp]
theorem unfoldFunctor_quasiIsoAt_iff
    {K L : HomologicalComplex C (ComplexShape.up (ZMod n))} (f : K ⟶ L) (i : ℤ)
    [K.HasHomology (i : ZMod n)] [L.HasHomology (i : ZMod n)] :
    QuasiIsoAt ((unfoldFunctor C n).map f) i ↔ QuasiIsoAt f (i : ZMod n) := by
  simp only [quasiIsoAt_iff]
  exact ShortComplex.quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoOfNatIso (unfoldCanonicalShortComplexIso C n i) (Arrow.mk f))

/-- A cyclic map is a quasi-isomorphism exactly when its unfolding is one. -/
@[simp]
theorem unfoldFunctor_quasiIso_iff
    {K L : HomologicalComplex C (ComplexShape.up (ZMod n))} (f : K ⟶ L)
    [∀ j, K.HasHomology j] [∀ j, L.HasHomology j] :
    QuasiIso ((unfoldFunctor C n).map f) ↔ QuasiIso f := by
  simp only [quasiIso_iff, unfoldFunctor_quasiIsoAt_iff]
  exact (ZMod.intCast_surjective.forall (p := fun j ↦ QuasiIsoAt f j)).symm

end

section

variable [Preadditive C]

instance : (unfoldFunctor C n).Additive where

instance {R : Type*} [Semiring R] [Linear R C] :
    (unfoldFunctor C n).Linear R where

end

end TauCeti.PeriodicComplex

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] {n : ℕ}
  {K L : HomologicalComplex C (ComplexShape.up (ZMod n))} {f g : K ⟶ L}

/-- Repeat a cyclic homotopy along the integers, with zero components outside degree `-1`.
The resulting homotopy witnesses invariance of unfolding under cyclic chain homotopies. -/
noncomputable def unfoldPeriodic (h : Homotopy f g) :
    Homotopy ((TauCeti.PeriodicComplex.unfoldFunctor C n).map f)
      ((TauCeti.PeriodicComplex.unfoldFunctor C n).map g) where
  hom i j := if j + 1 = i then h.hom (i : ZMod n) (j : ZMod n) else 0
  zero i j hij := ite_eq_right hij
  comm i := by
    rw [dNext_eq _ (ComplexShape.up_mk i (i + 1) rfl),
      prevD_eq _ (ComplexShape.up_mk (i - 1) i (Int.sub_add_cancel i 1))]
    simpa [TauCeti.PeriodicComplex.unfoldFunctor_obj_d_of_add_one_eq C n L
        (Int.sub_add_cancel i 1),
      dNext_eq _ (ComplexShape.up_mk (i : ZMod n) ((i + 1 : ℤ) : ZMod n) (by simp)),
      prevD_eq _ (ComplexShape.up_mk ((i - 1 : ℤ) : ZMod n) (i : ZMod n) (by simp))]
      using h.comm (i : ZMod n)

/-- The consecutive component of an unfolded homotopy is the original cyclic component. -/
@[simp]
theorem unfoldPeriodic_hom (h : Homotopy f g) (i : ℤ) :
    h.unfoldPeriodic.hom (i + 1) i = h.hom ((i + 1 : ℤ) : ZMod n) (i : ZMod n) := by
  simp [unfoldPeriodic]

end Homotopy

namespace TauCeti.PeriodicComplex

variable (C : Type u) [Category.{v} C] [Preadditive C] (n : ℕ)

/-- Unfolding descends to the cyclic homotopy category because it preserves homotopies. -/
-- As for Mathlib's `Functor.mapHomotopyCategory`, retain literal represented endpoints.
@[expose, implicit_reducible]
noncomputable def unfoldHomotopyFunctor :
    HomotopyCategory C (ComplexShape.up (ZMod n)) ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift _ (unfoldFunctor C n ⋙ HomotopyCategory.quotient C _)
    (fun _ _ _ _ ⟨h⟩ ↦ HomotopyCategory.eq_of_homotopy _ _ h.unfoldPeriodic)

/-- The class of an unfolded object is the unfolding of its cyclic homotopy class. -/
@[simp]
theorem unfoldHomotopyFunctor_obj (K : HomologicalComplex C (ComplexShape.up (ZMod n))) :
    (unfoldHomotopyFunctor C n).obj ((HomotopyCategory.quotient C _).obj K) =
      (HomotopyCategory.quotient C _).obj ((unfoldFunctor C n).obj K) :=
  (rfl)

/-- On a represented map, homotopy-category unfolding is the class of its unfolding. -/
@[simp]
theorem unfoldHomotopyFunctor_map {K L : HomologicalComplex C (ComplexShape.up (ZMod n))}
    (f : K ⟶ L) :
    (unfoldHomotopyFunctor C n).map ((HomotopyCategory.quotient C _).map f) =
      (HomotopyCategory.quotient C _).map ((unfoldFunctor C n).map f) :=
  (rfl)

/-- Unfolding commutes with passage to homotopy classes. -/
theorem quotient_comp_unfoldHomotopyFunctor :
    HomotopyCategory.quotient C (ComplexShape.up (ZMod n)) ⋙ unfoldHomotopyFunctor C n =
      unfoldFunctor C n ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift_spec _ _ _

instance : (unfoldHomotopyFunctor C n).Additive := by
  have : (HomotopyCategory.quotient C (ComplexShape.up (ZMod n)) ⋙
      unfoldHomotopyFunctor C n).Additive := by
    rw [quotient_comp_unfoldHomotopyFunctor]
    infer_instance
  exact (HomotopyCategory.quotient C _).additive_of_full_essSurj_comp _

instance {R : Type*} [Semiring R] [Linear R C] : (unfoldHomotopyFunctor C n).Linear R := by
  have : (HomotopyCategory.quotient C (ComplexShape.up (ZMod n)) ⋙
      unfoldHomotopyFunctor C n).Linear R := by
    rw [quotient_comp_unfoldHomotopyFunctor]
    infer_instance
  exact (HomotopyCategory.quotient C _).linear_of_full_essSurj_comp _

end TauCeti.PeriodicComplex

namespace TauCeti.PeriodicComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {n : ℕ}

/-- Casting to residues commutes with adding one; equivalently, the residue classes of
consecutive integers are related in the periodic complex shape. -/
theorem intCast_add_one (m : ℤ) : (m : ZMod n) + 1 = ((m + 1 : ℤ) : ZMod n) := by
  rw [Int.cast_add, Int.cast_one]

/-- **Unfolding commutes with shifts**: the unfolding of the shift `K⟦a⟧` of a periodic complex
is the shift by `a` of the unfolding of `K`, through the identifications of the terms
`K.X (i + a) = K.X ((i + a : ℤ))`. -/
noncomputable def unfoldFunctorObjShiftIso (K : CochainComplex C (ZMod n)) (a : ℤ) :
    (unfoldFunctor C n).obj (K⟦a⟧) ≅ ((unfoldFunctor C n).obj K)⟦a⟧ :=
  Hom.isoOfComponents (fun i ↦ K.XIsoOfEq (Int.cast_add i a).symm) (by
    rintro i _ rfl
    rw [CochainComplex.shiftFunctor_obj_d',
      unfoldFunctor_obj_d_of_add_one_eq C n K (show i + a + 1 = i + 1 + a by lia),
      unfoldFunctor_obj_d, shiftFunctor_obj_d', Linear.comp_units_smul,
      Linear.units_smul_comp, XIsoOfEq_hom_comp_d, d_comp_XIsoOfEq_hom])

/-- The components of `unfoldFunctorObjShiftIso` are the identifications of terms. -/
@[simp]
theorem unfoldFunctorObjShiftIso_hom_f (K : CochainComplex C (ZMod n)) (a i : ℤ) :
    (unfoldFunctorObjShiftIso K a).hom.f i = (K.XIsoOfEq (Int.cast_add i a).symm).hom :=
  (rfl)

/-- The components of the inverse of `unfoldFunctorObjShiftIso` are the identifications of
terms. -/
@[simp]
theorem unfoldFunctorObjShiftIso_inv_f (K : CochainComplex C (ZMod n)) (a i : ℤ) :
    (unfoldFunctorObjShiftIso K a).inv.f i = (K.XIsoOfEq (Int.cast_add i a).symm).inv :=
  (rfl)

section HomotopyCofiber

variable [HasBinaryBiproducts C] {K L : CochainComplex C (ZMod n)} (f : K ⟶ L)

/-- The terms of the unfolded mapping cone and of the mapping cone of the unfolded map are both
`K.X (i + 1) ⊞ L.X i`. -/
private noncomputable def unfoldHomotopyCofiberXIso (i : ℤ) :
    ((unfoldFunctor C n).obj (homotopyCofiber f)).X i ≅
      (homotopyCofiber ((unfoldFunctor C n).map f)).X i :=
  homotopyCofiber.XIsoBiprod f _ _ (intCast_add_one i) ≪≫
    (homotopyCofiber.XIsoBiprod ((unfoldFunctor C n).map f) i (i + 1) rfl).symm

@[reassoc (attr := simp)]
private theorem inlX_unfoldHomotopyCofiberXIso_hom (i : ℤ) :
    homotopyCofiber.inlX f _ _ (intCast_add_one i) ≫ (unfoldHomotopyCofiberXIso f i).hom =
      homotopyCofiber.inlX ((unfoldFunctor C n).map f) (i + 1) i rfl := by
  rw [unfoldHomotopyCofiberXIso, Iso.trans_hom, Iso.symm_hom,
    homotopyCofiber.inlX_XIsoBiprod_hom_assoc]
  exact homotopyCofiber.inl_XIsoBiprod_inv ((unfoldFunctor C n).map f) (i + 1) i rfl

@[reassoc (attr := simp)]
private theorem inrX_unfoldHomotopyCofiberXIso_hom (i : ℤ) :
    homotopyCofiber.inrX f (i : ZMod n) ≫ (unfoldHomotopyCofiberXIso f i).hom =
      homotopyCofiber.inrX ((unfoldFunctor C n).map f) i := by
  rw [unfoldHomotopyCofiberXIso, Iso.trans_hom, Iso.symm_hom,
    homotopyCofiber.inrX_XIsoBiprod_hom_assoc]
  exact homotopyCofiber.inr_XIsoBiprod_inv ((unfoldFunctor C n).map f) (i + 1) i rfl

/-- **Unfolding commutes with mapping cones**: the unfolding of the mapping cone of a map `f` of
periodic complexes is the mapping cone of the unfolding of `f`. In degree `i` both are
`K.X (i + 1) ⊞ L.X i`. -/
noncomputable def unfoldFunctorObjHomotopyCofiberIso :
    (unfoldFunctor C n).obj (homotopyCofiber f) ≅
      CochainComplex.mappingCone ((unfoldFunctor C n).map f) :=
  -- Mathlib's `CochainComplex.mappingCone` is defined as `homotopyCofiber`, whose API is used.
  (Hom.isoOfComponents (unfoldHomotopyCofiberXIso f) (by
    rintro i _ rfl
    refine homotopyCofiber.ext_from_X f _ _ (intCast_add_one i) ?_ ?_
    · rw [unfoldFunctor_obj_d, homotopyCofiber_d, homotopyCofiber_d,
        inlX_unfoldHomotopyCofiberXIso_hom_assoc,
        homotopyCofiber.inlX_d ((unfoldFunctor C n).map f) i (i + 1) (i + 1 + 1) rfl rfl,
        homotopyCofiber.inlX_d_assoc f _ _ _ (intCast_add_one i) (intCast_add_one (i + 1))]
      simp
    · rw [unfoldFunctor_obj_d, homotopyCofiber_d, homotopyCofiber_d,
        inrX_unfoldHomotopyCofiberXIso_hom_assoc, homotopyCofiber.inrX_d,
        homotopyCofiber.inrX_d_assoc]
      simp) : _ ≅ homotopyCofiber ((unfoldFunctor C n).map f))

/-- In each degree, `unfoldFunctorObjHomotopyCofiberIso` is compatible with the inclusions of the
shifted source into the mapping cones. -/
@[reassoc (attr := simp)]
theorem inlX_comp_unfoldFunctorObjHomotopyCofiberIso_hom_f (i : ℤ) :
    homotopyCofiber.inlX f _ _ (intCast_add_one i) ≫
        (unfoldFunctorObjHomotopyCofiberIso f).hom.f i =
      homotopyCofiber.inlX ((unfoldFunctor C n).map f) (i + 1) i rfl :=
  inlX_unfoldHomotopyCofiberXIso_hom f i

/-- In each degree, `unfoldFunctorObjHomotopyCofiberIso` is compatible with the inclusions of the
target into the mapping cones. -/
@[reassoc (attr := simp)]
theorem inrX_comp_unfoldFunctorObjHomotopyCofiberIso_hom_f (i : ℤ) :
    homotopyCofiber.inrX f (i : ZMod n) ≫ (unfoldFunctorObjHomotopyCofiberIso f).hom.f i =
      homotopyCofiber.inrX ((unfoldFunctor C n).map f) i :=
  inrX_unfoldHomotopyCofiberXIso_hom f i

/-- The isomorphism `unfoldFunctorObjHomotopyCofiberIso` is compatible with the inclusions of the
target into the mapping cones. -/
@[reassoc (attr := simp)]
theorem unfoldFunctor_map_inr_comp_unfoldFunctorObjHomotopyCofiberIso_hom :
    (unfoldFunctor C n).map (homotopyCofiber.inr f) ≫
        (unfoldFunctorObjHomotopyCofiberIso f).hom =
      CochainComplex.mappingCone.inr ((unfoldFunctor C n).map f) := by
  ext i
  -- The components of both inclusions are `homotopyCofiber.inrX` by definition.
  exact inrX_comp_unfoldFunctorObjHomotopyCofiberIso_hom_f f i

end HomotopyCofiber

end TauCeti.PeriodicComplex
