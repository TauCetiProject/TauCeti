/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Acyclic
public import TauCeti.Algebra.Homology.Periodic.Shift
public import TauCeti.Algebra.Homology.Periodic.Unfold

/-!
# Exact-acyclic periodic complexes

Let `E` be an exact structure on an additive category `C`. An `n`-periodic complex `K`, indexed by
`ZMod n`, is **exact-acyclic** when in every residue class `r` its differential factors as a
deflation `K^r ↠ Z^(r+1)` followed by an inflation `Z^(r+1) ↣ K^(r+1)`, through conflations
`Z^r ↣ K^r ↠ Z^(r+1)` (`TauCeti.ExactStructure.periodicAcyclic`). This is the periodic form of
Bühler's acyclic complexes over an exact category (`TauCeti.ExactStructure.acyclic`), and is the
class of complexes killed in the periodic derived category of `E`.

A periodic complex is exact-acyclic exactly when its unfolding along the integers
(`TauCeti.PeriodicComplex.unfoldFunctor`) is acyclic
(`TauCeti.ExactStructure.periodicAcyclic_iff_acyclic_unfoldFunctor_obj`). One direction repeats
the cycles along the integers. For the other, the cycles of the unfolding at two congruent
degrees are both kernels of the same differential, so they are canonically isomorphic, and the
cycles at chosen representatives give periodic data.

Unfolding commutes with shifts (`TauCeti.PeriodicComplex.unfoldFunctorObjShiftIso`) and with
mapping cones (`TauCeti.PeriodicComplex.unfoldFunctorObjHomotopyCofiberIso`). Through these
isomorphisms the closure properties of acyclic complexes of integers transfer: exact-acyclic
periodic complexes contain zero and are closed under isomorphisms, shifts and direct sums, and
**Neeman's lemma** holds, the mapping cone of a map between exact-acyclic periodic complexes is
exact-acyclic (`TauCeti.ExactStructure.periodicAcyclic_homotopyCofiber`).

## Main definitions

* `TauCeti.ExactStructure.PeriodicAcyclicData`: a factorization of the differentials of a periodic
  complex through conflations.
* `TauCeti.ExactStructure.periodicAcyclic`: the exact-acyclic periodic complexes.

## Main results

* `TauCeti.ExactStructure.periodicAcyclic_iff_acyclic_unfoldFunctor_obj`: a periodic complex is
  exact-acyclic exactly when its unfolding is acyclic.
* `TauCeti.ExactStructure.periodicAcyclic_homotopyCofiber`: Neeman's lemma for periodic complexes.
* `TauCeti.ExactStructure.periodicAcyclic_biprod`, and instances for isomorphisms, shifts and
  zero.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Definition 10.1 and Lemma 10.3.
* B. Keller, *Chain complexes and stable categories*, Manuscripta Mathematica **67** (1990),
  379–417, Sections 1–4.
* T. Stai, *The triangulated hull of periodic complexes*, Mathematical Research Letters **25**
  (2018), 199–236, Sections 3.1–3.4.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace TauCeti

namespace PeriodicComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {n : ℕ}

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

/-- Casting to residues commutes with adding one; equivalently, the residue classes of
consecutive integers are related in the periodic complex shape. -/
private theorem intCast_add_one (m : ℤ) : (m : ZMod n) + 1 = ((m + 1 : ℤ) : ZMod n) := by
  rw [Int.cast_add, Int.cast_one]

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

/-- The isomorphism `unfoldFunctorObjHomotopyCofiberIso` is compatible with the inclusions of the
target into the mapping cones. -/
@[reassoc (attr := simp)]
theorem unfoldFunctor_map_inr_comp_unfoldFunctorObjHomotopyCofiberIso_hom :
    (unfoldFunctor C n).map (homotopyCofiber.inr f) ≫
        (unfoldFunctorObjHomotopyCofiberIso f).hom =
      CochainComplex.mappingCone.inr ((unfoldFunctor C n).map f) := by
  ext i
  -- The components of both inclusions are `homotopyCofiber.inrX` by definition.
  exact inrX_unfoldHomotopyCofiberXIso_hom f i

end HomotopyCofiber

end PeriodicComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {n : ℕ}

namespace ExactStructure

open PeriodicComplex

variable (E : ExactStructure C)

/-- A witness that an `n`-periodic complex `K` is exact-acyclic for an exact structure `E`:
objects `Z r` for `r : ZMod n` and a factorization `K.X r ↠ Z (r + 1) ↣ K.X (r + 1)` of each
differential such that every `Z r ↣ K.X r ↠ Z (r + 1)` is a conflation. -/
structure PeriodicAcyclicData (K : CochainComplex C (ZMod n)) where
  /-- The objects of cycles. -/
  Z : ZMod n → C
  /-- The inflation of the cycles into the complex. -/
  i (r : ZMod n) : Z r ⟶ K.X r
  /-- The deflation onto the next cycles. -/
  p (r : ZMod n) : K.X r ⟶ Z (r + 1)
  zero (r : ZMod n) : i r ≫ p r = 0
  conflation (r : ZMod n) : E.Conflation (ShortComplex.mk (i r) (p r) (zero r))
  fac (r : ZMod n) : p r ≫ i (r + 1) = K.d r (r + 1)

variable (n) in
/-- An `n`-periodic complex is **exact-acyclic** for an exact structure `E` when each
differential factors as a deflation followed by an inflation,
`K.X r ↠ Z (r + 1) ↣ K.X (r + 1)`, such that every sequence `Z r ↣ K.X r ↠ Z (r + 1)` is a
conflation. -/
def periodicAcyclic : ObjectProperty (CochainComplex C (ZMod n)) :=
  fun K ↦ Nonempty (E.PeriodicAcyclicData K)

/-- A periodic complex is exact-acyclic exactly when it has acyclicity data. -/
theorem periodicAcyclic_iff (K : CochainComplex C (ZMod n)) :
    E.periodicAcyclic n K ↔ Nonempty (E.PeriodicAcyclicData K) :=
  Iff.rfl

variable {E}

/-- Acyclicity data make a periodic complex exact-acyclic. -/
theorem PeriodicAcyclicData.periodicAcyclic {K : CochainComplex C (ZMod n)}
    (h : E.PeriodicAcyclicData K) : E.periodicAcyclic n K :=
  ⟨h⟩

namespace PeriodicAcyclicData

variable {K : CochainComplex C (ZMod n)}

/-- Transporting the cycles of periodic acyclicity data along an equality of residues commutes
with their inflations. -/
private theorem eqToHom_i (h : E.PeriodicAcyclicData K) {r r' : ZMod n} (e : r = r') :
    eqToHom (congrArg h.Z e) ≫ h.i r' = h.i r ≫ (K.XIsoOfEq e).hom := by
  subst e
  simp

/-- Periodic acyclicity data repeated along the integers: acyclicity data for the unfolding. -/
noncomputable def unfold (h : E.PeriodicAcyclicData K) :
    E.AcyclicData ((unfoldFunctor C n).obj K) where
  Z m := h.Z m
  i m := h.i m
  p m := h.p m ≫ eqToHom (congrArg h.Z (intCast_add_one m))
  zero m := by simp [reassoc_of% (h.zero (m : ZMod n))]
  conflation m := E.conflation_of_iso (S := ShortComplex.mk _ _ (h.zero (m : ZMod n)))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso (congrArg h.Z (intCast_add_one m)))
      (by simp) (by simp)) (h.conflation m)
  fac m := by
    rw [Category.assoc, eqToHom_i h (intCast_add_one m), reassoc_of% (h.fac (m : ZMod n)),
      d_comp_XIsoOfEq_hom, unfoldFunctor_obj_d]

end PeriodicAcyclicData

namespace AcyclicData

variable {K : CochainComplex C (ZMod n)} (h : E.AcyclicData ((unfoldFunctor C n).obj K))

include h in
/-- The cycles of acyclicity data for an unfolding are killed by every differential of the
periodic complex. -/
private theorem i_comp_d (a : ℤ) (j : ZMod n) : h.i a ≫ K.d (a : ZMod n) j = 0 := by
  by_cases hj : (ComplexShape.up (ZMod n)).Rel (a : ZMod n) j
  · obtain rfl : j = ((a + 1 : ℤ) : ZMod n) := hj.symm.trans (intCast_add_one a)
    rw [← unfoldFunctor_obj_d, ← h.fac, reassoc_of% (h.zero a), zero_comp]
  · rw [K.shape _ _ hj, comp_zero]

/-- The cycles of acyclicity data for an unfolding at two congruent integers are isomorphic, by an
isomorphism compatible with their inflations: both are kernels of the same differential. -/
private noncomputable def cyclesIso {a b : ℤ} (e : (a : ZMod n) = b) : h.Z a ≅ h.Z b where
  hom := h.liftZ b (h.i a ≫ (K.XIsoOfEq e).hom) (by
    rw [← cancel_mono (h.i (b + 1)), Category.assoc, Category.assoc, h.fac, zero_comp,
      unfoldFunctor_obj_d, XIsoOfEq_hom_comp_d, i_comp_d])
  inv := h.liftZ a (h.i b ≫ (K.XIsoOfEq e.symm).hom) (by
    rw [← cancel_mono (h.i (a + 1)), Category.assoc, Category.assoc, h.fac, zero_comp,
      unfoldFunctor_obj_d, XIsoOfEq_hom_comp_d, i_comp_d])
  hom_inv_id := by
    rw [← cancel_mono (h.i a)]
    simp only [Category.assoc, liftZ_i, liftZ_i_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom,
      XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    -- The identity is typed at `K.X ↑a`, the term of the unfolding only definitionally.
    exact Category.comp_id _
  inv_hom_id := by
    rw [← cancel_mono (h.i b)]
    simp only [Category.assoc, liftZ_i, liftZ_i_assoc, XIsoOfEq_hom_comp_XIsoOfEq_hom,
      XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    -- The identity is typed at `K.X ↑a`, the term of the unfolding only definitionally.
    exact Category.comp_id _

@[reassoc (attr := simp)]
private theorem cyclesIso_hom_i {a b : ℤ} (e : (a : ZMod n) = b) :
    (cyclesIso h e).hom ≫ h.i b = h.i a ≫ (K.XIsoOfEq e).hom :=
  h.liftZ_i _ _ _

/-- The representatives of `r` and `r + 1` are consecutive modulo `n`. -/
private theorem intCast_cast_add_one (r : ZMod n) :
    (((r.cast : ℤ) + 1 : ℤ) : ZMod n) = (((r + 1).cast : ℤ) : ZMod n) := by
  rw [Int.cast_add, Int.cast_one, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast]

/-- Acyclicity data for the unfolding of a periodic complex give periodic acyclicity data: the
cycles in the residue class `r` are those at an integer representative of `r`. -/
noncomputable def periodic : E.PeriodicAcyclicData K where
  Z r := h.Z r.cast
  i r := h.i r.cast ≫ (K.XIsoOfEq (ZMod.intCast_zmod_cast r)).hom
  p r := (K.XIsoOfEq (ZMod.intCast_zmod_cast r)).inv ≫ h.p r.cast ≫
    (cyclesIso h (intCast_cast_add_one r)).hom
  zero r := by simp [reassoc_of% (h.zero (r.cast : ℤ))]
  conflation r := E.conflation_of_iso (S := ShortComplex.mk _ _ (h.zero (r.cast : ℤ)))
    (ShortComplex.isoMk (Iso.refl _) (K.XIsoOfEq (ZMod.intCast_zmod_cast r))
      (cyclesIso h (intCast_cast_add_one r)) (by simp) (by simp)) (h.conflation _)
  fac r := by
    simp only [Category.assoc, cyclesIso_hom_i_assoc]
    rw [reassoc_of% (h.fac (r.cast : ℤ)), unfoldFunctor_obj_d, XIsoOfEq_hom_comp_XIsoOfEq_hom,
      d_comp_XIsoOfEq_hom, XIsoOfEq_inv_comp_d]

end AcyclicData

/-- **A periodic complex is exact-acyclic exactly when its unfolding along the integers is
acyclic.** -/
theorem periodicAcyclic_iff_acyclic_unfoldFunctor_obj (K : CochainComplex C (ZMod n)) :
    E.periodicAcyclic n K ↔ E.acyclic ((unfoldFunctor C n).obj K) :=
  ⟨fun ⟨h⟩ ↦ h.unfold.acyclic,
    fun hK ↦ ((E.acyclic_iff _).1 hK).some.periodic.periodicAcyclic⟩

variable (E)

/-- An exact-acyclic periodic complex stays exact-acyclic under isomorphism of complexes. -/
instance : (E.periodicAcyclic n).IsClosedUnderIsomorphisms where
  of_iso e hK := (E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).2
    (E.acyclic.prop_of_iso ((unfoldFunctor C n).mapIso e)
      ((E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).1 hK))

/-- The zero periodic complex is exact-acyclic. -/
instance : (E.periodicAcyclic n).ContainsZero where
  exists_zero := ⟨HomologicalComplex.zero, HomologicalComplex.isZero_zero,
    (E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).2 (E.acyclic.prop_of_isZero
      ((unfoldFunctor C n).map_isZero HomologicalComplex.isZero_zero))⟩

/-- A shift of an exact-acyclic periodic complex is exact-acyclic. -/
instance : (E.periodicAcyclic n).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun K hK ↦ (E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).2
    (E.acyclic.prop_of_iso (unfoldFunctorObjShiftIso K a).symm
      (E.acyclic.le_shift a _ ((E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).1 hK)))⟩

/-- A direct sum of exact-acyclic periodic complexes is exact-acyclic. -/
theorem periodicAcyclic_biprod {K L : CochainComplex C (ZMod n)} (hK : E.periodicAcyclic n K)
    (hL : E.periodicAcyclic n L) : E.periodicAcyclic n (K ⊞ L) :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (unfoldFunctor C n)
  (E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).2
    (E.acyclic.prop_of_iso ((unfoldFunctor C n).mapBiprod K L).symm
      (E.acyclic_biprod ((E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).1 hK)
        ((E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).1 hL)))

/-- **Neeman's lemma for periodic complexes**: the mapping cone of a map between exact-acyclic
periodic complexes is exact-acyclic. -/
theorem periodicAcyclic_homotopyCofiber {K L : CochainComplex C (ZMod n)} (f : K ⟶ L)
    (hK : E.periodicAcyclic n K) (hL : E.periodicAcyclic n L) :
    E.periodicAcyclic n (homotopyCofiber f) :=
  (E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).2
    (E.acyclic.prop_of_iso (unfoldFunctorObjHomotopyCofiberIso f).symm
      (E.acyclic_mappingCone _ ((E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).1 hK)
        ((E.periodicAcyclic_iff_acyclic_unfoldFunctor_obj _).1 hL)))

end ExactStructure

end TauCeti
