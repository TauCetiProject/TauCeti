/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Smoothness at a point over a field

For a scheme locally of finite presentation over a field, a point is smooth precisely when its
local ring is formally smooth over the field. The local ring of the base is the base field
itself, so this compares the stalk-map definition of the smooth locus with the canonical base
algebra on the source stalk. At the generic point of an integral scheme it tests formal
smoothness of the function field, allowing separable generation to detect generic smoothness.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of k))]

/-- Over a field, smoothness at a point is formal smoothness of its local ring with the
canonical base algebra structure. -/
theorem mem_smoothLocus_iff_formallySmooth_stalk (x : X) :
    x ∈ (X ↘ Spec (.of k)).smoothLocus ↔ Algebra.FormallySmooth k (X.presheaf.stalk x) := by
  let p : Spec (.of k) := (X ↘ Spec (.of k)) x
  have : p.asIdeal.IsPrime := p.isPrime
  let e₀ : k ≃ₐ[k] Localization.AtPrime p.asIdeal :=
    IsLocalization.atUnits k p.asIdeal.primeCompl
      (fun r hr ↦ isUnit_iff_ne_zero.mpr fun h ↦ hr (h ▸ p.asIdeal.zero_mem))
  let e : k ≃+* (Spec (.of k)).presheaf.stalk p :=
    e₀.toRingEquiv.trans (Spec.stalkIso (.of k) p).symm.commRingCatIsoToRingEquiv
  have he : (Hom.stalkMap (X ↘ Spec (.of k)) x).hom.comp e.toRingHom =
      algebraMap k (X.presheaf.stalk x) := by
    ext r
    have h₀ := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := .of k) p) r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h₀
    have her : e r = (Spec.stalkIso (.of k) p).inv.hom (algebraMap k _ r) :=
      congrArg (Spec.stalkIso (.of k) p).inv.hom (e₀.commutes r)
    calc
      _ = (Hom.stalkMap (X ↘ Spec (.of k)) x).hom
          ((Spec.stalkIso (.of k) p).inv.hom (algebraMap k _ r)) :=
        congrArg (Hom.stalkMap (X ↘ Spec (.of k)) x).hom her
      _ = (Hom.stalkMap (X ↘ Spec (.of k)) x).hom
          ((Spec (.of k)).presheaf.germ ⊤ p trivial ((ΓSpecIso (.of k)).inv r)) :=
        congrArg (Hom.stalkMap (X ↘ Spec (.of k)) x).hom h₀
      _ = _ := by
        rw [algebraMap_stalk_eq_baseRingToStalk, baseRingToStalk_apply,
          Modules.baseRingToGlobalSections_apply]
        exact (X ↘ Spec (.of k)).germ_stalkMap_apply ⊤ x trivial _
  rw [Hom.mem_smoothLocus, ← RingHom.formallySmooth_algebraMap, ← he]
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso e.toCommRingCatIso.hom
    (Hom.stalkMap (X ↘ Spec (.of k)) x)).symm

/-- An integral scheme is generically smooth over its base field if its function field is
formally smooth over that field. -/
theorem genericPoint_mem_smoothLocus_of_formallySmooth_functionField [IsIntegral X]
    [Algebra.FormallySmooth k X.functionField] :
    genericPoint X ∈ (X ↘ Spec (.of k)).smoothLocus := by
  rw [mem_smoothLocus_iff_formallySmooth_stalk]
  -- The two canonical base algebra structures are identified by their maps on spectra.
  have h := (X.fromSpecStalk_comp_over (k := k) (genericPoint X)).symm.trans
    (X.fromSpecStalk_genericPoint_comp_over (k := k))
  have he := Spec.map_injective h
  have ha : stalkBaseAlgebra k X (genericPoint X) = functionFieldBaseAlgebra k X :=
    Algebra.algebra_ext _ _ (fun r ↦ ConcreteCategory.congr_hom he r)
  rw [ha]
  infer_instance

end AlgebraicGeometry.Scheme
