/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.Minimal.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.Algebra.Homology.ModuleCat.Minimal.Retract

/-!
# Minimal complexes and their reduction to the residue field

Let `(R, 𝔪, k)` be a local ring. A complex `K` of `R`-modules is minimal when every differential
lands in `𝔪` times its target (`HomologicalComplex.IsMinimal`). This file shows that minimality is
detected after reducing to the residue field, and that the ranks of a minimal complex of free
modules are read off from the homology of its reduction:

* `K` is minimal exactly when the complex `k ⊗_R K` has zero differentials
  (`HomologicalComplex.isMinimal_iff_extendScalars_residueField_d_eq_zero`);
* if `K` is minimal and `Kⁱ` is free, then `dim_k Hⁱ(k ⊗_R K) = rank_R Kⁱ`
  (`HomologicalComplex.IsMinimal.finrank_homology_extendScalars_residueField`);
* consequently, if a minimal complex `N` of free modules is homotopy equivalent to a complex `C`,
  then `rank_R Nⁱ = dim_k Hⁱ(k ⊗_R C)`
  (`HomologicalComplex.IsMinimal.finrank_X_eq_finrank_homology_extendScalars_residueField`).

When `C` is a K-flat cochain complex, for instance a bounded-above complex of projective
modules, the complex `k ⊗_R C` computes the derived tensor product `C ⊗ᴸ_R k`, so the ranks of
a minimal model are the dimensions `dim_k Hⁱ(C ⊗ᴸ_R k)`
(`HomologicalComplex.IsMinimal.finrank_X_eq_finrank_homology_derivedExtendScalars`). In
particular these ranks do not depend on the minimal model, and together with
`CochainComplex.exists_isMinimal_homotopyEquiv` they compute the ranks of the minimal deformation
retract of a bounded complex of finite projective modules.

Over a field, the identity map of `k` placed in two adjacent degrees is a nonzero complex whose
reduction is acyclic. For complexes of finite projective modules with finitely many nonzero terms,
acyclicity of the reduction to `k` characterizes contractibility: the minimal deformation retract
then has rank zero in every degree, so it vanishes
(`HomologicalComplex.nonempty_homotopy_id_zero_iff_acyclic_extendScalars_residueField`). The
finiteness hypotheses are needed: the fraction field of a discrete valuation ring, placed in one
degree, has zero reduction but is not contractible. Applied to mapping cones, this shows that a
morphism of bounded complexes of finite projective modules which becomes a quasi-isomorphism after
reduction to `k` is a homotopy equivalence
(`CochainComplex.exists_homotopyEquiv_hom_eq_of_quasiIso_extendScalars_residueField`).

## Main results

* `HomologicalComplex.isMinimal_iff_extendScalars_residueField_d_eq_zero`: minimality is the
  vanishing of the residual differentials.
* `HomologicalComplex.IsMinimal.finrank_X_eq_finrank_homology_extendScalars_residueField`: the
  ranks of a minimal free model are the dimensions of the residual homology.
* `HomologicalComplex.IsMinimal.finrank_X_eq_finrank_homology_derivedExtendScalars`: the same with
  the derived tensor product `C ⊗ᴸ_R k`, for a K-flat cochain complex `C`.
* `HomologicalComplex.nonempty_homotopy_id_zero_iff_acyclic_extendScalars_residueField`: a complex
  of finite projective modules with finitely many nonzero terms is contractible exactly when its
  reduction to the residue field is acyclic.
* `CochainComplex.exists_homotopyEquiv_hom_eq_of_quasiIso_extendScalars_residueField`: a morphism
  of such cochain complexes whose reduction to the residue field is a quasi-isomorphism is a
  homotopy equivalence.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Section 20.
* The Stacks Project, Lemma 15.77.6 (0BCC), for finite free complexes whose reduction to the
  residue field controls the complex.
-/

public section

open CategoryTheory Limits Module IsLocalRing

universe u w w'

namespace HomologicalComplex

variable {R : Type u} [CommRing R] [IsLocalRing R] {ι : Type*} {c : ComplexShape ι}

section Minimal

variable {K : HomologicalComplex (ModuleCat.{u} R) c}

/-- A complex over a local ring is minimal exactly when its reduction `k ⊗_R K` to the residue
field `k` has zero differentials. -/
theorem isMinimal_iff_extendScalars_residueField_d_eq_zero :
    K.IsMinimal ↔ ∀ i j,
      (((ModuleCat.extendScalars (algebraMap R (ResidueField R))).mapHomologicalComplex c).obj
        K).d i j = 0 := by
  rw [isMinimal_iff_range_le_maximalIdeal_smul]
  refine forall₂_congr fun i j ↦ ?_
  rw [Functor.mapHomologicalComplex_obj_d]
  -- The residue field is the quotient by the maximal ideal, with the quotient map as algebra map.
  exact (Ideal.extendScalars_mk_map_eq_zero_iff (J := maximalIdeal R) (K.d i j)).symm

/-- The differentials of the reduction of a minimal complex to the residue field vanish. -/
theorem IsMinimal.extendScalars_residueField_d_eq_zero (hK : K.IsMinimal) (i j : ι) :
    (((ModuleCat.extendScalars (algebraMap R (ResidueField R))).mapHomologicalComplex c).obj
      K).d i j = 0 :=
  isMinimal_iff_extendScalars_residueField_d_eq_zero.1 hK i j

/-- If `K` is a minimal complex over a local ring `R` with residue field `k` and `Kⁱ` is free,
then the homology of `k ⊗_R K` in degree `i` has dimension the rank of `Kⁱ`. -/
theorem IsMinimal.finrank_homology_extendScalars_residueField (hK : K.IsMinimal) (i : ι)
    [Module.Free R (K.X i)] :
    finrank (ResidueField R)
        ((((ModuleCat.extendScalars (algebraMap R (ResidueField R))).mapHomologicalComplex
          c).obj K).homology i) = finrank R (K.X i) := by
  rw [finrank_homology_eq_finrank_X_of_d_eq_zero _ i (hK.extendScalars_residueField_d_eq_zero _ _)
    (hK.extendScalars_residueField_d_eq_zero _ _), Functor.mapHomologicalComplex_obj_X,
    (ModuleCat.extendScalarsAlgebraMapIso (K.X i)).toLinearEquiv.finrank_eq,
    Module.finrank_baseChange]

/-- **Minimal ranks are residual homology dimensions.** If a minimal complex `N` of free modules
over a local ring `R` with residue field `k` is homotopy equivalent to a complex `C`, then the rank
of `Nⁱ` is the dimension of the homology of `k ⊗_R C` in degree `i`. -/
theorem IsMinimal.finrank_X_eq_finrank_homology_extendScalars_residueField
    {N C : HomologicalComplex (ModuleCat.{u} R) c} (hN : N.IsMinimal) (e : HomotopyEquiv N C)
    (i : ι) [Module.Free R (N.X i)] :
    finrank R (N.X i) = finrank (ResidueField R)
      ((((ModuleCat.extendScalars (algebraMap R (ResidueField R))).mapHomologicalComplex
        c).obj C).homology i) := by
  rw [← hN.finrank_homology_extendScalars_residueField i]
  exact (((ModuleCat.extendScalars _).mapHomotopyEquiv e).toHomologyIso i).toLinearEquiv.finrank_eq

end Minimal

/-- **Residual acyclicity gives a contraction.** Let `C` be a complex of finite projective modules
over a local ring `R` with residue field `k`, with finitely many nonzero terms and indexed by a
shape without loops. Then the identity of `C` is null-homotopic exactly when the complex
`k ⊗_R C` is acyclic. -/
theorem nonempty_homotopy_id_zero_iff_acyclic_extendScalars_residueField
    (hc : ∀ k, ¬ c.Rel k k) (C : HomologicalComplex (ModuleCat.{u} R) c)
    [∀ k, Module.Projective R (C.X k)] [∀ k, Module.Finite R (C.X k)]
    (hC : {k | ¬ IsZero (C.X k)}.Finite) :
    Nonempty (Homotopy (𝟙 C) 0) ↔
      (((ModuleCat.extendScalars (algebraMap R (ResidueField R))).mapHomologicalComplex c).obj
        C).Acyclic := by
  let F := (ModuleCat.extendScalars (algebraMap R (ResidueField R))).mapHomologicalComplex c
  refine ⟨fun ⟨h⟩ i ↦ ?_, fun hC' ↦ ?_⟩
  · -- A null-homotopy of `𝟙 C` maps to one of `𝟙 (k ⊗_R C)`, which then induces zero on homology.
    have h' : Homotopy (𝟙 (F.obj C)) 0 := (Homotopy.ofEq (F.map_id C).symm).trans
      (((ModuleCat.extendScalars _).mapHomotopy h).trans (Homotopy.ofEq (F.map_zero C C)))
    rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero, ← homologyMap_id,
      h'.homologyMap_eq, homologyMap_zero]
  · -- The minimal deformation retract `N` of `C` has rank zero in every degree, so it vanishes and
    -- the identity of `C` is homotopic to a map factoring through `N`.
    obtain ⟨N, e, hN, -, -, hfree⟩ := exists_isMinimal_homotopyEquiv hc C hC
    have hNX (k : ι) : IsZero (N.X k) := by
      have := (hfree k).1
      have := (hfree k).2
      have := ModuleCat.subsingleton_of_isZero ((exactAt_iff_isZero_homology _ _).1 (hC' k))
      have := (finrank_eq_zero_iff_of_free R (N.X k)).1
        ((hN.finrank_X_eq_finrank_homology_extendScalars_residueField e k).trans
          Module.finrank_zero_of_subsingleton)
      exact ModuleCat.isZero_of_subsingleton _
    have he : e.inv ≫ e.hom = 0 := by
      ext k : 1
      rw [comp_f, (hNX k).eq_of_tgt (e.inv.f k) 0, zero_comp, zero_f]
    exact ⟨e.homotopyInvHomId.symm.trans (Homotopy.ofEq he)⟩

section Derived

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (ResidueField R))]

/-- **Minimal ranks are derived residual dimensions.** Let `C` be a K-flat cochain complex over a
local ring `R` with residue field `k`, for instance a bounded-above complex of projective modules.
If a minimal complex `N` of free modules is homotopy equivalent to `C`, then the rank of `Nⁱ` is
the dimension of `Hⁱ(C ⊗ᴸ_R k)`. -/
theorem IsMinimal.finrank_X_eq_finrank_homology_derivedExtendScalars
    {N C : CochainComplex (ModuleCat.{u} R) ℤ} [C.IsKFlat] (hN : N.IsMinimal)
    (e : HomotopyEquiv N C) (i : ℤ) [Module.Free R (N.X i)] :
    finrank R (N.X i) = finrank (ResidueField R)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (ResidueField R)) i).obj
        ((TauCeti.derivedExtendScalars.{u, w, w'} (algebraMap R (ResidueField R))).obj
          (DerivedCategory.Q.obj C))) := by
  rw [hN.finrank_X_eq_finrank_homology_extendScalars_residueField e i]
  -- For K-flat `C`, the derived reduction is the degreewise reduction `k ⊗_R C`.
  exact ((DerivedCategory.homologyFunctor _ i).mapIso
    (TauCeti.derivedExtendScalarsKFlatIso _ C) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app _).toLinearEquiv.finrank_eq.symm

end Derived

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **Residual quasi-isomorphisms are homotopy equivalences.** Let `f : C ⟶ D` be a morphism of
cochain complexes of finite projective modules over a local ring `R` with residue field `k`, each
with finitely many nonzero terms. If `k ⊗_R f` is a quasi-isomorphism, then `f` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_hom_eq_of_quasiIso_extendScalars_residueField
    {C D : CochainComplex (ModuleCat.{u} R) ℤ} (f : C ⟶ D)
    [∀ k, Module.Projective R (C.X k)] [∀ k, Module.Finite R (C.X k)]
    [∀ k, Module.Projective R (D.X k)] [∀ k, Module.Finite R (D.X k)]
    (hC : {k | ¬ IsZero (C.X k)}.Finite) (hD : {k | ¬ IsZero (D.X k)}.Finite)
    (hf : QuasiIso (((ModuleCat.extendScalars (algebraMap R (ResidueField R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f)) :
    ∃ e : HomotopyEquiv C D, e.hom = f := by
  let F := (ModuleCat.extendScalars (algebraMap R (ResidueField R))).mapHomologicalComplex
    (ComplexShape.up ℤ)
  -- The mapping cone of `f` has terms `C^(n + 1) ⊕ D^n`, so it is again a complex of finite
  -- projective modules with finitely many nonzero terms.
  have hX (n : ℤ) : Module.Finite R ((mappingCone f).X n) ∧
      Module.Projective R ((mappingCone f).X n) := by
    let e := (homotopyCofiber.XIsoBiprod f n (n + 1) rfl) ≪≫
      ModuleCat.biprodIsoProd (C.X (n + 1)) (D.X n)
    exact ⟨Module.Finite.equiv e.toLinearEquiv.symm,
      Module.Projective.of_equiv e.toLinearEquiv.symm⟩
  have : ∀ n, Module.Finite R ((mappingCone f).X n) := fun n ↦ (hX n).1
  have : ∀ n, Module.Projective R ((mappingCone f).X n) := fun n ↦ (hX n).2
  have hcone : {n | ¬ IsZero ((mappingCone f).X n)}.Finite := by
    refine ((hC.preimage (add_left_injective 1).injOn).union hD).subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq, mappingCone.isZero_X_iff, not_and_or] at hn
    exact hn
  -- Its reduction `k ⊗_R cone(f) ≅ cone(k ⊗_R f)` is acyclic, so it is contractible.
  have hacyc : (F.obj (mappingCone f)).Acyclic := fun n ↦
    (exactAt_iff_of_quasiIsoAt (mappingCone.mapHomologicalComplexIso f _).hom n).2
      ((quasiIso_iff_acyclic_mappingCone (F.map f)).1 hf n)
  obtain ⟨h⟩ := (nonempty_homotopy_id_zero_iff_acyclic_extendScalars_residueField
    (fun n ↦ by simp) (mappingCone f) hcone).2 hacyc
  -- A contractible mapping cone makes `f` invertible in the homotopy category.
  have : IsIso ((HomotopyCategory.quotient _ _).map f) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
      (HomotopyCategory.mappingCone_triangleh_distinguished f)).1
        ((HomotopyCategory.isZero_quotient_obj_iff _).2 ⟨h⟩)
  refine ⟨{ hom := f, inv := (inv ((HomotopyCategory.quotient _ _).map f)).out
            homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _ ?_
            homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _ ?_ }, rfl⟩ <;>
    simp [HomotopyCategory.quotient_map_out]

end CochainComplex
