/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
public import TauCeti.Data.Matrix.Basis
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.Matrix

/-!
# Mixed cones of cyclic bar constructions

Examples for the mixed cone of a precyclic module.

* The precyclic bar construction of a commutative ring `R` over itself is the constant cyclic module
  `R`, by multiplying the tensor factors. The `b`-homology of its mixed cone is `R` in degree zero
  and vanishes in the other degrees.
* The mixed cone of the zero algebra is zero in every degree.
* The corner embedding `x ↦ E_{rr} x` of an algebra `A` in a matrix algebra over `A` induces a map
  of mixed cones. If `A` is nontrivial and there is more than one index, then it does not commute
  with the degeneracy which inserts the unit in front of a tensor of degree zero.
* For a nonempty finite index type `ι`, the generalized trace identifies the `b`-homology, cyclic,
  negative cyclic and periodic cyclic homology of the mixed cone of `Matrix ι ι R` with those of the
  mixed cone of `R`. In particular the `b`-homology of the mixed cone of `Matrix ι ι R` is `R` in
  degree zero and vanishes in the other degrees.
-/

public section

open CategoryTheory Limits PiTensorProduct
open scoped TensorProduct Simplicial

namespace TauCeti.Examples.PrecyclicCone

section GroundRing

variable (R : Type*) [CommRing R]

private lemma toModuleIso_constantBaseRingEquiv_hom_tprod (n : ℕ) (a : Fin (n + 1) → R) :
    (constantBaseRingEquiv (Fin (n + 1)) R).toLinearEquiv.toModuleIso.hom.hom (tprod R a) =
      ∏ i, a i :=
  constantBaseRingEquiv_tprod a

/-- Multiplying the tensor factors identifies the precyclic bar construction of `R` over itself with
the constant cyclic module `R`. -/
-- In both compatibilities the target is a constant cyclic object, whose terms are `R` and whose
-- structure maps are the identity by definition; the final step composes with that identity.
noncomputable def precyclicBarSelfIso :
    precyclicBar R R ≅ (CyclicObject.const (ModuleCat.of R R)).toPrecyclic :=
  PrecyclicObject.isoMk
    (fun n ↦ (constantBaseRingEquiv (Fin (n + 1)) R).toLinearEquiv.toModuleIso)
    (fun n i ↦ precyclicBar.hom_ext fun a ↦ by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, precyclicBar.δ_tprod,
        show (CyclicObject.const (ModuleCat.of R R)).toPrecyclic.δ i = 𝟙 _ by simp]
      refine (toModuleIso_constantBaseRingEquiv_hom_tprod R n _).trans ?_
      rw [prod_hochschildFace]
      exact (toModuleIso_constantBaseRingEquiv_hom_tprod R (n + 1) a).symm)
    (fun n ↦ precyclicBar.hom_ext fun a ↦ by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, precyclicBar.t_tprod,
        CyclicObject.toPrecyclic_t, CyclicObject.const_t, End.one_asHom]
      refine (toModuleIso_constantBaseRingEquiv_hom_tprod R n _).trans ?_
      refine (Equiv.prod_comp (finRotate (n + 1)).symm a).trans ?_
      exact (toModuleIso_constantBaseRingEquiv_hom_tprod R n a).symm)

/-- `precyclicBarSelfIso` multiplies the entries of a pure tensor. -/
lemma precyclicBarSelfIso_hom_app_tprod (n : ℕ) (a : Fin (n + 1) → R) :
    ((precyclicBarSelfIso R).hom.app n).hom (tprod R a) = ∏ i, a i := by
  rw [precyclicBarSelfIso, PrecyclicObject.isoMk_hom_app]
  exact toModuleIso_constantBaseRingEquiv_hom_tprod R n a

/-- In natural degrees, the `b`-homology of the mixed cone of the precyclic bar construction of `R`
over itself is that of the alternating constant complex, through the comparison from the mixed cone
to the mixed complex. -/
noncomputable def homologyIso (n : ℕ) :
    (precyclicBar R R).mixedCone.complex.homology n ≅
      (ChainComplex.alternatingConst.obj (ModuleCat.of R R)).homology n :=
  (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
      ((PrecyclicObject.mixedConeFunctor _ ⋙ MixedComplex.forget _).mapIso
        (precyclicBarSelfIso R)) ≪≫
    (CyclicObject.const (ModuleCat.of R R)).mixedConeHomologyIso n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (eqToIso (CyclicObject.toPrecyclic_hochschildComplex _) ≪≫
        AlgebraicTopology.alternatingFaceMapComplexConst.app (ModuleCat.of R R))

/-- The `b`-homology of the mixed cone of `R` over itself is `R` in degree zero. -/
noncomputable def homologyZeroIso :
    (precyclicBar R R).mixedCone.complex.homology (0 : ℕ) ≅ ModuleCat.of R R :=
  homologyIso R 0 ≪≫ ChainComplex.alternatingConstHomologyZero _

/-- The `b`-homology of the mixed cone of `R` over itself vanishes in nonzero degrees. -/
theorem isZero_homology_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    IsZero ((precyclicBar R R).mixedCone.complex.homology i) := by
  obtain ⟨n, rfl⟩ | h := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · exact ((ChainComplex.alternatingConst_exactAt _ n (by simpa using hi)).isZero_homology).of_iso
      (homologyIso R n)
  · exact ShortComplex.isZero_homology_of_isZero_X₂ _ ((precyclicBar R R).isZero_mixedCone_X h)

end GroundRing

section Zero

/-- The mixed cone of the precyclic bar construction of the zero algebra is zero in every degree. -/
example (R : Type*) [CommRing R] (A : Type*) [NonUnitalRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [Subsingleton A] (i : ℤ) :
    IsZero ((precyclicBar R A).mixedCone.complex.X i) := by
  refine PrecyclicObject.isZero_mixedCone_X_of_isZero _ (fun n ↦ ?_) i
  have h : ∀ a : Fin (n + 1) → A, tprod R a = 0 := fun a ↦
    (tprod R).map_coord_zero 0 (Subsingleton.elim _ _)
  rw [IsZero.iff_id_eq_zero]
  exact precyclicBar.hom_ext fun a ↦ by simp [h a]

end Zero

section Corner

variable (R : Type*) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The map of mixed cones induced by the corner embedding `x ↦ E_{rr} x`. -/
noncomputable def cornerMap {A : Type*} [NonUnitalRing A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] (r : ι) :
    (precyclicBar R A).mixedCone ⟶ (precyclicBar R (Matrix ι ι A)).mixedCone :=
  PrecyclicObject.mixedConeMap (precyclicBarMap (Matrix.singleNonUnitalAlgHom R r))

/-- If `A` is nontrivial and there is an index `q ≠ r`, the corner embedding does not commute with
the degeneracy which inserts the unit in front of a tensor of degree zero: the image of `1 ⊗ 1` is
`E_{rr} ⊗ E_{rr}`, not `1 ⊗ E_{rr}`. -/
theorem precyclicBarMap_corner_tprod_cons_one_ne {A : Type*} [Ring A] [Algebra R A]
    [Nontrivial A] {q r : ι} (hqr : q ≠ r) :
    ((precyclicBarMap (Matrix.singleNonUnitalAlgHom R (A := A) r)).app 1).hom
        (tprod R (Fin.cons 1 fun _ ↦ 1)) ≠
      tprod R (Fin.cons 1 fun _ ↦ Matrix.single r r 1) := by
  intro h
  rw [precyclicBarMap_app_tprod] at h
  -- Multiply the `(q, q)` entry of the first factor by the `(r, r)` entry of the second.
  have h' := congr(lift ((MultilinearMap.mkPiAlgebraFin R 2 A).compLinearMap
    ![Matrix.entryLinearMap R A q q, Matrix.entryLinearMap R A r r]) $h)
  simp [hqr.symm] at h'

end Corner

section Matrix

variable (R : Type*) [CommRing R] (ι : Type) [Fintype ι] [Nonempty ι]

/-- The `b`-homology of the mixed cone of a matrix algebra over `R` is that of `R`. -/
noncomputable example (i : ℤ) :
    (precyclicBar R (Matrix ι ι R)).mixedCone.complex.homology i ≅
      (precyclicBar R R).mixedCone.complex.homology i :=
  isoOfQuasiIsoAt (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R R ι)).hom i

/-- The `b`-homology of the mixed cone of a matrix algebra over `R` is `R` in degree zero. -/
noncomputable example :
    (precyclicBar R (Matrix ι ι R)).mixedCone.complex.homology (0 : ℕ) ≅ ModuleCat.of R R :=
  isoOfQuasiIsoAt (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R R ι)).hom _ ≪≫
    homologyZeroIso R

/-- The `b`-homology of the mixed cone of a matrix algebra over `R` vanishes in nonzero degrees. -/
example {i : ℤ} (hi : i ≠ 0) :
    IsZero ((precyclicBar R (Matrix ι ι R)).mixedCone.complex.homology i) :=
  (isZero_homology_of_ne_zero R hi).of_iso
    (isoOfQuasiIsoAt (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R R ι)).hom i)

/-- The cyclic homology of a matrix algebra over `R` is that of `R`. -/
noncomputable example (i : ℤ) : (precyclicBar R (Matrix ι ι R)).mixedCone.cyclic.homology i ≅
    (precyclicBar R R).mixedCone.cyclic.homology i :=
  isoOfQuasiIsoAt
    (MixedComplex.cyclicMap (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R R ι))) i

/-- The negative cyclic homology of a matrix algebra over `R` is that of `R`. -/
noncomputable example (i : ℤ) :
    (precyclicBar R (Matrix ι ι R)).mixedCone.negativeCyclic.homology i ≅
    (precyclicBar R R).mixedCone.negativeCyclic.homology i :=
  isoOfQuasiIsoAt (MixedComplex.negativeCyclicMap
    (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R R ι))) i

/-- The periodic cyclic homology of a matrix algebra over `R` is that of `R`. -/
noncomputable example (i : ℤ) :
    (precyclicBar R (Matrix ι ι R)).mixedCone.periodicCyclic.homology i ≅
    (precyclicBar R R).mixedCone.periodicCyclic.homology i :=
  isoOfQuasiIsoAt (MixedComplex.periodicCyclicMap
    (PrecyclicObject.mixedConeMap (precyclicBarMatrixTrace R R ι))) i

end Matrix

end TauCeti.Examples.PrecyclicCone
