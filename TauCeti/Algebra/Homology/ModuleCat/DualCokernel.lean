/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical
public import TauCeti.LinearAlgebra.Dual.KernelBaseChange
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero

/-!
# The lowest homology of a complex of projective modules is corepresentable

Let `K` be a complex of `R`-modules whose incoming differential in degree `i` vanishes, with `K.X i`
finite projective and the next term `K.X j` projective. Let `Q` be the cokernel of the dual of the
outgoing differential `d : K.X i → K.X j`. For every `R`-algebra `S`, the homology in degree `i` of
`S ⊗[R] K` is the `S`-module of `R`-linear maps `Q → S`
(`HomologicalComplex.homologyExtendScalarsEquivHomDualCokernel`), and the base change map
`S ⊗[R] Hᵢ(K) → Hᵢ(S ⊗[R] K)` is composition with `R → S`
(`HomologicalComplex.homologyExtendScalarsEquivHomDualCokernel_homologyBaseChange`).

For a complex computing the cohomology of a flat family of sheaves this says that the functor of
global sections of the family is corepresented by a finite module over the base.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* III, 7.7.6.
* D. Mumford, *Abelian Varieties*, §5 and §10.
-/

public section

open CategoryTheory Module TensorProduct

universe u v w

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{w} R) c) {i' i j : ι}

section

variable [Module.Finite R (K.X i)] [Projective R (K.X i)] [Projective R (K.X j)]

/-- If the incoming differential in degree `i` vanishes, the homology in degree `i` of a complex of
projective modules, finite in degree `i`, is the module of linear forms on the cokernel of the dual
of the outgoing differential. -/
noncomputable def homologyEquivDualDualCokernel (hi : c.prev i = i') (hj : c.next i = j)
    (h : K.d i' i = 0) :
    K.homology i ≃ₗ[R] (Dual R (K.X i) ⧸ LinearMap.range (K.d i j).hom.dualMap →ₗ[R] R) :=
  K.homologyEquivOfIncomingDEqZero hi hj (TensorProduct.lid R (K.X i)).symm h
      (p := LinearMap.ker ((K.d i j).hom.baseChange R)) (by
        ext x
        obtain ⟨y, rfl⟩ := (TensorProduct.lid R (K.X i)).symm.surjective x
        simp) ≪≫ₗ
    (K.d i j).hom.kerBaseChangeEquivHomDualCokernel R

/-- The linear form attached to the homology class of a cycle `z` sends the class of `φ` to
`φ z`. -/
@[simp]
theorem homologyEquivDualDualCokernel_moduleCatKerHomologyClass_mk (hi : c.prev i = i')
    (hj : c.next i = j) (h : K.d i' i = 0) (z : LinearMap.ker (K.d i j).hom)
    (φ : Dual R (K.X i)) :
    K.homologyEquivDualDualCokernel hi hj h (K.moduleCatKerHomologyClass hj z)
      (Submodule.Quotient.mk φ) = φ z := by
  rw [homologyEquivDualDualCokernel, LinearEquiv.trans_apply,
    LinearMap.kerBaseChangeEquivHomDualCokernel_apply_mk, moduleCatKerHomologyClass_apply,
    coe_homologyEquivOfIncomingDEqZero_homologyπ, iCycles_moduleCatCyclesMk]
  simp

/-- If the incoming differential in degree `i` vanishes, the homology in degree `i` after extension
of scalars to `S` of a complex of projective modules, finite in degree `i`, is the module of linear
maps to `S` from the cokernel of the dual of the outgoing differential. -/
noncomputable def homologyExtendScalarsEquivHomDualCokernel (hi : c.prev i = i')
    (hj : c.next i = j) (h : K.d i' i = 0) (S : Type v) [CommRing S] [Algebra R S] :
    (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).homology i ≃ₗ[S]
      (Dual R (K.X i) ⧸ LinearMap.range (K.d i j).hom.dualMap →ₗ[R] S) :=
  homologyEquivOfIncomingDEqZero _ hi hj
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).toLinearEquiv (by simp [h])
      (p := LinearMap.ker ((K.d i j).hom.baseChange S)) (by
        let e (n : ι) := (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X n)).toLinearEquiv
        ext x
        obtain ⟨y, rfl⟩ := (e i).surjective x
        have hy : (K.d i j).hom.baseChange S (e i y) =
            e j ((ModuleCat.extendScalars (algebraMap R S)).map (K.d i j) y) :=
          (ConcreteCategory.congr_hom
            (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (K.d i j)) y).symm
        rw [LinearMap.mem_ker, hy, LinearEquiv.map_eq_zero_iff]
        exact (Submodule.mem_map_equiv (e := e i) _).trans (by
          rw [LinearEquiv.symm_apply_apply]
          exact LinearMap.mem_ker)) ≪≫ₗ
    (K.d i j).hom.kerBaseChangeEquivHomDualCokernel S

/-- The base change map in degree `i` is composition with `R → S`. -/
theorem homologyExtendScalarsEquivHomDualCokernel_homologyBaseChange (hi : c.prev i = i')
    (hj : c.next i = j) (h : K.d i' i = 0) (S : Type v) [CommRing S] [Algebra R S]
    (x : K.homology i) :
    K.homologyExtendScalarsEquivHomDualCokernel hi hj h S (K.homologyBaseChange hi hj S (1 ⊗ₜ x)) =
      Algebra.linearMap R S ∘ₗ K.homologyEquivDualDualCokernel hi hj h x := by
  obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective hj x
  ext φ
  rw [homologyBaseChange_tmul_moduleCatKerHomologyClass, homologyExtendScalarsEquivHomDualCokernel,
    LinearEquiv.trans_apply]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [homologyEquivDualDualCokernel_moduleCatKerHomologyClass_mk,
    LinearMap.kerBaseChangeEquivHomDualCokernel_apply_mk, moduleCatKerHomologyClass_apply,
    coe_homologyEquivOfIncomingDEqZero_homologyπ, iCycles_moduleCatCyclesMk,
    Iso.toLinearEquiv_apply, extendScalarsAlgebraMapIso_hom_extendScalarsTmulCycle,
    Module.Dual.baseChange_apply_one_tmul, Algebra.linearMap_apply]

end

end HomologicalComplex
