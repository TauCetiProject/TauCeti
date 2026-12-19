/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Basic

import TauCeti.RingTheory.Flat.Extensions

/-!
# Homology of a complex of modules whose next cokernel is flat

Let `R` be a commutative ring, with no reducedness or Noetherian hypothesis, and `K` a complex of
`R`-modules. Fix a degree `i` with previous degree `i'` and next degree `j`, and suppose that
`K.X j` and the cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat. Then:

* the base-change comparison from `S ⊗_R H_i(K)` to `H_i(S ⊗_R K)` is bijective for every
  `R`-algebra `S` (`HomologicalComplex.homologyBaseChange_bijective_of_flat_quotient`);
* if moreover `K.X i` is flat and the differential into degree `i` is zero, `H_i(K)` is flat
  (`HomologicalComplex.flat_homology_prev_of_flat_quotient`).

These are `LinearMap.homologyBaseChange_bijective` and `LinearMap.flat_homology` for a complex in
`ModuleCat R`, whose base change is taken with `ModuleCat.extendScalars`, after identifying
homology with kernels modulo images (`HomologicalComplex.homologyLinearEquiv`,
`HomologicalComplex.homologyExtendScalarsLinearEquiv`). Both Grauert's theorem
(`TauCeti.Algebra.Homology.ModuleCat.Grauert`) and fibre vanishing
(`TauCeti.Algebra.Homology.ModuleCat.FiberVanishing`) apply them, once they have shown that the
cokernel is flat.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

variable {i' i j : ι} (hi' : c.prev i = i') (hij : c.next i = j)

private theorem extendScalarsTmul_mem_ker (S : Type u) [CommRing S] [Algebra R S]
    (s : S) (z : LinearMap.ker (K.d i j).hom) :
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).inv (s ⊗ₜ[R] z.val) ∈
      LinearMap.ker ((ModuleCat.extendScalars (algebraMap R S)).map (K.d i j)).hom := by
  rw [LinearMap.mem_ker]
  -- Viewing the differential as a function exposes the composite needed for naturality.
  change (ModuleCat.extendScalars (algebraMap R S)).map (K.d i j)
    ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).inv (s ⊗ₜ[R] z.val)) = 0
  rw [← ModuleCat.comp_apply, ← ModuleCat.extendScalarsAlgebraMapIso_inv_naturality,
    ModuleCat.comp_apply, ModuleCat.ofHom_apply, LinearMap.baseChange_tmul,
    LinearMap.mem_ker.1 z.property, tmul_zero]
  exact map_zero (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X j)).inv.hom

/-- A pure tensor of a scalar and a cycle, regarded as a cycle in the extended complex. -/
def extendScalarsTmulCycle (S : Type u) [CommRing S] [Algebra R S]
    (s : S) (z : LinearMap.ker (K.d i j).hom) :
    LinearMap.ker ((ModuleCat.extendScalars (algebraMap R S)).map (K.d i j)).hom :=
  ⟨(ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).inv (s ⊗ₜ[R] z.val),
    K.extendScalarsTmul_mem_ker S s z⟩

/-- The underlying value of the extended cycle is the inverse image of the pure tensor. -/
@[simp]
theorem extendScalarsTmulCycle_val
    (S : Type u) [CommRing S] [Algebra R S] (s : S) (z : LinearMap.ker (K.d i j).hom) :
    (K.extendScalarsTmulCycle S s z).val =
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).inv (s ⊗ₜ[R] z.val) :=
  (rfl)

/-- In the tensor model the extended cycle is the pure tensor of the scalar and the cycle. -/
theorem extendScalarsAlgebraMapIso_hom_extendScalarsTmulCycle
    (S : Type u) [CommRing S] [Algebra R S] (s : S) (z : LinearMap.ker (K.d i j).hom) :
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).hom
        (K.extendScalarsTmulCycle S s z).val = s ⊗ₜ[R] z.val := by
  rw [K.extendScalarsTmulCycle_val]
  exact (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).toLinearEquiv
    |>.apply_symm_apply _

include hi' hij

/-- The comparison from scalar extension of homology to homology after scalar extension.
It is the tensor-product comparison transported along the kernel-modulo-image equivalences. -/
def homologyBaseChange (S : Type u) [CommRing S] [Algebra R S] :
    S ⊗[R] K.homology i →ₗ[S]
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).homology i :=
  (K.homologyExtendScalarsLinearEquiv S hi' hij).symm.toLinearMap ∘ₗ
    LinearMap.homologyBaseChange S (K.d i' i).hom (K.d i j).hom ∘ₗ
      (LinearEquiv.baseChange R S _ _ (K.homologyLinearEquiv hi' hij)).toLinearMap

/-- The base-change map sends a pure tensor with the homology class of a cycle to the homology
class of the corresponding tensor cycle. -/
@[simp]
theorem homologyBaseChange_tmul_moduleCatKerHomologyClass
    (S : Type u) [CommRing S] [Algebra R S] (s : S) (z : LinearMap.ker (K.d i j).hom) :
    K.homologyBaseChange hi' hij S (s ⊗ₜ[R] K.moduleCatKerHomologyClass hij z) =
      moduleCatKerHomologyClass
        (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K)
        hij (K.extendScalarsTmulCycle S s z) := by
  simp only [homologyBaseChange, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.baseChange_tmul]
  apply K.homologyExtendScalarsLinearEquiv_symm_apply
  simp only [LinearMap.coe_homologyBaseChange_tmul,
    K.coe_homologyLinearEquiv_moduleCatKerHomologyClass, LinearMap.cokernelBaseChangeEquiv_tmul,
    K.extendScalarsAlgebraMapIso_hom_extendScalarsTmulCycle]

/-- Bijectivity of the comparison can be checked in the kernel-modulo-image model. -/
theorem homologyBaseChange_bijective_iff (S : Type u) [CommRing S] [Algebra R S] :
    Function.Bijective (K.homologyBaseChange hi' hij S) ↔
      Function.Bijective (LinearMap.homologyBaseChange S (K.d i' i).hom (K.d i j).hom) :=
  ((K.homologyExtendScalarsLinearEquiv S hi' hij).symm.bijective.of_comp_iff' _).trans
    ((LinearEquiv.baseChange R S _ _ (K.homologyLinearEquiv hi' hij)).bijective.of_comp_iff _)

/-- Surjectivity of the comparison can be checked in the kernel-modulo-image model. -/
theorem homologyBaseChange_surjective_iff (S : Type u) [CommRing S] [Algebra R S] :
    Function.Surjective (K.homologyBaseChange hi' hij S) ↔
      Function.Surjective (LinearMap.homologyBaseChange S (K.d i' i).hom (K.d i j).hom) := by
  simp only [homologyBaseChange, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- **Homology commutes with base change when the next cokernel is flat.** If `K.X j` and the
cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat, then for every
`R`-algebra `S` the homology base-change comparison in degree `i` is bijective. -/
theorem homologyBaseChange_bijective_of_flat_quotient [Module.Flat R (K.X j)]
    [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] (S : Type u) [CommRing S]
    [Algebra R S] :
    Function.Bijective (K.homologyBaseChange hi' hij S) :=
  (K.homologyBaseChange_bijective_iff hi' hij S).2
    (LinearMap.homologyBaseChange_bijective S K.hom_d_comp_hom_d)

/-- **Homology is flat when it is a kernel and the next cokernel is flat.** If `K.X i`, `K.X j`
and the cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat and the
differential into degree `i` is zero, then the homology of `K` in degree `i`, the kernel of `d`, is
flat. -/
theorem flat_homology_prev_of_flat_quotient (hd : K.d i' i = 0) [Module.Flat R (K.X i)]
    [Module.Flat R (K.X j)] [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] :
    Module.Flat R (K.homology i) := by
  let e := K.homologyLinearEquiv hi' hij
  -- The homology in degree `i` sits in `0 → H_i → K.X i → range d → 0`, where `range d` is flat as
  -- a submodule of the flat module `K.X j` with flat quotient.
  have := (LinearMap.range (K.d i j).hom).flat_of_flat_quotient
  have : Module.Flat R (K.X i ⧸ LinearMap.range (K.d i' i).hom) :=
    Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp [hd]))
  have := LinearMap.flat_homology (K.hom_d_comp_hom_d (i := i') (j := i) (k := j))
  exact Module.Flat.of_linearEquiv e

end HomologicalComplex
