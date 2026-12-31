/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.KernelQuotient
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Basic

/-!
# The canonical homology base change map

The canonical comparison takes scalar extension of homology to homology of the extended complex.
The kernel-modulo-image model gives its action on classes and criteria for bijectivity; in
particular it is bijective when the coefficient algebra is flat
(`HomologicalComplex.homologyBaseChange_bijective_of_flat`). It is natural in the complex
(`HomologicalComplex.homologyBaseChange_naturality`), also after composition with chain maps out of
the extended complexes (`HomologicalComplex.homologyMap_comp_homologyBaseChange_naturality`).
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct

universe u v w

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{w} R) c)

variable {i' i j : ι} (hi' : c.prev i = i') (hij : c.next i = j)

private theorem extendScalarsTmul_mem_ker (S : Type v) [CommRing S] [Algebra R S]
    (s : S) (z : LinearMap.ker (K.d i j).hom) :
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).inv (s ⊗ₜ[R] z.val) ∈
      LinearMap.ker ((ModuleCat.extendScalars (algebraMap R S)).map (K.d i j)).hom := by
  rw [LinearMap.mem_ker]
  -- The kernel uses linear maps, whereas the tensor rules use the bundled morphisms.
  change (ModuleCat.extendScalars (algebraMap R S)).map (K.d i j)
    ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).inv (s ⊗ₜ[R] z.val)) = 0
  have hz : K.d i j z.val = 0 := LinearMap.mem_ker.mp z.property
  rw [ModuleCat.extendScalars_map_extendScalarsAlgebraMapIso_inv_tmul, hz, tmul_zero, map_zero]

/-- A pure tensor of a scalar and a cycle, regarded as a cycle in the extended complex. -/
def extendScalarsTmulCycle (S : Type v) [CommRing S] [Algebra R S]
    (s : S) (z : LinearMap.ker (K.d i j).hom) :
    LinearMap.ker ((ModuleCat.extendScalars (algebraMap R S)).map (K.d i j)).hom :=
  ⟨(ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).inv (s ⊗ₜ[R] z.val),
    K.extendScalarsTmul_mem_ker S s z⟩

/-- The underlying value of the extended cycle is the inverse image of the pure tensor. -/
@[simp]
theorem extendScalarsTmulCycle_val
    (S : Type v) [CommRing S] [Algebra R S] (s : S) (z : LinearMap.ker (K.d i j).hom) :
    (K.extendScalarsTmulCycle S s z).val =
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).inv (s ⊗ₜ[R] z.val) := (rfl)

/-- In the tensor model the extended cycle is the pure tensor of the scalar and the cycle. -/
theorem extendScalarsAlgebraMapIso_hom_extendScalarsTmulCycle
    (S : Type v) [CommRing S] [Algebra R S] (s : S) (z : LinearMap.ker (K.d i j).hom) :
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).hom
        (K.extendScalarsTmulCycle S s z).val = s ⊗ₜ[R] z.val := by
  rw [K.extendScalarsTmulCycle_val]
  exact (ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X i)).toLinearEquiv
    |>.apply_symm_apply _

include hi' hij

/-- The comparison from scalar extension of homology to homology after scalar extension. -/
def homologyBaseChange (S : Type v) [CommRing S] [Algebra R S] :
    S ⊗[R] K.homology i →ₗ[S]
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).homology i :=
  (K.homologyExtendScalarsLinearEquiv S hi' hij).symm.toLinearMap ∘ₗ
    LinearMap.homologyBaseChange S (K.d i' i).hom (K.d i j).hom ∘ₗ
      (LinearEquiv.baseChange R S _ _ (K.homologyLinearEquiv hi' hij)).toLinearMap

/-- The base-change map sends a pure tensor with the homology class of a cycle to the homology
class of the corresponding tensor cycle. -/
@[simp]
theorem homologyBaseChange_tmul_moduleCatKerHomologyClass
    (S : Type v) [CommRing S] [Algebra R S] (s : S) (z : LinearMap.ker (K.d i j).hom) :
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

/-- The canonical homology base-change map is natural in the complex. -/
theorem homologyBaseChange_naturality {L : HomologicalComplex (ModuleCat.{w} R) c}
    (φ : K ⟶ L) (S : Type v) [CommRing S] [Algebra R S] :
    (homologyMap (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).map φ) i).hom
        ∘ₗ K.homologyBaseChange hi' hij S = L.homologyBaseChange hi' hij S ∘ₗ
          (homologyMap φ i).hom.baseChange S := by
  let H := (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj L).homology i
  let : Module R H := Module.restrictScalars R S H
  let : IsScalarTower R S H := IsScalarTower.restrictScalars R S H
  refine TensorProduct.AlgebraTensorModule.ext fun s x ↦ ?_
  obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective hij x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    homologyBaseChange_tmul_moduleCatKerHomologyClass]
  -- Express both linear maps as morphism applications to use the cycle-class formula.
  change homologyMap (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).map φ) i
      (moduleCatKerHomologyClass _ hij (K.extendScalarsTmulCycle S s z)) =
    L.homologyBaseChange hi' hij S (s ⊗ₜ[R] homologyMap φ i (K.moduleCatKerHomologyClass hij z))
  rw [homologyMap_moduleCatKerHomologyClass, homologyMap_moduleCatKerHomologyClass,
    homologyBaseChange_tmul_moduleCatKerHomologyClass]
  congr 1
  apply Subtype.ext
  -- Give the two subtype values as morphism applications so the component rules match.
  change (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).map φ).f i
      (K.extendScalarsTmulCycle S s z).val = (L.extendScalarsTmulCycle S s _).val
  simp only [Functor.mapHomologicalComplex_map_f, extendScalarsTmulCycle_val]
  exact ModuleCat.extendScalars_map_extendScalarsAlgebraMapIso_inv_tmul (φ.f i) s z.val

/-- Naturality of the canonical homology base-change map followed by chain maps out of the extended
complexes: a commutative square `S ⊗[R] f ≫ ψ' = ψ ≫ g` of chain maps induces a commutative square
on homology. -/
theorem homologyMap_comp_homologyBaseChange_naturality (S : Type v) [CommRing S] [Algebra R S]
    {L : HomologicalComplex (ModuleCat.{w} R) c} {K' L' : HomologicalComplex (ModuleCat S) c}
    {f : K ⟶ L}
    {ψ : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K ⟶ K'}
    {ψ' : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj L ⟶ L'}
    {g : K' ⟶ L'}
    (h : ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).map f ≫ ψ' =
      ψ ≫ g) :
    ((homologyMap ψ' i).hom ∘ₗ L.homologyBaseChange hi' hij S) ∘ₗ
        (homologyMap f i).hom.baseChange S =
      (homologyMap g i).hom ∘ₗ (homologyMap ψ i).hom ∘ₗ K.homologyBaseChange hi' hij S := by
  rw [LinearMap.comp_assoc, ← homologyBaseChange_naturality, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← homologyMap_comp,
    ← homologyMap_comp, h]

/-- Bijectivity of the comparison can be checked in the kernel-modulo-image model. -/
theorem homologyBaseChange_bijective_iff (S : Type v) [CommRing S] [Algebra R S] :
    Function.Bijective (K.homologyBaseChange hi' hij S) ↔
      Function.Bijective (LinearMap.homologyBaseChange S (K.d i' i).hom (K.d i j).hom) :=
  ((K.homologyExtendScalarsLinearEquiv S hi' hij).symm.bijective.of_comp_iff' _).trans
    ((LinearEquiv.baseChange R S _ _ (K.homologyLinearEquiv hi' hij)).bijective.of_comp_iff _)

/-- Surjectivity of the comparison can be checked in the kernel-modulo-image model. -/
theorem homologyBaseChange_surjective_iff (S : Type v) [CommRing S] [Algebra R S] :
    Function.Surjective (K.homologyBaseChange hi' hij S) ↔
      Function.Surjective (LinearMap.homologyBaseChange S (K.d i' i).hom (K.d i j).hom) := by
  simp only [homologyBaseChange, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- **Homology commutes with flat base change**: for a flat `R`-algebra `S` the comparison
`S ⊗[R] Hᵢ(K) → Hᵢ(S ⊗[R] K)` is bijective. -/
theorem homologyBaseChange_bijective_of_flat (S : Type v) [CommRing S] [Algebra R S]
    [Module.Flat R S] : Function.Bijective (K.homologyBaseChange hi' hij S) :=
  (K.homologyBaseChange_bijective_iff hi' hij S).2
    (LinearMap.homologyBaseChange_bijective_of_flat S)

end HomologicalComplex
