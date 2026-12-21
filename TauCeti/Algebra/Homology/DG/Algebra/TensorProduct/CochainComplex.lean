/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.TensorProduct
public import TauCeti.Algebra.Homology.DG.Algebra.ULift
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.GradedObject
public import TauCeti.Algebra.Homology.ModuleCat.Tensor
public import TauCeti.Algebra.Homology.Semisimple.Tensor
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.LinearAlgebra.TensorProduct.ULift

/-!
# Cochain comparison for the signed DG tensor product

The graded comparison is promoted to a comparison of complexes using the signed Leibniz rule, and
it is natural for DG maps. When the two DG algebras share their ring and universe, the comparison
is between native complexes over that ring. In general, lifting both the scalar ring and the
carriers permits factors in independent universes, using native restriction of scalars and tensor
bifunctors.

## Main results

* `TauCeti.dgTensorNativeCochainIso`, `TauCeti.dgTensorNativeCochainIso_hom_tmul`,
  `TauCeti.dgTensorNativeCochainIso_natural`: the comparison of native complexes in one universe,
  its evaluation on homogeneous pure tensors, and its naturality.
* `TauCeti.dgTensorCochainIso`, `TauCeti.dgTensorCochainIso_hom_tmul`,
  `TauCeti.dgTensorCochainIso_natural`: the comparison for factors in independent universes, over
  the lifted scalar ring.
* `TauCeti.quasiIso_toCochainMap_dgTensorMap`: over a commutative semisimple ring (for instance a
  field), the tensor of two quasi-isomorphisms is a quasi-isomorphism, with no boundedness,
  finite-dimensionality or support hypothesis.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti
namespace DGTensorCochain

open IsDGAlgebra DGAlgHom

universe u
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- The terms of the native complex are the homogeneous components of the internal grading. -/
private theorem nativeCochainComplex_X_eq (hA : IsDGAlgebra 𝒜 dA) :
    (nativeCochainComplex hA).X = (InternalGrading.ofDecomposition 𝒜).toGradedObject := by
  funext p
  -- Unfold the thin native-complex wrapper to compare its homogeneous component.
  change (nativeCochainComplex hA).X p =
    ModuleCat.of R ((InternalGrading.ofDecomposition 𝒜).piece p)
  rw [InternalGrading.ofDecomposition_piece 𝒜]
  exact gradedCochainComplex_X p

/-- The native graded tensor comparison in one degree. -/
private noncomputable def degreeIso (hA : IsDGAlgebra 𝒜 dA)
    (hB : IsDGAlgebra ℬ dB) (n : ℤ) :
    (HomologicalComplex.tensorObj (nativeCochainComplex hA) (nativeCochainComplex hB)).X n ≅
      (nativeCochainComplex (isDGAlgebra_gradedTensorGrading hA hB)).X n := by
  let G := InternalGrading.ofDecomposition 𝒜
  let H := InternalGrading.ofDecomposition ℬ
  let eA : (nativeCochainComplex hA).X ≅ G.toGradedObject := eqToIso (nativeCochainComplex_X_eq hA)
  let eB : (nativeCochainComplex hB).X ≅ H.toGradedObject := eqToIso (nativeCochainComplex_X_eq hB)
  let e := (((G.tensorProduct H).isHomogeneous_map
    (GradedTensorProduct.of R 𝒜 ℬ)).pieceEquiv n)
  have hGrade : ModuleCat.of R (((G.tensorProduct H).map
      (GradedTensorProduct.of R 𝒜 ℬ)).piece n) =
      ModuleCat.of R (gradedTensorGrading 𝒜 ℬ n) := by
    rw [gradedTensorGrading_def]
  exact (GradedObject.eval n).mapIso (GradedObject.Monoidal.tensorIso eA eB) ≪≫
    (GradedObject.eval n).mapIso (G.tensorProductGradedObjectIso H) ≪≫
    e.toModuleIso ≪≫ eqToIso hGrade ≪≫ (eqToIso (gradedCochainComplex_X n)).symm

private theorem coe_eqToHom_piece {M : Type u} [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (h : P = Q) (x : P) :
    (eqToHom (congrArg (fun P : Submodule R M ↦ ModuleCat.of R P) h) x : M) = (x : M) := by
  subst Q
  rw [eqToHom_refl, ModuleCat.id_apply]

private theorem nativePieceEq (hA : IsDGAlgebra 𝒜 dA) (n : ℤ) :
    (nativeCochainComplex hA).X n = ModuleCat.of R ((InternalGrading.ofDecomposition 𝒜).piece n) :=
  (gradedCochainComplex_X n).trans (congrArg (fun P : Submodule R A ↦ ModuleCat.of R P)
    (congrFun (InternalGrading.ofDecomposition_piece 𝒜) n).symm)

private theorem coe_nativePieceEq (hA : IsDGAlgebra 𝒜 dA) (n : ℤ)
    (a : (nativeCochainComplex hA).X n) :
    (eqToHom (nativePieceEq hA n) a : A) = (gradedCochainComplexXEquiv n a : A) := by
  rw [gradedCochainComplexXEquiv_apply]
  dsimp only [nativePieceEq]
  rw [← eqToHom_trans (gradedCochainComplex_X n)
    (congrArg (fun P : Submodule R A ↦ ModuleCat.of R P)
      (congrFun (InternalGrading.ofDecomposition_piece 𝒜) n).symm), ModuleCat.comp_apply,
    coe_eqToHom_piece (congrFun (InternalGrading.ofDecomposition_piece 𝒜) n).symm]
  -- Both sides are now the same coercion from the homogeneous submodule.

/-- The graded-object stage of `degreeIso`: on a summand pure tensor it is the ordinary pure
tensor of the two native-piece comparisons. -/
private theorem degreeIso_gradedObject_tmul (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    {p q n : ℤ} (hpq : p + q = n) (a : (nativeCochainComplex hA).X p)
    (b : (nativeCochainComplex hB).X q) :
    (((GradedObject.Monoidal.ιTensorObj
      (nativeCochainComplex hA).X (nativeCochainComplex hB).X p q n hpq ≫
      GradedObject.Monoidal.tensorHom (eqToHom (nativeCochainComplex_X_eq hA))
        (eqToHom (nativeCochainComplex_X_eq hB)) n ≫
      ((InternalGrading.ofDecomposition 𝒜).tensorProductGradedObjectIso
        (InternalGrading.ofDecomposition ℬ)).hom n) (a ⊗ₜ[R] b)) : A ⊗[R] B) =
      (eqToHom (nativePieceEq hA p) a : A) ⊗ₜ[R] (eqToHom (nativePieceEq hB q) b : B) := by
  rw [GradedObject.Monoidal.ι_tensorHom_assoc, ModuleCat.comp_apply]
  simp only [ModuleCat.hom_tensorHom]
  rw [TensorProduct.map_tmul, ModuleCat.comp_apply,
    InternalGrading.tensorProductGradedObjectIso_hom_tmul, GradedObject.eqToHom_proj,
    GradedObject.eqToHom_proj]

/-- The degreewise comparison sends a summand pure tensor to the graded pure tensor. -/
private theorem degreeIso_hom_tmul (hA : IsDGAlgebra 𝒜 dA)
    (hB : IsDGAlgebra ℬ dB)
    {p q n : ℤ} (hpq : p + q = n) (a : (nativeCochainComplex hA).X p)
    (b : (nativeCochainComplex hB).X q) :
    (gradedCochainComplexXEquiv n
      ((degreeIso hA hB n).hom
        ((HomologicalComplex.ιTensorObj
          (nativeCochainComplex hA) (nativeCochainComplex hB) p q n hpq).hom
          (a ⊗ₜ[R] b))) : 𝒜 ᵍ⊗[R] ℬ) =
      (gradedCochainComplexXEquiv p a : A) ᵍ⊗ₜ[R] (gradedCochainComplexXEquiv q b : B) := by
  rw [gradedCochainComplexXEquiv_apply n]
  rw [← ModuleCat.comp_apply]
  dsimp only [degreeIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, GradedObject.eval_map, Category.assoc,
    Iso.symm_hom, eqToIso.inv, eqToHom_trans, eqToHom_refl, Category.comp_id]
  simp only [eqToIso.hom, LinearEquiv.toModuleIso_hom,
    GradedObject.Monoidal.tensorIso_hom]
  repeat rw [ModuleCat.comp_apply]
  rw [coe_eqToHom_piece (gradedTensorGrading_def 𝒜 ℬ n).symm]
  rw [ModuleCat.ofHom_apply]
  simp only [LinearEquiv.coe_toLinearMap]
  rw [LinearMap.IsHomogeneous.coe_pieceEquiv_apply]
  -- The summand inclusion is the native complex's, so the graded-object stage applies.
  change (GradedTensorProduct.of R 𝒜 ℬ)
    (((GradedObject.Monoidal.ιTensorObj
      (nativeCochainComplex hA).X (nativeCochainComplex hB).X p q n hpq ≫
      GradedObject.Monoidal.tensorHom (eqToHom (nativeCochainComplex_X_eq hA))
        (eqToHom (nativeCochainComplex_X_eq hB)) n ≫
      ((InternalGrading.ofDecomposition 𝒜).tensorProductGradedObjectIso
        (InternalGrading.ofDecomposition ℬ)).hom n) (a ⊗ₜ[R] b)) : A ⊗[R] B) = _
  rw [degreeIso_gradedObject_tmul, coe_nativePieceEq, coe_nativePieceEq]

/-- The degreewise tensor comparison commutes with differentials. -/
private theorem degreeIso_comm (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (n : ℤ) :
    (HomologicalComplex.tensorObj (nativeCochainComplex hA) (nativeCochainComplex hB)).d n (n + 1) ≫
        (degreeIso hA hB (n + 1)).hom =
      (degreeIso hA hB n).hom ≫
        (nativeCochainComplex (isDGAlgebra_gradedTensorGrading hA hB)).d n (n + 1) := by
  apply HomologicalComplex.tensorObj_X_hom_ext
  intro p q hpq a b
  apply (gradedCochainComplexXEquiv (n + 1)).injective
  apply Subtype.ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [gradedCochainComplexXEquiv_d, degreeIso_hom_tmul]
  rw [dgTensorDifferential_tmul_of_mem (gradedCochainComplexXEquiv p a).property]
  rw [HomologicalComplex.d_ιTensorObj_tmul (nativeCochainComplex hA) (nativeCochainComplex hB) hpq
    (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
    (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl)
    (show (p + 1) + q = n + 1 from by omega)
    (show p + (q + 1) = n + 1 from by omega)]
  simp only [Units.smul_def, map_add, map_zsmul]
  -- Reassociate the two summand inclusions before applying the degreewise evaluation lemma.
  change
    (gradedCochainComplexXEquiv (n + 1)
      ((degreeIso hA hB (n + 1)).hom
        ((HomologicalComplex.ιTensorObj
          (nativeCochainComplex hA) (nativeCochainComplex hB) (p + 1) q (n + 1)
          (by omega)).hom (((nativeCochainComplex hA).d p (p + 1)).hom a ⊗ₜ[R] b))) : 𝒜 ᵍ⊗[R] ℬ) +
    ((ComplexShape.up ℤ).ε p : ℤ) •
      (gradedCochainComplexXEquiv (n + 1)
        ((degreeIso hA hB (n + 1)).hom
          ((HomologicalComplex.ιTensorObj
            (nativeCochainComplex hA) (nativeCochainComplex hB) p (q + 1) (n + 1)
            (by omega)).hom
              (a ⊗ₜ[R] ((nativeCochainComplex hB).d q (q + 1)).hom b))) : 𝒜 ᵍ⊗[R] ℬ) = _
  rw [degreeIso_hom_tmul, degreeIso_hom_tmul, gradedCochainComplexXEquiv_d,
    gradedCochainComplexXEquiv_d]
  rw [ComplexShape.ε_up_ℤ]

/-- The tensor product of the native cochain complexes of two DG algebras over the same ring and
in the same universe is the native cochain complex of their signed graded tensor product. -/
noncomputable def _root_.TauCeti.dgTensorNativeCochainIso (hA : IsDGAlgebra 𝒜 dA)
    (hB : IsDGAlgebra ℬ dB) :
    HomologicalComplex.tensorObj (nativeCochainComplex hA) (nativeCochainComplex hB) ≅
      nativeCochainComplex (isDGAlgebra_gradedTensorGrading hA hB) :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso hA hB) fun i j hij ↦ by
    have h : i + 1 = j := hij
    subst j
    exact (degreeIso_comm hA hB i).symm

/-- The components of the native tensor comparison are the degreewise comparisons. -/
private theorem dgTensorNativeCochainIso_hom_f (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    (n : ℤ) : (dgTensorNativeCochainIso hA hB).hom.f n = (degreeIso hA hB n).hom := rfl

/-- The native tensor comparison sends a summand pure tensor to the graded pure tensor. -/
theorem _root_.TauCeti.dgTensorNativeCochainIso_hom_tmul (hA : IsDGAlgebra 𝒜 dA)
    (hB : IsDGAlgebra ℬ dB) {p q n : ℤ} (hpq : p + q = n) (a : (nativeCochainComplex hA).X p)
    (b : (nativeCochainComplex hB).X q) :
    (gradedCochainComplexXEquiv n
      ((dgTensorNativeCochainIso hA hB).hom.f n
        ((HomologicalComplex.ιTensorObj
          (nativeCochainComplex hA) (nativeCochainComplex hB) p q n hpq).hom
          (a ⊗ₜ[R] b))) : 𝒜 ᵍ⊗[R] ℬ) =
      (gradedCochainComplexXEquiv p a : A) ᵍ⊗ₜ[R] (gradedCochainComplexXEquiv q b : B) := by
  rw [dgTensorNativeCochainIso_hom_f]
  exact degreeIso_hom_tmul hA hB hpq a b

variable {C D : Type u} [Ring C] [Ring D] [Algebra R C] [Algebra R D]
  {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
  [GradedAlgebra 𝒞] [GradedAlgebra 𝒟] {dC : C →ₗ[R] C} {dD : D →ₗ[R] D}

/-- The native tensor cochain comparison is natural for DG maps. -/
theorem _root_.TauCeti.dgTensorNativeCochainIso_natural {hA : IsDGAlgebra 𝒜 dA}
    {hB : IsDGAlgebra ℬ dB}
    {hC : IsDGAlgebra 𝒞 dC} {hD : IsDGAlgebra 𝒟 dD}
    (f : DGAlgHom hA hC) (g : DGAlgHom hB hD) :
    HomologicalComplex.tensorHom (nativeCochainMap f) (nativeCochainMap g) ≫
      (dgTensorNativeCochainIso hC hD).hom =
      (dgTensorNativeCochainIso hA hB).hom ≫ nativeCochainMap (dgTensorMap f g) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.tensorObj_X_hom_ext
  intro p q hpq a b
  apply (gradedCochainComplexXEquiv n).injective
  apply Subtype.ext
  -- Unwrap categorical composition to the elementwise equality characterized below.
  change
    (gradedCochainComplexXEquiv n
      ((degreeIso hC hD n).hom
        ((HomologicalComplex.tensorHom (nativeCochainMap f) (nativeCochainMap g)).f n
          ((HomologicalComplex.ιTensorObj
            (nativeCochainComplex hA) (nativeCochainComplex hB) p q n hpq).hom
            (a ⊗ₜ[R] b)))) : 𝒞 ᵍ⊗[R] 𝒟) =
    (gradedCochainComplexXEquiv n
      ((nativeCochainMap (dgTensorMap f g)).f n
        ((degreeIso hA hB n).hom
          ((HomologicalComplex.ιTensorObj
            (nativeCochainComplex hA) (nativeCochainComplex hB) p q n hpq).hom
            (a ⊗ₜ[R] b)))) : 𝒞 ᵍ⊗[R] 𝒟)
  rw [HomologicalComplex.ι_tensorHom_apply, degreeIso_hom_tmul,
    nativeCochainMap_f_apply, nativeCochainMap_f_apply, nativeCochainMap_f_apply,
    degreeIso_hom_tmul, dgTensorMap_tmul]
  -- Both sides now coerce the same graded pure tensor.

section UniverseBridge
universe uR uA uB uLift
variable {S : Type uR} {M : Type uA} {N : Type uB}
  [CommRing S] [Ring M] [Algebra S M]

attribute [local instance] ULift.algebra'

variable [Ring N] [Algebra S N]
  {𝓜 : ℤ → Submodule S M} {𝓝 : ℤ → Submodule S N}
  [GradedAlgebra 𝓜] [GradedAlgebra 𝓝]
  {dM : M →ₗ[S] M} {dN : N →ₗ[S] N}
  {hM : IsDGAlgebra 𝓜 dM} {hN : IsDGAlgebra 𝓝 dN}

/-- The native graded tensor equivalence viewed over the lifted scalar ring. -/
private noncomputable def scalarGradedTensorOf :
    M ⊗[S] N ≃ₗ[ULift.{uLift} S] 𝓜 ᵍ⊗[S] 𝓝 :=
  (GradedTensorProduct.of S 𝓜 𝓝).restrictScalars (ULift.{uLift} S)

/-- Compare the graded tensor of lifted carriers with the lift of the original graded tensor. -/
private noncomputable def gradedTensorULiftEquiv :
    uliftGrading.{uR, uA, uLift} 𝓜 ᵍ⊗[ULift.{uLift} S]
      uliftGrading.{uR, uB, uLift} 𝓝 ≃ₗ[ULift.{uLift} S]
      ULift.{uLift} (𝓜 ᵍ⊗[S] 𝓝) :=
  (GradedTensorProduct.of (ULift.{uLift} S) (uliftGrading.{uR, uA, uLift} 𝓜)
    (uliftGrading.{uR, uB, uLift} 𝓝)).symm |>.trans
    (tensorProductULiftEquiv (S := S) (M := M) (N := N)) |>.trans
    (scalarGradedTensorOf.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)) |>.trans
    (ULift.moduleEquiv : ULift.{uLift} (𝓜 ᵍ⊗[S] 𝓝) ≃ₗ[ULift.{uLift} S] 𝓜 ᵍ⊗[S] 𝓝).symm

/-- The graded tensor lift comparison evaluates on pure tensors by lowering both factors. -/
@[simp] private theorem gradedTensorULiftEquiv_tmul (a : ULift.{uLift} M)
    (b : ULift.{uLift} N) :
    (gradedTensorULiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)
      (a ᵍ⊗ₜ[ULift.{uLift} S] b)).down = a.down ᵍ⊗ₜ[S] b.down := by
  rw [gradedTensorULiftEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply (e₁₂ := (GradedTensorProduct.of (ULift.{uLift} S)
      (uliftGrading.{uR, uA, uLift} 𝓜) (uliftGrading.{uR, uB, uLift} 𝓝)).symm)
      (e₂₃ := tensorProductULiftEquiv (S := S) (M := M) (N := N)),
    GradedTensorProduct.tmul, GradedTensorProduct.of_symm_of]
  -- Re-elaborate the pure tensor with the module instances `tensorProductULiftEquiv_tmul` is stated
  -- with; the term above carries the instance path of `GradedTensorProduct.of`'s domain, which
  -- is the same instance up to unfolding `ULift.algebra'`.
  change (ULift.moduleEquiv.symm
      (scalarGradedTensorOf.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)
        (tensorProductULiftEquiv (S := S) (M := M) (N := N)
          (a ⊗ₜ[ULift.{uLift} S] b)))).down = _
  rw [tensorProductULiftEquiv_tmul]
  simp [scalarGradedTensorOf, GradedTensorProduct.tmul]

/-- The graded tensor lift comparison preserves total degree. -/
private theorem isHomogeneous_gradedTensorULiftEquiv :
    LinearMap.IsHomogeneous
      (gradedTensorULiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap
      (gradedTensorGrading (uliftGrading.{uR, uA, uLift} 𝓜) (uliftGrading.{uR, uB, uLift} 𝓝))
      (uliftGrading.{uR, max uA uB, uLift} (gradedTensorGrading 𝓜 𝓝)) 0 := by
  apply LinearMap.isHomogeneous_def.mpr
  intro n x hx
  rw [add_zero]
  refine (gradedTensorGrading_le_of_add_eq (uliftGrading.{uR, uA, uLift} 𝓜)
    (uliftGrading.{uR, uB, uLift} 𝓝) (C := Submodule.comap
      (gradedTensorULiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap
      (uliftGrading.{uR, max uA uB, uLift} (gradedTensorGrading 𝓜 𝓝) n)) ?_) hx
  intro p q hpq a ha b hb
  rw [Submodule.mem_comap, mem_uliftGrading_iff, LinearEquiv.coe_toLinearMap,
    gradedTensorULiftEquiv_tmul]
  rw [mem_uliftGrading_iff] at ha hb
  rw [← hpq]
  exact tmul_mem_gradedTensorGrading 𝓜 𝓝 ha hb

/-- The graded tensor lift comparison commutes with the signed tensor differential. -/
private theorem gradedTensorULiftEquiv_d :
    (gradedTensorULiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap ∘ₗ
      dgTensorDifferential (uliftGrading.{uR, uA, uLift} 𝓜) (uliftGrading.{uR, uB, uLift} 𝓝)
        (uliftDifferential.{uR, uA, uLift} dM) (uliftDifferential.{uR, uB, uLift} dN) =
    uliftDifferential.{uR, max uA uB, uLift} (dgTensorDifferential 𝓜 𝓝 dM dN) ∘ₗ
      (gradedTensorULiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap := by
  apply gradedTensor_linearMap_ext (uliftGrading.{uR, uA, uLift} 𝓜)
    (uliftGrading.{uR, uB, uLift} 𝓝)
  intro p q a ha b _hb
  repeat rw [LinearMap.comp_apply]
  rw [dgTensorDifferential_tmul_of_mem ha b, Units.smul_def, map_add, map_zsmul]
  apply ULift.ext
  simp only [ULift.add_down, ULift.smul_down, LinearEquiv.coe_toLinearMap]
  rw [uliftDifferential_down, gradedTensorULiftEquiv_tmul, gradedTensorULiftEquiv_tmul,
    gradedTensorULiftEquiv_tmul, uliftDifferential_down, uliftDifferential_down]
  rw [dgTensorDifferential_tmul_of_mem ((mem_uliftGrading_iff 𝓜 p a).1 ha) b.down,
    Units.smul_def]

/-- The graded tensor lift comparison induces an isomorphism of native complexes. -/
private noncomputable def gradedTensorULiftCochainIso (hM : IsDGAlgebra 𝓜 dM)
    (hN : IsDGAlgebra 𝓝 dN) :
    nativeCochainComplex (isDGAlgebra_gradedTensorGrading
      (isDGAlgebra_uliftGrading.{uR, uA, max uR uA uB uLift} 𝓜 hM)
      (isDGAlgebra_uliftGrading.{uR, uB, max uR uA uB uLift} 𝓝 hN)) ≅
    nativeCochainComplex (isDGAlgebra_uliftGrading.{uR, max uA uB, max uR uA uB uLift}
      (gradedTensorGrading 𝓜 𝓝) (isDGAlgebra_gradedTensorGrading hM hN)) := by
  refine gradedCochainComplexIsoOfEquiv
    (gradedTensorULiftEquiv.{uR, uA, uB, max uR uA uB uLift} (𝓜 := 𝓜) (𝓝 := 𝓝))
    (isHomogeneous_gradedTensorULiftEquiv.{uR, uA, uB, max uR uA uB uLift})
    (isHomogeneous_gradedTensorULiftEquiv.{uR, uA, uB,
      max uR uA uB uLift}.linearEquiv_symm) ?_
  intro x
  exact (LinearMap.congr_fun
    (gradedTensorULiftEquiv_d.{uR, uA, uB, max uR uA uB uLift}) x).symm

/-- The native cochain isomorphism induced by `gradedTensorULiftEquiv` evaluates by that
equivalence in every degree. -/
private theorem gradedTensorULiftCochainIso_hom_apply (hM : IsDGAlgebra 𝓜 dM)
    (hN : IsDGAlgebra 𝓝 dN) (n : ℤ)
    (x : (nativeCochainComplex (isDGAlgebra_gradedTensorGrading
      (isDGAlgebra_uliftGrading.{uR, uA, max uR uA uB uLift} 𝓜 hM)
      (isDGAlgebra_uliftGrading.{uR, uB, max uR uA uB uLift} 𝓝 hN))).X n) :
    (gradedCochainComplexXEquiv n
      ((gradedTensorULiftCochainIso.{uR, uA, uB, uLift} hM hN).hom.f n x) :
        ULift.{max uR uA uB uLift} (𝓜 ᵍ⊗[S] 𝓝)) =
      gradedTensorULiftEquiv.{uR, uA, uB, max uR uA uB uLift}
        (𝓜 := 𝓜) (𝓝 := 𝓝) (gradedCochainComplexXEquiv n x) := by
  rw [gradedTensorULiftCochainIso,
    gradedCochainComplexXEquiv_gradedCochainComplexIsoOfEquiv_hom_f_apply]

universe uC uD
variable {P : Type uC} {Q : Type uD} [Ring P] [Ring Q] [Algebra S P] [Algebra S Q]
  {𝓟 : ℤ → Submodule S P} {𝓠 : ℤ → Submodule S Q}
  [GradedAlgebra 𝓟] [GradedAlgebra 𝓠] {dP : P →ₗ[S] P} {dQ : Q →ₗ[S] Q}
  {hP : IsDGAlgebra 𝓟 dP} {hQ : IsDGAlgebra 𝓠 dQ}

/-- The graded tensor lift equivalence is natural for maps between four independent carriers. -/
private theorem gradedTensorULiftEquiv_natural (f : DGAlgHom hM hP) (g : DGAlgHom hN hQ) :
    (gradedTensorULiftEquiv.{uR, uC, uD, max uR uA uB uC uD uLift}
      (𝓜 := 𝓟) (𝓝 := 𝓠)).toLinearMap ∘ₗ
      (dgTensorMap (ulift.{uR, uA, uC, max uR uA uB uC uD uLift} f)
        (ulift.{uR, uB, uD, max uR uA uB uC uD uLift} g)).toGradedAlgHom.toAlgHom.toLinearMap =
    (ulift.{uR, max uA uB, max uC uD, max uR uA uB uC uD uLift}
      (dgTensorMap f g)).toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ
      (gradedTensorULiftEquiv.{uR, uA, uB, max uR uA uB uC uD uLift}
        (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap := by
  apply gradedTensor_linearMap_ext
    (uliftGrading.{uR, uA, max uR uA uB uC uD uLift} 𝓜)
    (uliftGrading.{uR, uB, max uR uA uB uC uD uLift} 𝓝)
  intro _p _q a _ha b _hb
  repeat rw [LinearMap.comp_apply]
  apply ULift.ext
  simp only [LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
    DGAlgHom.coe_toGradedAlgHom]
  rw [dgTensorMap_tmul, gradedTensorULiftEquiv_tmul, ulift_down, ulift_down,
    ulift_down, gradedTensorULiftEquiv_tmul, dgTensorMap_tmul]

/-- The graded tensor lift cochain comparison is natural for DG maps. -/
private theorem gradedTensorULiftCochainIso_natural (f : DGAlgHom hM hP) (g : DGAlgHom hN hQ) :
    nativeCochainMap (dgTensorMap (ulift.{uR, uA, uC, max uR uA uB uC uD uLift} f)
      (ulift.{uR, uB, uD, max uR uA uB uC uD uLift} g)) ≫
        (gradedTensorULiftCochainIso.{uR, uC, uD, max uA uB uLift} hP hQ).hom =
    (gradedTensorULiftCochainIso.{uR, uA, uB, max uC uD uLift} hM hN).hom ≫
      nativeCochainMap (ulift.{uR, max uA uB, max uC uD, max uR uA uB uC uD uLift}
        (dgTensorMap f g)) := by
  apply gradedCochainComplex_hom_ext
  intro n x
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [gradedTensorULiftCochainIso_hom_apply, nativeCochainMap_f_apply, nativeCochainMap_f_apply,
    gradedTensorULiftCochainIso_hom_apply]
  exact LinearMap.congr_fun (gradedTensorULiftEquiv_natural.{uR, uA, uB, uLift, uC, uD} f g)
    (gradedCochainComplexXEquiv n x)

/-- Apply both carrier-lift comparisons to a tensor complex simultaneously. -/
private noncomputable def uliftTensorCochainIso (hM : IsDGAlgebra 𝓜 dM)
    (hN : IsDGAlgebra 𝓝 dN) :
    let F := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)
    HomologicalComplex.tensorObj
        (F.obj hM.toCochainComplex.{uR, uA, max uR uB uLift})
        (F.obj hN.toCochainComplex.{uR, uB, max uR uA uLift}) ≅
      HomologicalComplex.tensorObj
        (nativeCochainComplex (isDGAlgebra_uliftGrading.{uR, uA, max uR uA uB uLift} 𝓜 hM))
        (nativeCochainComplex (isDGAlgebra_uliftGrading.{uR, uB, max uR uA uB uLift} 𝓝 hN)) := by
  exact
    { hom := HomologicalComplex.tensorHom
        (uliftCochainIso.{uR, uA, max uB uLift} hM).hom
        (uliftCochainIso.{uR, uB, max uA uLift} hN).hom
      inv := HomologicalComplex.tensorHom
        (uliftCochainIso.{uR, uA, max uB uLift} hM).inv
        (uliftCochainIso.{uR, uB, max uA uLift} hN).inv
      hom_inv_id := by
        simp only [HomologicalComplex.tensorHom, ← HomologicalComplex.mapBifunctorMap_comp,
          Iso.hom_inv_id, HomologicalComplex.mapBifunctorMap_id]
      inv_hom_id := by
        simp only [HomologicalComplex.tensorHom, ← HomologicalComplex.mapBifunctorMap_comp,
          Iso.inv_hom_id, HomologicalComplex.mapBifunctorMap_id] }

/-- Applying both carrier lifts to tensor complexes is natural. -/
private theorem uliftTensorCochainIso_natural (f : DGAlgHom hM hP) (g : DGAlgHom hN hQ) :
    let F := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uC uD uLift} S ≃+* S).toRingHom
        ).mapHomologicalComplex (ComplexShape.up ℤ)
    HomologicalComplex.tensorHom
        (F.map f.toCochainMap.{uR, uA, uC, max uR uB uD uLift})
        (F.map g.toCochainMap.{uR, uB, uD, max uR uA uC uLift}) ≫
      (uliftTensorCochainIso.{uR, uC, uD, max uA uB uLift} hP hQ).hom =
    (uliftTensorCochainIso.{uR, uA, uB, max uC uD uLift} hM hN).hom ≫
      HomologicalComplex.tensorHom
        (nativeCochainMap (ulift.{uR, uA, uC, max uR uA uB uC uD uLift} f))
        (nativeCochainMap (ulift.{uR, uB, uD, max uR uA uB uC uD uLift} g)) := by
  dsimp only [uliftTensorCochainIso]
  simp only [HomologicalComplex.tensorHom, ← HomologicalComplex.mapBifunctorMap_comp]
  rw [uliftCochainIso_natural f, uliftCochainIso_natural g]

/-- Comparison between the tensor of the cochain complexes and the graded DG tensor,
viewed over a common lifted scalar ring. The factors may live in different universes. -/
noncomputable def _root_.TauCeti.dgTensorCochainIso (hM : IsDGAlgebra 𝓜 dM)
    (hN : IsDGAlgebra 𝓝 dN) :
    let F := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)
    HomologicalComplex.tensorObj
        (F.obj hM.toCochainComplex.{uR, uA, max uR uB uLift})
        (F.obj hN.toCochainComplex.{uR, uB, max uR uA uLift}) ≅
      F.obj (isDGAlgebra_gradedTensorGrading hM hN).toCochainComplex.{uR, max uA uB,
        max uR uLift} := by
  exact uliftTensorCochainIso.{uR, uA, uB, uLift} hM hN ≪≫
  dgTensorNativeCochainIso
    (isDGAlgebra_uliftGrading.{uR, uA, max uR uA uB uLift} 𝓜 hM)
    (isDGAlgebra_uliftGrading.{uR, uB, max uR uA uB uLift} 𝓝 hN) ≪≫
  gradedTensorULiftCochainIso.{uR, uA, uB, uLift} hM hN ≪≫
  (uliftCochainIso.{uR, max uA uB, uLift}
    (isDGAlgebra_gradedTensorGrading hM hN)).symm

/-- On a pure tensor in degrees `p` and `q`, the tensor/cochain comparison is the graded pure
tensor of the underlying homogeneous elements. -/
theorem _root_.TauCeti.dgTensorCochainIso_hom_tmul (hM : IsDGAlgebra 𝓜 dM)
    (hN : IsDGAlgebra 𝓝 dN) :
    let F := ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom
    let KM := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      hM.toCochainComplex.{uR, uA, max uR uB uLift}
    let KN := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      hN.toCochainComplex.{uR, uB, max uR uA uLift}
    ∀ {p q n : ℤ} (hpq : p + q = n) (a : KM.X p) (b : KN.X q),
      (F.map (eqToHom ((isDGAlgebra_gradedTensorGrading hM hN
        ).toCochainComplex_X.{uR, max uA uB, max uR uLift} n))
          ((dgTensorCochainIso.{uR, uA, uB, uLift} hM hN).hom.f n
            ((HomologicalComplex.ιTensorObj KM KN p q n hpq).hom
              (a ⊗ₜ[ULift.{max uR uA uB uLift} S] b)))).down.val =
        ((F.map (eqToHom (hM.toCochainComplex_X.{uR, uA, max uR uB uLift} p)) a
          ).down.val ᵍ⊗ₜ[S]
        (F.map (eqToHom (hN.toCochainComplex_X.{uR, uB, max uR uA uLift} q)) b
          ).down.val : 𝓜 ᵍ⊗[S] 𝓝) := by
  dsimp only []
  intro p q n hpq a b
  unfold dgTensorCochainIso
  simp only [Iso.trans_hom, uliftTensorCochainIso]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [HomologicalComplex.ι_tensorHom_apply]
  simp only [Iso.symm_hom]
  rw [uliftCochainIso_inv_down]
  rw [gradedTensorULiftCochainIso_hom_apply.{uR, uA, uB, uLift} hM hN n]
  rw [← uliftDegreeIso_down.{uR, uA, max uB uLift} hM p a,
    ← uliftDegreeIso_down.{uR, uB, max uA uLift} hN q b]
  rw [dgTensorNativeCochainIso_hom_f, degreeIso_hom_tmul, gradedTensorULiftEquiv_tmul]
  rw [uliftCochainIso_hom_f, uliftCochainIso_hom_f]

/-- The tensor/cochain comparison is natural for a pair of DG algebra maps. -/
theorem _root_.TauCeti.dgTensorCochainIso_natural (f : DGAlgHom hM hP)
    (g : DGAlgHom hN hQ) :
    let F := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uC uD uLift} S ≃+* S).toRingHom
        ).mapHomologicalComplex (ComplexShape.up ℤ)
    HomologicalComplex.tensorHom
        (F.map f.toCochainMap.{uR, uA, uC, max uR uB uD uLift})
        (F.map g.toCochainMap.{uR, uB, uD, max uR uA uC uLift}) ≫
      (dgTensorCochainIso.{uR, uC, uD, max uA uB uLift} hP hQ).hom =
    (dgTensorCochainIso.{uR, uA, uB, max uC uD uLift} hM hN).hom ≫
      F.map (dgTensorMap f g).toCochainMap.{uR, max uA uB, max uC uD, max uR uLift} := by
  unfold dgTensorCochainIso
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, uliftTensorCochainIso_natural]
  simp only [Category.assoc]
  rw [reassoc_of% (dgTensorNativeCochainIso_natural
      (ulift.{uR, uA, uC, max uR uA uB uC uD uLift} f)
      (ulift.{uR, uB, uD, max uR uA uB uC uD uLift} g)),
    reassoc_of% (gradedTensorULiftCochainIso_natural.{uR, uA, uB, uLift, uC, uD} f g)]
  simp only [Iso.symm_hom]
  slice_lhs 4 5 =>
    rw [uliftCochainIso_inv_natural.{uR, max uA uB, max uC uD, uLift}
      (dgTensorMap f g)]

universe vR vE vF vG vH vExtra

/-- The signed tensor product preserves quasi-isomorphisms over a commutative semisimple ring (for
instance a field), with independent carrier universes and no boundedness or finite-dimensionality
assumption. -/
theorem _root_.TauCeti.quasiIso_toCochainMap_dgTensorMap {k : Type vR} {E : Type vE}
    {F : Type vF}
    {G : Type vG} {H : Type vH} [CommRing k] [IsSemisimpleRing k] [Ring E] [Ring F] [Ring G]
    [Ring H]
    [Algebra k E] [Algebra k F] [Algebra k G] [Algebra k H]
    {ℰ : ℤ → Submodule k E} {ℱ : ℤ → Submodule k F}
    {𝒢 : ℤ → Submodule k G} {ℋ : ℤ → Submodule k H}
    [GradedAlgebra ℰ] [GradedAlgebra ℱ] [GradedAlgebra 𝒢] [GradedAlgebra ℋ]
    {dE : E →ₗ[k] E} {dF : F →ₗ[k] F} {dG : G →ₗ[k] G} {dH : H →ₗ[k] H}
    {hE : IsDGAlgebra ℰ dE} {hF : IsDGAlgebra ℱ dF}
    {hG : IsDGAlgebra 𝒢 dG} {hH : IsDGAlgebra ℋ dH}
    (f : DGAlgHom hE hG) (g : DGAlgHom hF hH)
    [QuasiIso f.toCochainMap.{vR, vE, vG, max vR vF vH vExtra}]
    [QuasiIso g.toCochainMap.{vR, vF, vH, max vR vE vG vExtra}] :
    QuasiIso (dgTensorMap f g).toCochainMap.{vR, max vE vF, max vG vH, max vR vExtra} := by
  have : IsSemisimpleRing (ULift.{max vR vE vF vG vH vExtra} k) :=
    (ULift.ringEquiv : ULift.{max vR vE vF vG vH vExtra} k ≃+* k).symm.isSemisimpleRing
  let F := ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{max vR vE vF vG vH vExtra} k ≃+* k).toRingHom
  have hf : QuasiIso
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        f.toCochainMap.{vR, vE, vG, max vR vF vH vExtra}) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).2 inferInstance
  have hg : QuasiIso
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        g.toCochainMap.{vR, vF, vH, max vR vE vG vExtra}) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).2 inferInstance
  have hTensor : QuasiIso (HomologicalComplex.tensorHom
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        f.toCochainMap.{vR, vE, vG, max vR vF vH vExtra})
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        g.toCochainMap.{vR, vF, vH, max vR vE vG vExtra})) :=
    CochainComplex.quasiIso_tensorHom_of_isSemisimpleRing _ _
  have hcomp : QuasiIso
      ((dgTensorCochainIso.{vR, vE, vF, max vG vH vExtra} hE hF).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (dgTensorMap f g).toCochainMap.{vR, max vE vF, max vG vH, max vR vExtra}) := by
    rw [← dgTensorCochainIso_natural.{vR, vE, vF, vExtra, vG, vH} f g]
    infer_instance
  have hrestricted : QuasiIso
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (dgTensorMap f g).toCochainMap.{vR, max vE vF, max vG vH, max vR vExtra}) := by
    rwa [quasiIso_iff_comp_left] at hcomp
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).1 hrestricted

end UniverseBridge

end DGTensorCochain
end TauCeti
