/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.TensorProduct
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.CochainComplex
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.GradedObject
public import TauCeti.Algebra.Homology.ModuleCat.Tensor
public import TauCeti.Algebra.Homology.Semisimple
public import TauCeti.Algebra.Homology.Bifunctor.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
/-!
# Cochain comparison for the signed DG tensor product

The graded comparison is promoted to a comparison of complexes using the signed Leibniz rule.
The comparison is natural for DG maps. A lift of both the scalar ring and the carriers permits
factors in independent universes, using native restriction of scalars and tensor bifunctors.

* tensorCochainIso: comparison with the tensor of the underlying complexes.
* dgTensorMap_quasiIso: the tensor of two quasi-isomorphisms over a field is a quasi-isomorphism.

The second result imposes no boundedness, finite-dimensionality or support hypothesis.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti
namespace DGTensorCochain

universe u
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- The native graded complex of a DG algebra before lifting its carrier. -/
noncomputable abbrev rawComplex (hA : IsDGAlgebra 𝒜 dA) :=
  gradedCochainComplex 𝒜 dA
    (LinearMap.isHomogeneous_def.mpr fun _ _ ha ↦ hA.map_mem ha)
    (fun _ x ↦ hA.sq_zero x)

/-- The native graded tensor comparison in one degree. -/
noncomputable def degreeIso (hA : IsDGAlgebra 𝒜 dA)
    (hB : IsDGAlgebra ℬ dB) (n : ℤ) :
    (HomologicalComplex.tensorObj (rawComplex hA) (rawComplex hB)).X n ≅
      (rawComplex (isDGAlgebra_gradedTensorGrading hA hB)).X n := by
  let G := InternalGrading.ofDecomposition 𝒜
  let H := InternalGrading.ofDecomposition ℬ
  have hG : G.piece = 𝒜 := InternalGrading.ofDecomposition_piece 𝒜
  have hH : H.piece = ℬ := InternalGrading.ofDecomposition_piece ℬ
  have hKA : (rawComplex hA).X = G.toGradedObject := by
    funext p
    change (rawComplex hA).X p = ModuleCat.of R (G.piece p)
    rw [hG]
    exact gradedCochainComplex_X p
  have hKB : (rawComplex hB).X = H.toGradedObject := by
    funext p
    change (rawComplex hB).X p = ModuleCat.of R (H.piece p)
    rw [hH]
    exact gradedCochainComplex_X p
  let eA : (rawComplex hA).X ≅ G.toGradedObject := eqToIso hKA
  let eB : (rawComplex hB).X ≅ H.toGradedObject := eqToIso hKB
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
  rfl

private theorem rawPieceEq (hA : IsDGAlgebra 𝒜 dA) (n : ℤ) :
    (rawComplex hA).X n = ModuleCat.of R ((InternalGrading.ofDecomposition 𝒜).piece n) :=
  (gradedCochainComplex_X n).trans (congrArg (fun P : Submodule R A ↦ ModuleCat.of R P)
    (congrFun (InternalGrading.ofDecomposition_piece 𝒜) n).symm)

private theorem coe_rawPieceEq (hA : IsDGAlgebra 𝒜 dA) (n : ℤ)
    (a : (rawComplex hA).X n) :
    (eqToHom (rawPieceEq hA n) a : A) = (gradedCochainComplexXEquiv n a : A) := by
  dsimp only [rawPieceEq, gradedCochainComplexXEquiv]
  rw [← eqToHom_trans (gradedCochainComplex_X n)
    (congrArg (fun P : Submodule R A ↦ ModuleCat.of R P)
      (congrFun (InternalGrading.ofDecomposition_piece 𝒜) n).symm), ModuleCat.comp_apply,
    coe_eqToHom_piece (congrFun (InternalGrading.ofDecomposition_piece 𝒜) n).symm,
    Iso.toLinearEquiv_apply]
  rfl

/-- The degreewise comparison sends a summand pure tensor to the graded pure tensor. -/
theorem degreeIso_hom_tmul (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB)
    {p q n : ℤ} (hpq : p + q = n) (a : (rawComplex hA).X p)
    (b : (rawComplex hB).X q) :
    (gradedCochainComplexXEquiv n
      ((degreeIso hA hB n).hom
        ((HomologicalComplex.ιTensorObj (rawComplex hA) (rawComplex hB) p q n hpq).hom
          (a ⊗ₜ[R] b))) : 𝒜 ᵍ⊗[R] ℬ) =
      (gradedCochainComplexXEquiv p a : A) ᵍ⊗ₜ[R] (gradedCochainComplexXEquiv q b : B) := by
  dsimp only [gradedCochainComplexXEquiv]
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply]
  rw [← ModuleCat.comp_apply]
  dsimp only [degreeIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, GradedObject.eval_map, Category.assoc,
    Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  simp only [eqToIso.hom, LinearEquiv.toModuleIso_hom,
    GradedObject.Monoidal.tensorIso_hom]
  repeat rw [ModuleCat.comp_apply]
  rw [coe_eqToHom_piece (gradedTensorGrading_def 𝒜 ℬ n).symm]
  rw [ModuleCat.ofHom_apply]
  simp only [LinearEquiv.coe_toLinearMap]
  rw [LinearMap.IsHomogeneous.coe_pieceEquiv_apply]
  change (GradedTensorProduct.of R 𝒜 ℬ)
    (((GradedObject.Monoidal.ιTensorObj (rawComplex hA).X (rawComplex hB).X p q n hpq ≫
      GradedObject.Monoidal.tensorHom _ _ n ≫
      ((InternalGrading.ofDecomposition 𝒜).tensorProductGradedObjectIso
        (InternalGrading.ofDecomposition ℬ)).hom n) (a ⊗ₜ[R] b)) : A ⊗[R] B) = _
  rw [GradedObject.Monoidal.ι_tensorHom_assoc]
  rw [ModuleCat.comp_apply]
  simp only [ModuleCat.hom_tensorHom]
  rw [TensorProduct.map_tmul, ModuleCat.comp_apply,
    InternalGrading.tensorProductGradedObjectIso_hom_tmul]
  rw [GradedObject.eqToHom_proj, GradedObject.eqToHom_proj]
  change (GradedTensorProduct.of R 𝒜 ℬ)
    ((eqToHom (rawPieceEq hA p) a : A) ⊗ₜ[R] (eqToHom (rawPieceEq hB q) b : B)) = _
  rw [coe_rawPieceEq, coe_rawPieceEq]
  rfl

/-- The degreewise tensor comparison commutes with differentials. -/
theorem degreeIso_comm (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (n : ℤ) :
    (HomologicalComplex.tensorObj (rawComplex hA) (rawComplex hB)).d n (n + 1) ≫
        (degreeIso hA hB (n + 1)).hom =
      (degreeIso hA hB n).hom ≫
        (rawComplex (isDGAlgebra_gradedTensorGrading hA hB)).d n (n + 1) := by
  apply HomologicalComplex.tensorObj_X_hom_ext
  intro p q hpq a b
  apply (gradedCochainComplexXEquiv (n + 1)).injective
  apply Subtype.ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [gradedCochainComplexXEquiv_d, degreeIso_hom_tmul]
  rw [dgTensorDifferential_tmul_of_mem (gradedCochainComplexXEquiv p a).property]
  rw [HomologicalComplex.d_ιTensorObj_tmul (rawComplex hA) (rawComplex hB) hpq
    (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
    (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl)
    (show (p + 1) + q = n + 1 from by omega)
    (show p + (q + 1) = n + 1 from by omega)]
  simp only [Units.smul_def, map_add, map_zsmul]
  change
    (gradedCochainComplexXEquiv (n + 1)
      ((degreeIso hA hB (n + 1)).hom
        ((HomologicalComplex.ιTensorObj (rawComplex hA) (rawComplex hB) (p + 1) q (n + 1)
          (by omega)).hom (((rawComplex hA).d p (p + 1)).hom a ⊗ₜ[R] b))) : 𝒜 ᵍ⊗[R] ℬ) +
    ((ComplexShape.up ℤ).ε p : ℤ) •
      (gradedCochainComplexXEquiv (n + 1)
        ((degreeIso hA hB (n + 1)).hom
          ((HomologicalComplex.ιTensorObj (rawComplex hA) (rawComplex hB) p (q + 1) (n + 1)
            (by omega)).hom (a ⊗ₜ[R] ((rawComplex hB).d q (q + 1)).hom b))) : 𝒜 ᵍ⊗[R] ℬ) = _
  rw [degreeIso_hom_tmul, degreeIso_hom_tmul, gradedCochainComplexXEquiv_d,
    gradedCochainComplexXEquiv_d]
  rfl

/-- The signed DG tensor complex is the tensor of the native underlying complexes. -/
noncomputable def rawTensorIso (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    HomologicalComplex.tensorObj (rawComplex hA) (rawComplex hB) ≅
      rawComplex (isDGAlgebra_gradedTensorGrading hA hB) :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso hA hB) fun i j hij ↦ by
    have h : i + 1 = j := hij
    subst j
    exact (degreeIso_comm hA hB i).symm

variable {C D : Type u} [Ring C] [Ring D] [Algebra R C] [Algebra R D]
  {𝒞 : ℤ → Submodule R C} {𝒟 : ℤ → Submodule R D}
  [GradedAlgebra 𝒞] [GradedAlgebra 𝒟] {dC : C →ₗ[R] C} {dD : D →ₗ[R] D}

/-- The native graded-complex map induced by a DG algebra homomorphism. -/
noncomputable def rawMap {hA : IsDGAlgebra 𝒜 dA} {hC : IsDGAlgebra 𝒞 dC}
    (f : DGAlgHom hA hC) : rawComplex hA ⟶ rawComplex hC :=
  gradedCochainComplexHom f.toGradedAlgHom.toAlgHom.toLinearMap
    f.toGradedAlgHom.isHomogeneous_toLinearMap (fun _ x ↦ by simp)

/-- The native tensor cochain comparison is natural for DG maps. -/
theorem rawTensorIso_natural {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    {hC : IsDGAlgebra 𝒞 dC} {hD : IsDGAlgebra 𝒟 dD}
    (f : DGAlgHom hA hC) (g : DGAlgHom hB hD) :
    HomologicalComplex.tensorHom (rawMap f) (rawMap g) ≫ (rawTensorIso hC hD).hom =
      (rawTensorIso hA hB).hom ≫ rawMap (dgTensorMap f g) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.tensorObj_X_hom_ext
  intro p q hpq a b
  apply (gradedCochainComplexXEquiv n).injective
  apply Subtype.ext
  change
    (gradedCochainComplexXEquiv n
      ((degreeIso hC hD n).hom
        ((HomologicalComplex.tensorHom (rawMap f) (rawMap g)).f n
          ((HomologicalComplex.ιTensorObj (rawComplex hA) (rawComplex hB) p q n hpq).hom
            (a ⊗ₜ[R] b)))) : 𝒞 ᵍ⊗[R] 𝒟) =
    (gradedCochainComplexXEquiv n
      ((rawMap (dgTensorMap f g)).f n
        ((degreeIso hA hB n).hom
          ((HomologicalComplex.ιTensorObj (rawComplex hA) (rawComplex hB) p q n hpq).hom
            (a ⊗ₜ[R] b)))) : 𝒞 ᵍ⊗[R] 𝒟)
  dsimp only [rawMap]
  erw [HomologicalComplex.ι_tensorHom_apply, degreeIso_hom_tmul,
    gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
      gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
      gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply, degreeIso_hom_tmul,
      dgTensorMap_tmul]
  rfl

private theorem tensorHom_quasiIso_field {k : Type u} [Field k]
    {K₁ K₂ L₁ L₂ : CochainComplex (ModuleCat k) ℤ}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) [QuasiIso f]
    [QuasiIso g] : QuasiIso
      (HomologicalComplex.tensorHom f g) := by
  let e := HomotopyEquiv.mapBifunctor (MonoidalCategory.curriedTensor (ModuleCat k))
    (ComplexShape.up ℤ) (HomotopyEquiv.ofQuasiIso f) (HomotopyEquiv.ofQuasiIso g)
  have : QuasiIso e.hom := inferInstance
  simpa only [e, HomotopyEquiv.mapBifunctor_hom, HomotopyEquiv.ofQuasiIso_hom] using this

/-- Tensor preservation over a field when all carriers have a common universe. -/
theorem raw_dgTensorMap_quasiIso {k E F G H : Type u} [Field k]
    [Ring E] [Ring F] [Ring G] [Ring H]
    [Algebra k E] [Algebra k F] [Algebra k G] [Algebra k H]
    {ℰ : ℤ → Submodule k E} {ℱ : ℤ → Submodule k F}
    {𝒢 : ℤ → Submodule k G} {ℋ : ℤ → Submodule k H}
    [GradedAlgebra ℰ] [GradedAlgebra ℱ] [GradedAlgebra 𝒢] [GradedAlgebra ℋ]
    {dE : E →ₗ[k] E} {dF : F →ₗ[k] F} {dG : G →ₗ[k] G} {dH : H →ₗ[k] H}
    {hE : IsDGAlgebra ℰ dE} {hF : IsDGAlgebra ℱ dF}
    {hG : IsDGAlgebra 𝒢 dG} {hH : IsDGAlgebra ℋ dH}
    (f : DGAlgHom hE hG) (g : DGAlgHom hF hH)
    [QuasiIso (rawMap f)] [QuasiIso (rawMap g)] : QuasiIso (rawMap (dgTensorMap f g)) := by
  have : QuasiIso (HomologicalComplex.tensorHom (rawMap f) (rawMap g)) :=
    tensorHom_quasiIso_field _ _
  have hmap : rawMap (dgTensorMap f g) = (rawTensorIso hE hF).inv ≫
      HomologicalComplex.tensorHom (rawMap f) (rawMap g) ≫ (rawTensorIso hG hH).hom := by
    symm
    rw [rawTensorIso_natural, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hmap]
  infer_instance

/-- A differential-compatible homogeneous linear equivalence gives an isomorphism of complexes. -/
noncomputable def rawIsoOfEquiv {hA : IsDGAlgebra 𝒜 dA} {hC : IsDGAlgebra 𝒞 dC}
    (e : A ≃ₗ[R] C) (he : LinearMap.IsHomogeneous e.toLinearMap 𝒜 𝒞 0)
    (hd : ∀ x : A, dC (e x) = e (dA x)) : rawComplex hA ≅ rawComplex hC := by
  have hi : LinearMap.IsHomogeneous e.symm.toLinearMap 𝒞 𝒜 0 := he.linearEquiv_symm
  have hdi (x : C) : dA (e.symm x) = e.symm (dC x) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, ← hd, LinearEquiv.apply_symm_apply]
  let f : rawComplex hA ⟶ rawComplex hC :=
    gradedCochainComplexHom e.toLinearMap he (fun _ x ↦ hd x)
  let g : rawComplex hC ⟶ rawComplex hA :=
    gradedCochainComplexHom e.symm.toLinearMap hi (fun _ x ↦ hdi x)
  exact {
    hom := f
    inv := g
    hom_inv_id := by
      apply gradedCochainComplex_hom_ext
      intro p x
      simp only [f, g, HomologicalComplex.comp_f, ModuleCat.hom_comp,
        LinearMap.comp_apply, gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
    inv_hom_id := by
      apply gradedCochainComplex_hom_ext
      intro p x
      simp only [f, g, HomologicalComplex.comp_f, ModuleCat.hom_comp,
        LinearMap.comp_apply, gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] }

section UniverseBridge
universe uR uA uB uLift
variable {S : Type uR} {M : Type uA} {N : Type uB}
  [CommRing S] [Ring M] [Algebra S M]

/-- The original algebra regarded as an algebra over the lifted scalar ring. -/
local instance liftBaseAlgebra : Algebra (ULift.{uLift} S) M :=
  Algebra.compHom M (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom

/-- The base ring regarded as an algebra over its scalar lift. -/
local instance liftBaseSelfAlgebra : Algebra (ULift.{uLift} S) S :=
  Algebra.compHom S (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom

/-- The scalar-lift module structure induced by the algebra structure. -/
local instance liftBaseModule : Module (ULift.{uLift} S) M := Algebra.toModule

/-- The scalar-lift module structure on the original base ring. -/
local instance liftBaseSelfModule : Module (ULift.{uLift} S) S := Algebra.toModule

/-- Restriction of a grading along the scalar lift equivalence. -/
@[expose] def scalarGrading (𝓜 : ℤ → Submodule S M) : ℤ → Submodule (ULift.{uLift} S) M :=
  fun n ↦ {
    carrier := 𝓜 n
    zero_mem' := (𝓜 n).zero_mem
    add_mem' := (𝓜 n).add_mem
    smul_mem' := fun r _x hx ↦ (𝓜 n).smul_mem r.down hx }

/-- Restriction of scalars preserves the graded algebra decomposition. -/
noncomputable instance scalarGradedAlgebra (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜] :
    GradedAlgebra (scalarGrading.{uR, uA, uLift} 𝓜) := by
  let g : GradedAlgebra 𝓜 := inferInstance
  exact {
    one_mem := g.one_mem
    mul_mem := g.mul_mem
    decompose' := g.decompose'
    left_inv := g.left_inv
    right_inv := g.right_inv }

/-- The original differential viewed over the lifted scalar ring. -/
noncomputable def scalarDifferential (dM : M →ₗ[S] M) : M →ₗ[ULift.{uLift} S] M where
  toFun := dM
  map_add' := dM.map_add
  map_smul' := fun r x ↦ by
    change dM (r.down • x) = r.down • dM x
    exact dM.map_smul r.down x

/-- Restriction of scalars preserves the DG algebra laws. -/
theorem scalarDG (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) :
    IsDGAlgebra (scalarGrading.{uR, uA, uLift} 𝓜) (scalarDifferential.{uR, uA, uLift} dM) := by
  dsimp only [scalarGrading, scalarDifferential]
  exact {
    map_mem := h.map_mem
    sq_zero := h.sq_zero
    leibniz := fun ha b ↦ h.leibniz ha b }

/-- The algebra structure after lifting both the scalar ring and the carrier. -/
local instance liftCarrierAlgebra : Algebra (ULift.{uLift} S) (ULift.{uLift} M) :=
  inferInstance

/-- The module structure induced by the lifted algebra structure. -/
local instance liftCarrierModule : Module (ULift.{uLift} S) (ULift.{uLift} M) :=
  Algebra.toModule

/-- Transport the grading to a lifted carrier using the native internal grading map. -/
@[expose] noncomputable def liftGrading (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜] :
    ℤ → Submodule (ULift.{uLift} S) (ULift.{uLift} M) :=
  ((InternalGrading.ofDecomposition (scalarGrading.{uR, uA, uLift} 𝓜)).map
    (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm).piece

/-- Membership in the lifted grading is membership of the underlying element. -/
theorem mem_liftGrading_iff (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜]
    (p : ℤ) (x : ULift.{uLift} M) :
    x ∈ liftGrading.{uR, uA, uLift} 𝓜 p ↔ x.down ∈ 𝓜 p := by
  rw [liftGrading, InternalGrading.mem_map_ulift_piece_iff,
    InternalGrading.ofDecomposition_piece]
  rfl

/-- The lifted grading carries the transported graded algebra structure. -/
noncomputable instance liftGradedAlgebra (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜] :
    GradedAlgebra (liftGrading.{uR, uA, uLift} 𝓜) where
  toDecomposition := by
    change DirectSum.Decomposition
      ((InternalGrading.ofDecomposition (scalarGrading.{uR, uA, uLift} 𝓜)).map
        (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm).piece
    infer_instance
  one_mem := by
    rw [mem_liftGrading_iff]
    exact SetLike.GradedOne.one_mem (A := 𝓜)
  mul_mem := by
    intro i j a b ha hb
    rw [mem_liftGrading_iff] at ha hb ⊢
    exact SetLike.GradedMul.mul_mem ha hb

/-- Transport the differential along the native carrier lift equivalence. -/
@[expose] noncomputable def liftDifferential (dM : M →ₗ[S] M) :
    ULift.{uLift} M →ₗ[ULift.{uLift} S] ULift.{uLift} M :=
  (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm.toLinearMap ∘ₗ
    scalarDifferential.{uR, uA, uLift} dM ∘ₗ
    (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).toLinearMap

/-- The transported differential evaluates to the original differential after lowering. -/
theorem liftDifferential_down (dM : M →ₗ[S] M) (x : ULift.{uLift} M) :
    (liftDifferential.{uR, uA, uLift} dM x).down = dM x.down := by
  rfl

/-- The transported grading and differential form a DG algebra. -/
theorem liftDG (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) :
    IsDGAlgebra (liftGrading.{uR, uA, uLift} 𝓜) (liftDifferential.{uR, uA, uLift} dM) where
  map_mem := by
    intro p x hx
    rw [mem_liftGrading_iff] at hx ⊢
    rw [liftDifferential_down]
    exact h.map_mem hx
  sq_zero := by
    intro x
    apply ULift.ext
    rw [liftDifferential_down, liftDifferential_down]
    exact h.sq_zero x.down
  leibniz := by
    intro p a ha b
    rw [mem_liftGrading_iff] at ha
    apply ULift.ext
    change dM (a.down * b.down) = dM a.down * b.down +
      p.negOnePow • (a.down * dM b.down)
    exact h.leibniz ha b.down

variable [Ring N] [Algebra S N]
  {𝓜 : ℤ → Submodule S M} {𝓝 : ℤ → Submodule S N}
  [GradedAlgebra 𝓜] [GradedAlgebra 𝓝]
  {dM : M →ₗ[S] M} {dN : N →ₗ[S] N}
  {hM : IsDGAlgebra 𝓜 dM} {hN : IsDGAlgebra 𝓝 dN}

/-- Restrict the scalars of a DG algebra map along the scalar lift equivalence. -/
noncomputable def scalarMap (f : DGAlgHom hM hN) :
    DGAlgHom (scalarDG.{uR, uA, uLift} 𝓜 hM) (scalarDG.{uR, uB, uLift} 𝓝 hN) where
  toAlgHom := {
    toFun := f
    map_add' := map_add f
    map_zero' := map_zero f
    map_mul' := map_mul f
    map_one' := map_one f
    commutes' := fun r ↦ by
      change f (algebraMap S M r.down) = algebraMap S N r.down
      exact f.toGradedAlgHom.toAlgHom.commutes r.down }
  map_mem := f.toGradedAlgHom.map_mem
  map_d' := f.map_d

/-- Restriction of scalars leaves the underlying DG map unchanged. -/
theorem scalarMap_apply (f : DGAlgHom hM hN) (x : M) :
    scalarMap.{uR, uA, uB, uLift} f x = f x := by
  rfl

/-- Transport a DG algebra map to lifted scalar and carrier universes. -/
noncomputable def liftMap (f : DGAlgHom hM hN) :
    DGAlgHom (liftDG.{uR, uA, uLift} 𝓜 hM) (liftDG.{uR, uB, uLift} 𝓝 hN) where
  toAlgHom := (ULift.algEquiv : ULift.{uLift} N ≃ₐ[ULift.{uLift} S] N).symm.toAlgHom.comp
    ((scalarMap.{uR, uA, uB, uLift} f).toGradedAlgHom.toAlgHom.comp
      (ULift.algEquiv : ULift.{uLift} M ≃ₐ[ULift.{uLift} S] M).toAlgHom)
  map_mem := by
    intro p x hx
    rw [mem_liftGrading_iff] at hx ⊢
    exact f.toGradedAlgHom.map_mem hx
  map_d' := by
    intro x
    apply ULift.ext
    change dN (f x.down) = f (dM x.down)
    exact f.map_d x.down

/-- The transported DG map evaluates to the original map after lowering. -/
theorem liftMap_down (f : DGAlgHom hM hN) (x : ULift.{uLift} M) :
    (liftMap.{uR, uA, uB, uLift} f x).down = f x.down := by
  rfl

/-- Compare one homogeneous component before and after the carrier lift. -/
noncomputable def liftPieceEquiv (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (ModuleCat.of S (ULift.{max uR uLift} (𝓜 p))) ≃ₗ[ULift.{max uR uA uLift} S]
      liftGrading.{uR, uA, max uR uA uLift} 𝓜 p where
  toFun x := ⟨ULift.up x.down.val, (mem_liftGrading_iff 𝓜 p _).2 x.down.property⟩
  invFun x := ULift.up ⟨x.val.down, (mem_liftGrading_iff 𝓜 p _).1 x.property⟩
  left_inv x := by
    apply ULift.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    apply ULift.ext
    rfl
  map_add' x y := by
    apply Subtype.ext
    apply ULift.ext
    rfl
  map_smul' r x := by
    apply Subtype.ext
    apply ULift.ext
    rfl

/-- Identify a term of the scalar-restricted underlying complex with its lifted native term. -/
noncomputable def liftDegreeIso (h : IsDGAlgebra 𝓜 dM) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (h.toCochainComplex.{uR, uA, max uR uLift}.X p) ≅
      (rawComplex (liftDG.{uR, uA, max uR uA uLift} 𝓜 h)).X p :=
  (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).mapIso
    (eqToIso (h.toCochainComplex_X.{uR, uA, max uR uLift} p)) ≪≫
    (liftPieceEquiv.{uR, uA, uLift} (𝓜 := 𝓜) p).toModuleIso ≪≫
    (eqToIso (gradedCochainComplex_X p)).symm

/-- The degreewise lift comparison lowers to the original homogeneous component. -/
theorem liftDegreeIso_down (h : IsDGAlgebra 𝓜 dM) (p : ℤ)
    (x : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (h.toCochainComplex.{uR, uA, max uR uLift}.X p)) :
    ((gradedCochainComplexXEquiv p
      ((liftDegreeIso.{uR, uA, uLift} h p).hom x)).val).down =
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
          (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} p)) x).down.val := by
  dsimp only [gradedCochainComplexXEquiv, liftDegreeIso]
  rw [Iso.toLinearEquiv_apply]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  repeat rw [ModuleCat.comp_apply]
  rw [ModuleCat.hom_inv_apply]
  rfl

/-- The original differential formula remains valid after restricting scalars. -/
theorem scalarLift_X_d (h : IsDGAlgebra 𝓜 dM) (p : ℤ)
    (x : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (h.toCochainComplex.{uR, uA, max uR uLift}.X p)) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
        (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)))
          ((ModuleCat.restrictScalars
            (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
              (h.toCochainComplex.{uR, uA, max uR uLift}.d p (p + 1)) x)).down.val =
      dM ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
          (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} p)) x).down.val := by
  rw [h.toCochainComplex_d, Functor.map_comp, Functor.map_comp]
  repeat rw [ModuleCat.comp_apply]
  have hc (y : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (ModuleCat.of S (ULift.{max uR uLift} (𝓜 (p + 1))))) :
      (ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
          (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)))
            ((ModuleCat.restrictScalars
              (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
                (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)).symm) y) = y := by
    exact ModuleCat.hom_inv_apply ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).mapIso
        (eqToIso (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)))) y
  rw [hc]
  rfl

/-- The degreewise carrier lift comparison commutes with differentials. -/
theorem liftDegreeIso_comm (h : IsDGAlgebra 𝓜 dM) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
        (h.toCochainComplex.{uR, uA, max uR uLift}.d p (p + 1)) ≫
      (liftDegreeIso.{uR, uA, uLift} h (p + 1)).hom =
    (liftDegreeIso.{uR, uA, uLift} h p).hom ≫
      (rawComplex (liftDG.{uR, uA, max uR uA uLift} 𝓜 h)).d p (p + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (gradedCochainComplexXEquiv (p + 1)).injective
  apply Subtype.ext
  apply ULift.ext
  repeat rw [ModuleCat.comp_apply]
  rw [liftDegreeIso_down, gradedCochainComplexXEquiv_d, liftDifferential_down, liftDegreeIso_down]
  exact scalarLift_X_d h p x

/-- Compare the scalar-restricted underlying complex with the lifted native complex. -/
noncomputable def liftCochainIso (h : IsDGAlgebra 𝓜 dM) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj h.toCochainComplex.{uR, uA, max uR uLift} ≅
      rawComplex (liftDG.{uR, uA, max uR uA uLift} 𝓜 h) :=
  HomologicalComplex.Hom.isoOfComponents (liftDegreeIso.{uR, uA, uLift} h) fun i j hij ↦ by
    have heq : i + 1 = j := hij
    subst j
    exact (liftDegreeIso_comm.{uR, uA, uLift} h i).symm

/-- The original DG map formula remains valid after restricting scalars. -/
theorem scalarLift_X_map (f : DGAlgHom hM hN) (p : ℤ)
    (x : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).obj
        (hM.toCochainComplex.{uR, uA, max uB uR uLift}.X p)) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
        (eqToHom (hN.toCochainComplex_X.{uR, uB, max uA uR uLift} p))
          ((ModuleCat.restrictScalars
            (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
              (f.toCochainMap.{uR, uA, uB, max uR uLift}.f p) x)).down.val =
      f ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
          (eqToHom (hM.toCochainComplex_X.{uR, uA, max uB uR uLift} p)) x).down.val := by
  let F := ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom
  let E := F.mapIso (eqToIso (hM.toCochainComplex_X.{uR, uA, max uB uR uLift} p))
  let y := E.hom x
  have hx : E.inv y = x := ModuleCat.inv_hom_apply E x
  have key := f.toCochainMap_f_apply.{uR, uA, uB, max uR uLift} p y.down
  rw [← hx]
  change (F.map (eqToHom (hN.toCochainComplex_X.{uR, uB, max uA uR uLift} p))
    (F.map (f.toCochainMap.{uR, uA, uB, max uR uLift}.f p) (E.inv y))).down.val =
      f (E.hom (E.inv y)).down.val
  rw [ModuleCat.hom_inv_apply]
  exact key

/-- The degreewise carrier lift comparison is natural for DG maps. -/
theorem liftDegreeIso_natural (f : DGAlgHom hM hN) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
        (f.toCochainMap.{uR, uA, uB, max uR uLift}.f p) ≫
      (liftDegreeIso.{uR, uB, max uA uLift} hN p).hom =
    (liftDegreeIso.{uR, uA, max uB uLift} hM p).hom ≫
      (rawMap (liftMap.{uR, uA, uB, max uR uA uB uLift} f)).f p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (gradedCochainComplexXEquiv p).injective
  apply Subtype.ext
  apply ULift.ext
  repeat rw [ModuleCat.comp_apply]
  dsimp only [rawMap]
  erw [liftDegreeIso_down, gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
    liftMap_down, liftDegreeIso_down]
  exact scalarLift_X_map f p x

/-- The carrier lift comparison of complexes is natural for DG maps. -/
theorem liftCochainIso_natural (f : DGAlgHom hM hN) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.toCochainMap.{uR, uA, uB, max uR uLift} ≫
      (liftCochainIso.{uR, uB, max uA uLift} hN).hom =
    (liftCochainIso.{uR, uA, max uB uLift} hM).hom ≫
      rawMap (liftMap.{uR, uA, uB, max uR uA uB uLift} f) := by
  apply HomologicalComplex.Hom.ext
  funext p
  exact liftDegreeIso_natural f p

/-- The scalar and carrier lifts preserve and reflect quasi-isomorphisms. -/
theorem liftMap_quasiIso_iff (f : DGAlgHom hM hN) :
    QuasiIso (rawMap (liftMap.{uR, uA, uB, max uR uA uB uLift} f)) ↔
      QuasiIso f.toCochainMap.{uR, uA, uB, max uR uLift} := by
  let F := ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom
  have hm : rawMap (liftMap.{uR, uA, uB, max uR uA uB uLift} f) =
      (liftCochainIso.{uR, uA, max uB uLift} hM).inv ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          f.toCochainMap.{uR, uA, uB, max uR uLift} ≫
        (liftCochainIso.{uR, uB, max uA uLift} hN).hom := by
    symm
    rw [liftCochainIso_natural, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hm, quasiIso_iff_comp_left,
    quasiIso_iff_comp_right]
  exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F

local instance liftDownUpPair : RingHomInvPair
    (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom
    (ULift.ringEquiv : ULift.{uLift} S ≃+* S).symm.toRingHom := by
  constructor <;> rfl

local instance liftUpDownPair : RingHomInvPair
    (ULift.ringEquiv : ULift.{uLift} S ≃+* S).symm.toRingHom
    (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom := by
  constructor <;> rfl

/-- The native lowering equivalence viewed as a semilinear equivalence. -/
noncomputable def liftSemilinearEquiv :
    ULift.{uLift} M ≃ₛₗ[(ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom] M where
  toFun := ULift.down
  invFun := ULift.up
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

/-- Lower both lifted tensor factors through the native semilinear tensor congruence. -/
@[expose] noncomputable def tensorLiftEquiv :
    ULift.{uLift} M ⊗[ULift.{uLift} S] ULift.{uLift} N ≃ₗ[ULift.{uLift} S] M ⊗[S] N := by
  let e := TensorProduct.congr (liftSemilinearEquiv.{uR, uA, uLift} (S := S) (M := M))
    (liftSemilinearEquiv.{uR, uB, uLift} (S := S) (M := N))
  exact { e.toAddEquiv with map_smul' := fun r x ↦ e.map_smul' r x }

/-- Lowering the tensor lift sends a pure tensor to the tensor of the lowered factors. -/
theorem tensorLiftEquiv_tmul (a : ULift.{uLift} M) (b : ULift.{uLift} N) :
    tensorLiftEquiv.{uR, uA, uB, uLift} (S := S) (a ⊗ₜ[ULift.{uLift} S] b) =
      a.down ⊗ₜ[S] b.down := by
  change TensorProduct.congr
    (liftSemilinearEquiv.{uR, uA, uLift} (S := S) (M := M))
    (liftSemilinearEquiv.{uR, uB, uLift} (S := S) (M := N))
    (a ⊗ₜ[ULift.{uLift} S] b) = a.down ⊗ₜ[S] b.down
  rw [TensorProduct.congr_tmul]
  rfl

/-- The native graded tensor equivalence viewed over the lifted scalar ring. -/
noncomputable def scalarGradedTensorOf : M ⊗[S] N ≃ₗ[ULift.{uLift} S] 𝓜 ᵍ⊗[S] 𝓝 := by
  let e := GradedTensorProduct.of S 𝓜 𝓝
  exact { e.toAddEquiv with
    map_smul' := by
      intro r x
      change e (r.down • x) = r.down • e x
      exact e.map_smul r.down x }

/-- Compare the graded tensor of lifted carriers with the lift of the original graded tensor. -/
@[expose] noncomputable def gradedTensorLiftEquiv :
    liftGrading.{uR, uA, uLift} 𝓜 ᵍ⊗[ULift.{uLift} S]
      liftGrading.{uR, uB, uLift} 𝓝 ≃ₗ[ULift.{uLift} S]
      ULift.{uLift} (𝓜 ᵍ⊗[S] 𝓝) :=
  (GradedTensorProduct.of (ULift.{uLift} S) (liftGrading.{uR, uA, uLift} 𝓜)
    (liftGrading.{uR, uB, uLift} 𝓝)).symm |>.trans
    (tensorLiftEquiv.{uR, uA, uB, uLift} (S := S)) |>.trans
    (scalarGradedTensorOf.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)) |>.trans
    (ULift.moduleEquiv : ULift.{uLift} (𝓜 ᵍ⊗[S] 𝓝) ≃ₗ[ULift.{uLift} S] 𝓜 ᵍ⊗[S] 𝓝).symm

/-- The graded tensor lift comparison evaluates on pure tensors by lowering both factors. -/
theorem gradedTensorLiftEquiv_tmul (a : ULift.{uLift} M) (b : ULift.{uLift} N) :
    (gradedTensorLiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)
      (a ᵍ⊗ₜ[ULift.{uLift} S] b)).down = a.down ᵍ⊗ₜ[S] b.down := by
  rfl

/-- The graded tensor lift comparison preserves total degree. -/
theorem gradedTensorLiftEquiv_homogeneous :
    LinearMap.IsHomogeneous
      (gradedTensorLiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap
      (gradedTensorGrading (liftGrading.{uR, uA, uLift} 𝓜) (liftGrading.{uR, uB, uLift} 𝓝))
      (liftGrading.{uR, max uA uB, uLift} (gradedTensorGrading 𝓜 𝓝)) 0 := by
  apply LinearMap.isHomogeneous_def.mpr
  intro n x hx
  rw [add_zero]
  refine (gradedTensorGrading_le_of_add_eq (liftGrading.{uR, uA, uLift} 𝓜)
    (liftGrading.{uR, uB, uLift} 𝓝) (C := Submodule.comap
      (gradedTensorLiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap
      (liftGrading.{uR, max uA uB, uLift} (gradedTensorGrading 𝓜 𝓝) n)) ?_) hx
  intro p q hpq a ha b hb
  rw [Submodule.mem_comap, mem_liftGrading_iff, LinearEquiv.coe_toLinearMap,
    gradedTensorLiftEquiv_tmul]
  rw [mem_liftGrading_iff] at ha hb
  rw [← hpq]
  exact tmul_mem_gradedTensorGrading 𝓜 𝓝 ha hb

/-- The graded tensor lift comparison commutes with the signed tensor differential. -/
theorem gradedTensorLiftEquiv_d :
    (gradedTensorLiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap ∘ₗ
      dgTensorDifferential (liftGrading.{uR, uA, uLift} 𝓜) (liftGrading.{uR, uB, uLift} 𝓝)
        (liftDifferential.{uR, uA, uLift} dM) (liftDifferential.{uR, uB, uLift} dN) =
    liftDifferential.{uR, max uA uB, uLift} (dgTensorDifferential 𝓜 𝓝 dM dN) ∘ₗ
      (gradedTensorLiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap := by
  apply gradedTensor_linearMap_ext (liftGrading.{uR, uA, uLift} 𝓜)
    (liftGrading.{uR, uB, uLift} 𝓝)
  intro p q a ha b _hb
  repeat rw [LinearMap.comp_apply]
  rw [dgTensorDifferential_tmul_of_mem ha b, Units.smul_def, map_add, map_zsmul]
  apply ULift.ext
  change
    (gradedTensorLiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)
      (liftDifferential.{uR, uA, uLift} dM a ᵍ⊗ₜ[ULift.{uLift} S] b)).down +
      (p.negOnePow : ℤ) •
        (gradedTensorLiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)
          (a ᵍ⊗ₜ[ULift.{uLift} S] liftDifferential.{uR, uB, uLift} dN b)).down =
    (liftDifferential.{uR, max uA uB, uLift} (dgTensorDifferential 𝓜 𝓝 dM dN)
      (gradedTensorLiftEquiv.{uR, uA, uB, uLift} (𝓜 := 𝓜) (𝓝 := 𝓝)
        (a ᵍ⊗ₜ[ULift.{uLift} S] b))).down
  rw [liftDifferential_down, gradedTensorLiftEquiv_tmul, gradedTensorLiftEquiv_tmul,
    gradedTensorLiftEquiv_tmul, liftDifferential_down, liftDifferential_down]
  rw [dgTensorDifferential_tmul_of_mem ((mem_liftGrading_iff 𝓜 p a).1 ha) b.down,
    Units.smul_def]

/-- The graded tensor lift comparison induces an isomorphism of native complexes. -/
noncomputable def gradedTensorLiftCochainIso (hM : IsDGAlgebra 𝓜 dM)
    (hN : IsDGAlgebra 𝓝 dN) :
    rawComplex (isDGAlgebra_gradedTensorGrading
      (liftDG.{uR, uA, max uR uA uB uLift} 𝓜 hM)
      (liftDG.{uR, uB, max uR uA uB uLift} 𝓝 hN)) ≅
    rawComplex (liftDG.{uR, max uA uB, max uR uA uB uLift}
      (gradedTensorGrading 𝓜 𝓝) (isDGAlgebra_gradedTensorGrading hM hN)) := by
  refine rawIsoOfEquiv
    (gradedTensorLiftEquiv.{uR, uA, uB, max uR uA uB uLift} (𝓜 := 𝓜) (𝓝 := 𝓝))
    (gradedTensorLiftEquiv_homogeneous.{uR, uA, uB, max uR uA uB uLift}) ?_
  intro x
  exact (LinearMap.congr_fun
    (gradedTensorLiftEquiv_d.{uR, uA, uB, max uR uA uB uLift}) x).symm

universe uC uD
variable {P : Type uC} {Q : Type uD} [Ring P] [Ring Q] [Algebra S P] [Algebra S Q]
  {𝓟 : ℤ → Submodule S P} {𝓠 : ℤ → Submodule S Q}
  [GradedAlgebra 𝓟] [GradedAlgebra 𝓠] {dP : P →ₗ[S] P} {dQ : Q →ₗ[S] Q}
  {hP : IsDGAlgebra 𝓟 dP} {hQ : IsDGAlgebra 𝓠 dQ}

/-- The graded tensor lift equivalence is natural for maps between four independent carriers. -/
theorem gradedTensorLiftEquiv_natural (f : DGAlgHom hM hP) (g : DGAlgHom hN hQ) :
    (gradedTensorLiftEquiv.{uR, uC, uD, max uR uA uB uC uD uLift}
      (𝓜 := 𝓟) (𝓝 := 𝓠)).toLinearMap ∘ₗ
      (dgTensorMap (liftMap.{uR, uA, uC, max uR uA uB uC uD uLift} f)
        (liftMap.{uR, uB, uD, max uR uA uB uC uD uLift} g)).toGradedAlgHom.toAlgHom.toLinearMap =
    (liftMap.{uR, max uA uB, max uC uD, max uR uA uB uC uD uLift}
      (dgTensorMap f g)).toGradedAlgHom.toAlgHom.toLinearMap ∘ₗ
      (gradedTensorLiftEquiv.{uR, uA, uB, max uR uA uB uC uD uLift}
        (𝓜 := 𝓜) (𝓝 := 𝓝)).toLinearMap := by
  apply gradedTensor_linearMap_ext
    (liftGrading.{uR, uA, max uR uA uB uC uD uLift} 𝓜)
    (liftGrading.{uR, uB, max uR uA uB uC uD uLift} 𝓝)
  intro _p _q a _ha b _hb
  repeat rw [LinearMap.comp_apply]
  apply ULift.ext
  change
    (gradedTensorLiftEquiv.{uR, uC, uD, max uR uA uB uC uD uLift}
      (𝓜 := 𝓟) (𝓝 := 𝓠)
      (dgTensorMap (liftMap.{uR, uA, uC, max uR uA uB uC uD uLift} f)
        (liftMap.{uR, uB, uD, max uR uA uB uC uD uLift} g)
          (a ᵍ⊗ₜ[ULift.{max uR uA uB uC uD uLift} S] b))).down =
    (liftMap.{uR, max uA uB, max uC uD, max uR uA uB uC uD uLift} (dgTensorMap f g)
      (gradedTensorLiftEquiv.{uR, uA, uB, max uR uA uB uC uD uLift}
        (𝓜 := 𝓜) (𝓝 := 𝓝) (a ᵍ⊗ₜ[ULift.{max uR uA uB uC uD uLift} S] b))).down
  rw [dgTensorMap_tmul, gradedTensorLiftEquiv_tmul, liftMap_down, liftMap_down,
    liftMap_down, gradedTensorLiftEquiv_tmul, dgTensorMap_tmul]

/-- The graded tensor lift cochain comparison is natural for DG maps. -/
theorem gradedTensorLiftCochainIso_natural (f : DGAlgHom hM hP) (g : DGAlgHom hN hQ) :
    rawMap (dgTensorMap (liftMap.{uR, uA, uC, max uR uA uB uC uD uLift} f)
      (liftMap.{uR, uB, uD, max uR uA uB uC uD uLift} g)) ≫
        (gradedTensorLiftCochainIso.{uR, uC, uD, max uA uB uLift} hP hQ).hom =
    (gradedTensorLiftCochainIso.{uR, uA, uB, max uC uD uLift} hM hN).hom ≫
      rawMap (liftMap.{uR, max uA uB, max uC uD, max uR uA uB uC uD uLift}
        (dgTensorMap f g)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (gradedCochainComplexXEquiv n).injective
  apply Subtype.ext
  change
    (gradedCochainComplexXEquiv n
      ((gradedTensorLiftCochainIso.{uR, uC, uD, max uA uB uLift} hP hQ).hom.f n
        ((rawMap (dgTensorMap (liftMap.{uR, uA, uC, max uR uA uB uC uD uLift} f)
          (liftMap.{uR, uB, uD, max uR uA uB uC uD uLift} g))).f n x)) :
        ULift.{max uR uA uB uC uD uLift} (𝓟 ᵍ⊗[S] 𝓠)) =
    (gradedCochainComplexXEquiv n
      ((rawMap (liftMap.{uR, max uA uB, max uC uD, max uR uA uB uC uD uLift}
        (dgTensorMap f g))).f n
          ((gradedTensorLiftCochainIso.{uR, uA, uB, max uC uD uLift} hM hN).hom.f n x)) :
        ULift.{max uR uA uB uC uD uLift} (𝓟 ᵍ⊗[S] 𝓠))
  dsimp only [gradedTensorLiftCochainIso, rawIsoOfEquiv, rawMap]
  erw [gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
    gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
    gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply,
    gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply]
  exact LinearMap.congr_fun (gradedTensorLiftEquiv_natural.{uR, uA, uB, uLift, uC, uD} f g)
    (gradedCochainComplexXEquiv n x)

/-- Comparison between the tensor of the cochain complexes and the graded DG tensor,
viewed over a common lifted scalar ring. The factors may live in different universes. -/
noncomputable def _root_.TauCeti.tensorCochainIso (hM : IsDGAlgebra 𝓜 dM)
    (hN : IsDGAlgebra 𝓝 dN) :=
  let T := (MonoidalCategory.curriedTensor
    (ModuleCat (ULift.{max uR uA uB uLift} S))).map₂CochainComplex
  let eA := liftCochainIso.{uR, uA, max uB uLift} hM
  let eB := liftCochainIso.{uR, uB, max uA uLift} hN
  (T.mapIso eA).app _ ≪≫ (T.obj _).mapIso eB ≪≫
  rawTensorIso
    (liftDG.{uR, uA, max uR uA uB uLift} 𝓜 hM)
    (liftDG.{uR, uB, max uR uA uB uLift} 𝓝 hN) ≪≫
  gradedTensorLiftCochainIso.{uR, uA, uB, uLift} hM hN ≪≫
  (liftCochainIso.{uR, max uA uB, uLift}
    (isDGAlgebra_gradedTensorGrading hM hN)).symm

universe vR vE vF vG vH vExtra

/-- The signed tensor product preserves quasi-isomorphisms over a field, with independent
carrier universes and no boundedness or finite-dimensionality assumption. -/
theorem _root_.TauCeti.dgTensorMap_quasiIso {k : Type vR} {E : Type vE} {F : Type vF}
    {G : Type vG} {H : Type vH} [Field k] [Ring E] [Ring F] [Ring G] [Ring H]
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
  let fL := liftMap.{vR, vE, vG, max vR vE vF vG vH vExtra} f
  let gL := liftMap.{vR, vF, vH, max vR vE vF vG vH vExtra} g
  have hf : QuasiIso (rawMap fL) :=
    (liftMap_quasiIso_iff.{vR, vE, vG, max vF vH vExtra} f).2 inferInstance
  have hg : QuasiIso (rawMap gL) :=
    (liftMap_quasiIso_iff.{vR, vF, vH, max vE vG vExtra} g).2 inferInstance
  have hT : QuasiIso (rawMap (dgTensorMap fL gL)) :=
    raw_dgTensorMap_quasiIso.{max vR vE vF vG vH vExtra}
      (k := ULift.{max vR vE vF vG vH vExtra} k) fL gL
  have hm : rawMap
      (liftMap.{vR, max vE vF, max vG vH, max vR vE vF vG vH vExtra} (dgTensorMap f g)) =
      (gradedTensorLiftCochainIso.{vR, vE, vF, max vG vH vExtra} hE hF).inv ≫
        rawMap (dgTensorMap fL gL) ≫
        (gradedTensorLiftCochainIso.{vR, vG, vH, max vE vF vExtra} hG hH).hom := by
    symm
    dsimp only [fL, gL]
    rw [gradedTensorLiftCochainIso_natural.{vR, vE, vF, vExtra, vG, vH},
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hfinal : QuasiIso (rawMap
      (liftMap.{vR, max vE vF, max vG vH, max vR vE vF vG vH vExtra} (dgTensorMap f g))) := by
    rw [hm]
    infer_instance
  exact (liftMap_quasiIso_iff.{vR, max vE vF, max vG vH, vExtra} (dgTensorMap f g)).1 hfinal

end UniverseBridge

end DGTensorCochain
end TauCeti
