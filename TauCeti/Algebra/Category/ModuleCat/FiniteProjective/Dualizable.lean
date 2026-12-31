/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DualTensorIhom
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.Coevaluation

/-!
# Dualizable modules and finite projectivity

An `R`-module is dualizable in the symmetric monoidal category `ModuleCat R` exactly when it
is finite projective. Under the internal-Hom identification, the categorical dual-tensor map
is Mathlib's `dualTensorHom`; invertibility at the module itself supplies a finite dual basis,
and Mathlib's dual-basis criterion yields finite projectivity. Conversely, a finite projective
module has an invertible contraction, so the categorical dual-basis criterion constructs its
dual.

This is the affine algebraic criterion used in comparing finite locally free sheaves with
dualizable quasicoherent sheaves.

A finite projective module also forms an exact pairing with its algebraic dual `Module.Dual R M`
(`ModuleCat.exactPairingDual`), transported from the internal-Hom dual. Its evaluation is
`f ⊗ m ↦ f m`, and its coevaluation is a finite dual basis: under `M ⊗ M^∨ ≅ End M` it is the
identity. More generally, the coevaluation of every exact pairing `(M, Y)` is a finite dual basis
of `M` for the functionals `m ↦ ε(y ⊗ m)` (`ModuleCat.dualTensorHom_comm_lTensor_coevaluation`).

A tensor `θ : M ⊗ N` is the coevaluation of an exact pairing exactly when some bilinear evaluation
satisfies the two triangle identities with it (`ModuleCat.exists_exactPairing_coevaluation_eq_iff`).
When the evaluation of `N` into its double dual is injective, this holds exactly when contraction
with `θ` identifies the dual of `N` with `M`
(`ModuleCat.exists_exactPairing_coevaluation_eq_iff_bijective`).

A module identified with the ring has its internal Hom into the unit, which is its dual when it
is finite projective, identified with the ring by evaluation at the element corresponding to `1`
(`ModuleCat.ihomObjUnitIsoOfIsoSelf`).

The dual-basis criterion used here is from Mathlib's `LinearAlgebra.Contraction`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, for dual objects and the triangle identities.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti
open scoped TensorProduct

namespace ModuleCat

universe u

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- A finite projective module is dualizable, with internal Hom into the tensor unit as a
canonical left dual. -/
noncomputable instance hasLeftDualOfFiniteProjective
    [Module.Finite R M] [Module.Projective R M] : HasLeftDual M := by
  have h : IsIso ((dualTensorIhom M).app M) :=
    (ModuleCat.isIso_dualTensorIhom_app_iff M M).2 dualTensorHom_bijective
  let hI : IsIso ((dualTensorIhom M).app M) := h
  refine { leftDual := (ihom M).obj (𝟙_ (ModuleCat.{u} R)), exact := ?_ }
  exact exactPairingOfIsIsoDualTensorIhom (Y := M)

/-- A finite projective module also has a right dual in the symmetric monoidal category
`ModuleCat R`. -/
noncomputable instance hasRightDualOfFiniteProjective
    [Module.Finite R M] [Module.Projective R M] : HasRightDual M :=
  BraidedCategory.hasRightDualOfHasLeftDual

/-- The chosen left dual of a finite projective module is its internal Hom into the unit. -/
@[simp]
theorem leftDual_of_finite_projective
    [Module.Finite R M] [Module.Projective R M] :
    HasLeftDual.leftDual (Y := M) = (ihom M).obj (𝟙_ (ModuleCat.{u} R)) :=
  rfl

/-- The chosen right dual of a finite projective module is its internal Hom into the unit. -/
@[simp]
theorem rightDual_of_finite_projective
    [Module.Finite R M] [Module.Projective R M] :
    HasRightDual.rightDual (X := M) = (ihom M).obj (𝟙_ (ModuleCat.{u} R)) :=
  rfl

/-- A finite projective module and its algebraic dual `Module.Dual R M` form an exact pairing,
transported from the internal-Hom right dual along `ModuleCat.homLinearEquiv`. Its evaluation is
`f ⊗ m ↦ f m` (`ModuleCat.evaluation_dual_tmul`). -/
noncomputable instance exactPairingDual [Module.Finite R M] [Module.Projective R M] :
    ExactPairing M (ModuleCat.of R (Module.Dual R M)) :=
  exactPairingCongrRight (X := M) (Y' := Mᘁ)
    (ModuleCat.homLinearEquiv.toModuleIso :
      (M ⟶[ModuleCat.{u} R] (𝟙_ (ModuleCat.{u} R))) ≅ ModuleCat.of R (Module.Dual R M)).symm

/-- The evaluation of the algebraic dual is `f ⊗ m ↦ f m`. -/
@[simp]
theorem evaluation_dual_tmul [Module.Finite R M] [Module.Projective R M]
    (f : Module.Dual R M) (m : M) :
    (ε_ M (ModuleCat.of R (Module.Dual R M))).hom (f ⊗ₜ m) = f m := by
  have : IsIso ((dualTensorIhom M).app M) :=
    (ModuleCat.isIso_dualTensorIhom_app_iff M M).2 dualTensorHom_bijective
  have he : @ExactPairing.evaluation _ _ _ _ _ (exactPairingOfIsIsoDualTensorIhom (Y := M)) =
      (ihom.ev M).app (𝟙_ _) := exactPairingOfIsIsoDualTensorIhom_evaluation
  -- Unfold the transported pairing: its evaluation identifies the dual with the internal Hom, then
  -- applies the braiding and the evaluation of the internal-Hom left dual. The right dual is built
  -- from that left dual by braiding, and `simp` cannot unfold these instance definitions.
  change ((ModuleCat.homLinearEquiv.toModuleIso :
      (ihom M).obj (𝟙_ (ModuleCat.{u} R)) ≅ ModuleCat.of R (Module.Dual R M)).inv ▷ M ≫
      (β_ ((ihom M).obj (𝟙_ (ModuleCat.{u} R))) M).hom ≫
      @ExactPairing.evaluation _ _ _ _ _ (exactPairingOfIsIsoDualTensorIhom (Y := M))).hom
      (f ⊗ₜ m) = f m
  rw [he, ModuleCat.ihom_ev_app]
  -- The remaining steps hold by definition: `homLinearEquiv.toModuleIso.inv` turns `f` into the
  -- morphism `ofHom f`, the braiding sends `ofHom f ⊗ m` to `m ⊗ ofHom f`, and the internal-Hom
  -- evaluation sends that to `(ofHom f).hom m = f m`. `simp` stops at the whiskering, whose apply
  -- lemma does not fire through the `ModuleCat.of` carrier of the dual.
  rfl

/-- The right mate for the algebraic dual pairings of finite projective modules is
the dual linear map, given by precomposition. -/
@[simp] theorem rightMate_exactPairingDual {M N : ModuleCat.{u} R}
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    (f : M ⟶ N) :
    ExactPairing.rightMate (exactPairingDual M) (exactPairingDual N) f =
      ModuleCat.ofHom f.hom.dualMap := by
  apply ExactPairing.rightHom_ext (X := M)
  rw [ExactPairing.rightMate_comp_evaluation]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro φ m
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    MonoidalCategory.whiskerLeft_apply, MonoidalCategory.whiskerRight_apply,
    evaluation_dual_tmul, evaluation_dual_tmul]
  exact (LinearMap.dualMap_apply f.hom φ m).symm

/-- The coevaluation of any exact pairing `(M, Y)` is a finite dual basis of `M`: writing it as
`1 ↦ ∑ mᵢ ⊗ yᵢ`, every `x : M` is `∑ ε(yᵢ ⊗ x) • mᵢ`. Equivalently, after each `yᵢ` is sent to
the functional `m ↦ ε(yᵢ ⊗ m)`, the coevaluation is the identity under the identification of
`M ⊗ M^∨` with `End M`, `m ⊗ f ↦ (x ↦ f x • m)`. -/
theorem dualTensorHom_comm_lTensor_coevaluation {Y : ModuleCat.{u} R} [ExactPairing M Y] :
    dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M)
      (((TensorProduct.mk R Y M).compr₂ (ε_ M Y).hom).lTensor M ((η_ M Y).hom 1))) =
        LinearMap.id := by
  ext x
  have h := congrArg (fun φ ↦ (ρ_ M).hom.hom (φ.hom ((1 : R) ⊗ₜ x)))
    (ExactPairing.evaluation_coevaluation M Y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply,
    MonoidalCategory.leftUnitor_hom_apply, one_smul,
    MonoidalCategory.whiskerRight_apply] at h
  exact (LinearMap.dualTensorHom_comm_lTensor_apply (ε_ M Y).hom ((η_ M Y).hom 1) x).trans h

/-- The coevaluation of the algebraic dual is a finite dual basis: under the identification of
`M ⊗ M^∨` with `End M`, `m ⊗ f ↦ (x ↦ f x • m)`, it is the identity. -/
theorem dualTensorHom_comm_coevaluation_dual [Module.Finite R M] [Module.Projective R M] :
    dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M)
      ((η_ M (ModuleCat.of R (Module.Dual R M))).hom 1)) = LinearMap.id := by
  have h : (TensorProduct.mk R (ModuleCat.of R (Module.Dual R M)) M).compr₂
      (ε_ M (ModuleCat.of R (Module.Dual R M))).hom = LinearMap.id := by
    ext f m
    exact evaluation_dual_tmul M f m
  have := dualTensorHom_comm_lTensor_coevaluation M (Y := ModuleCat.of R (Module.Dual R M))
  rwa [h, LinearMap.lTensor_id, LinearMap.id_apply] at this

section ExactPairing

variable {M} {N : ModuleCat.{u} R}

/-- A tensor `θ : M ⊗ N` is the coevaluation of an exact pairing in `ModuleCat R` if and only if
some linear map `N ⊗ M → R` satisfies the two triangle identities with it. -/
theorem exists_exactPairing_coevaluation_eq_iff (θ : M ⊗[R] N) :
    (∃ _ : ExactPairing M N, (η_ M N).hom (1 : R) = θ) ↔
      ∃ e : N ⊗[R] M →ₗ[R] R,
        (∀ m : M, TensorProduct.rid R M
          (e.lTensor M (TensorProduct.assoc R M N M (θ ⊗ₜ[R] m))) = m) ∧
        ∀ n : N, TensorProduct.lid R N
          (e.rTensor N ((TensorProduct.assoc R N M N).symm (n ⊗ₜ[R] θ))) = n := by
  constructor
  · rintro ⟨_, rfl⟩
    refine ⟨(ε_ M N).hom, fun m ↦ ?_, fun n ↦ ?_⟩
    · exact (LinearMap.dualTensorHom_comm_lTensor_apply (ε_ M N).hom ((η_ M N).hom 1) m).symm.trans
        (LinearMap.congr_fun (dualTensorHom_comm_lTensor_coevaluation M (Y := N)) m)
    · have h := congrArg (fun f ↦ (λ_ N).hom.hom (f.hom (n ⊗ₜ[R] (1 : R))))
        (ExactPairing.coevaluation_evaluation M N)
      simp only [hom_comp, LinearMap.comp_apply, MonoidalCategory.whiskerLeft_apply,
        hom_whiskerRight, hom_inv_associator, hom_hom_leftUnitor, hom_inv_leftUnitor,
        MonoidalCategory.rightUnitor_hom_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, one_smul] at h
      exact h
  · rintro ⟨e, h₁, h₂⟩
    -- The two triangle identities as equations of linear maps.
    have hN : (e.rTensor N ∘ₗ (TensorProduct.assoc R N M N).symm.toLinearMap) ∘ₗ
        (LinearMap.toSpanSingleton R (M ⊗[R] N) θ).lTensor N =
          (TensorProduct.lid R N).symm.toLinearMap ∘ₗ (TensorProduct.rid R N).toLinearMap := by
      refine TensorProduct.ext' fun n r ↦ (TensorProduct.lid R N).injective ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
        LinearMap.toSpanSingleton_apply, TensorProduct.rid_tmul, TensorProduct.tmul_smul, map_smul,
        h₂, LinearEquiv.apply_symm_apply]
    have hM : (e.lTensor M ∘ₗ (TensorProduct.assoc R M N M).toLinearMap) ∘ₗ
        (LinearMap.toSpanSingleton R (M ⊗[R] N) θ).rTensor M =
          (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap := by
      refine TensorProduct.ext' fun r m ↦ (TensorProduct.rid R M).injective ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
        LinearMap.toSpanSingleton_apply, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul',
        map_smul, h₁, LinearEquiv.apply_symm_apply]
    refine ⟨{
      coevaluation' := ofHom (LinearMap.toSpanSingleton R (M ⊗[R] N) θ)
      evaluation' := ofHom e
      coevaluation_evaluation' := hom_ext ?_
      evaluation_coevaluation' := hom_ext ?_ }, LinearMap.toSpanSingleton_apply_one R _ θ⟩
    · simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_inv_associator, hom_ofHom,
        hom_hom_rightUnitor, hom_inv_leftUnitor]
      exact hN
    · simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_hom_associator, hom_ofHom,
        hom_hom_leftUnitor, hom_inv_rightUnitor]
      exact hM

/-- **The unit of a duality of modules is detected by contraction.** For a module `N` whose
evaluation into the double dual is injective (for example a projective module), a tensor `θ : M ⊗ N`
is the coevaluation of an exact pairing in `ModuleCat R` if and only if `φ ↦ (id ⊗ φ) θ` is a
bijection from the dual of `N` to `M`. -/
theorem exists_exactPairing_coevaluation_eq_iff_bijective
    (hN : Function.Injective (Module.Dual.eval R N)) (θ : M ⊗[R] N) :
    (∃ _ : ExactPairing M N, (η_ M N).hom (1 : R) = θ) ↔
      Function.Bijective (fun φ : Module.Dual R N ↦ LinearMap.tensorComponent φ θ) :=
  (exists_exactPairing_coevaluation_eq_iff θ).trans
    (TensorProduct.bijective_tensorComponent_iff_exists_evaluation hN θ).symm

end ExactPairing

/-- A dualizable module is finite projective: its coevaluation gives a finite dual basis. -/
theorem finite_projective_of_hasLeftDual [HasLeftDual M] :
    Module.Finite R M ∧ Module.Projective R M := by
  have h : IsIso ((dualTensorIhom M).app M) := inferInstance
  have hb : Function.Bijective (dualTensorHom R M M) :=
    (ModuleCat.isIso_dualTensorIhom_app_iff M M).1 h
  have hmem : (1 : M →ₗ[R] M) ∈ (dualTensorHom R M M).range := hb.2 1
  exact ⟨Module.Finite.of_one_mem_range_dualTensorHom hmem,
    Module.Projective.of_one_mem_range_dualTensorHom hmem⟩

/-- A module with a right dual is finite projective. -/
theorem finite_projective_of_hasRightDual [HasRightDual M] :
    Module.Finite R M ∧ Module.Projective R M := by
  let _ : HasLeftDual M := BraidedCategory.hasLeftDualOfHasRightDual
  exact ModuleCat.finite_projective_of_hasLeftDual M

/-- An `R`-module is dualizable if and only if it is finite projective. -/
theorem nonempty_hasLeftDual_iff_finite_projective :
    Nonempty (HasLeftDual M) ↔ Module.Finite R M ∧ Module.Projective R M := by
  constructor
  · rintro ⟨h⟩
    let _ : HasLeftDual M := h
    exact ModuleCat.finite_projective_of_hasLeftDual M
  · rintro ⟨hfinite, hproj⟩
    let _ : Module.Finite R M := hfinite
    let _ : Module.Projective R M := hproj
    exact ⟨inferInstance⟩

/-- An `R`-module has a right dual if and only if it is finite projective. -/
theorem nonempty_hasRightDual_iff_finite_projective :
    Nonempty (HasRightDual M) ↔ Module.Finite R M ∧ Module.Projective R M := by
  constructor
  · rintro ⟨h⟩
    let _ : HasRightDual M := h
    exact ModuleCat.finite_projective_of_hasRightDual M
  · rintro ⟨hfinite, hproj⟩
    let _ : Module.Finite R M := hfinite
    let _ : Module.Projective R M := hproj
    exact ⟨inferInstance⟩

/-- A module `A` identified with the ring by `e` has its internal Hom into the unit identified
with the ring: a linear functional `φ` is sent to its value at the element of `A` corresponding to
`1`. When `A` is finite projective, this internal Hom is the right dual `Aᘁ` by definition
(`ModuleCat.rightDual_of_finite_projective`), and also the left dual. -/
noncomputable def ihomObjUnitIsoOfIsoSelf {A : ModuleCat.{u} R} (e : A ≅ ModuleCat.of R R) :
    (ihom A).obj (𝟙_ (ModuleCat.{u} R)) ≅ ModuleCat.of R R :=
  (ModuleCat.homLinearEquiv (S := R) ≪≫ₗ e.symm.toLinearEquiv.dualMap ≪≫ₗ
    LinearMap.ringLmapEquivSelf R R R).toModuleIso

/-- `ModuleCat.ihomObjUnitIsoOfIsoSelf e` evaluates a linear functional at the element
corresponding to `1`. -/
theorem ihomObjUnitIsoOfIsoSelf_hom_apply {A : ModuleCat.{u} R} (e : A ≅ ModuleCat.of R R)
    (φ : A ⟶ ModuleCat.of R R) :
    (ihomObjUnitIsoOfIsoSelf e).hom.hom φ = φ.hom (e.inv.hom 1) :=
  (rfl)

/-- The inverse of `ModuleCat.ihomObjUnitIsoOfIsoSelf e` sends `x` to the linear functional that
multiplies by `x` the scalar corresponding to its argument. -/
theorem ihomObjUnitIsoOfIsoSelf_inv_apply {A : ModuleCat.{u} R} (e : A ≅ ModuleCat.of R R)
    (x : R) (v : A) :
    ((ihomObjUnitIsoOfIsoSelf e).inv.hom x : A ⟶ ModuleCat.of R R).hom v = e.hom.hom v * x :=
  (rfl)

end ModuleCat
