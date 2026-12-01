/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Determinant.SMul

/-!
# The determinant of a commuting scalar action after base change

Let `F` be a commutative ring, `E` and `k` commutative `F`-algebras and `V` an `E`-module with a
commuting action of `k`, both compatible with `F`. For a commutative `F`-algebra `R`, the
`E ⊗_F R`-module `(E ⊗_F R) ⊗_E V` carries a commuting action of `k ⊗_F R`, in which `a ⊗ r` acts
by `(a | V) ⊗ 1` followed by multiplication by `1 ⊗ r`. Its determinant is a monoid homomorphism
`k ⊗_F R → E ⊗_F R` extending `TauCeti.smulDet`, `a ↦ det_E(a | V)`, to `R`-points. For the
reflex norm of a CM type this is Milne's `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`
(Milne, *Complex Multiplication*, p.16).

## Main definitions

* `TauCeti.smulAlgHom F E k V`: the action of `k` on `V` by `E`-linear maps, as an `F`-algebra
  homomorphism `k →ₐ[F] Module.End E V`.
* `TauCeti.baseChangeSMulAlgHom F E k V R`: the action of `k ⊗_F R` on `(E ⊗_F R) ⊗_E V` by
  `E ⊗_F R`-linear maps.
* `TauCeti.smulDetBaseChange F E k V R`: its determinant, `k ⊗_F R →* E ⊗_F R`.

## Main results

* `TauCeti.smulDetBaseChange_congr`: it depends only on the isomorphism class of `V`.
* `TauCeti.smulDetBaseChange_tmul_one`: on `a ⊗ 1` it is `det_E(a | V) ⊗ 1`, for `V` free of
  finite rank over `E`.
* `TauCeti.smulDetBaseChange_map`: it is natural in `R`, for `V` free of finite rank over `E`: an
  `F`-algebra homomorphism `R → S` intertwines the determinants over `R` and over `S`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (F : Type*) [CommRing F] (E : Type*) [CommRing E] [Algebra F E]
  (k : Type*) [CommRing k] [Algebra F k]
  (V : Type*) [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
  [Module F V] [IsScalarTower F E V] [IsScalarTower F k V]
  (R : Type*) [CommRing R] [Algebra F R]

/-- The action of `k` on `V` by `E`-linear maps, as an `F`-algebra homomorphism. -/
noncomputable def smulAlgHom : k →ₐ[F] Module.End E V :=
  haveI : SMulCommClass k E V := .symm E k V
  { DistribMulAction.toModuleEnd E V with
    map_zero' := by ext; simp
    map_add' := fun a b ↦ by ext; simp [add_smul]
    commutes' := fun c ↦ by ext v; simp [algebraMap_smul] }

@[simp]
theorem smulAlgHom_apply (a : k) (v : V) : smulAlgHom F E k V a v = a • v :=
  (rfl)

/-- The action of `k ⊗_F R` on `(E ⊗_F R) ⊗_E V` by `E ⊗_F R`-linear maps: `a ⊗ r` acts by the
base change of `a | V` followed by multiplication by `1 ⊗ r`. -/
noncomputable def baseChangeSMulAlgHom :
    k ⊗[F] R →ₐ[F] Module.End (E ⊗[F] R) ((E ⊗[F] R) ⊗[E] V) :=
  Algebra.TensorProduct.lift
    (((Module.End.baseChangeHom E (E ⊗[F] R) V).restrictScalars F).comp (smulAlgHom F E k V))
    ((Algebra.ofId (E ⊗[F] R) _).restrictScalars F |>.comp
      Algebra.TensorProduct.includeRight)
    fun _ _ ↦ (Algebra.commutes _ _).symm

theorem baseChangeSMulAlgHom_tmul (a : k) (r : R) :
    baseChangeSMulAlgHom F E k V R (a ⊗ₜ r) =
      (smulAlgHom F E k V a).baseChange (E ⊗[F] R) * algebraMap (E ⊗[F] R) _ (1 ⊗ₜ r) :=
  (rfl)

/-- **The determinant of the scalar action after base change.** For a commutative `F`-algebra
`R`, the map `a ↦ det_{E ⊗_F R}(a | (E ⊗_F R) ⊗_E V)` from `k ⊗_F R` to `E ⊗_F R`. -/
noncomputable def smulDetBaseChange : k ⊗[F] R →* E ⊗[F] R :=
  LinearMap.det.comp (baseChangeSMulAlgHom F E k V R).toMonoidHom

theorem smulDetBaseChange_apply (a : k ⊗[F] R) :
    smulDetBaseChange F E k V R a = LinearMap.det (baseChangeSMulAlgHom F E k V R a) :=
  (rfl)

variable {F E k V R}

/-- **Independence of the module.** A `k`-linear isomorphism `V ≃ W` intertwining the actions of
`E` gives the same determinant after base change. -/
theorem smulDetBaseChange_congr {W : Type*} [AddCommGroup W] [Module E W] [Module k W]
    [SMulCommClass E k W] [Module F W] [IsScalarTower F E W] [IsScalarTower F k W]
    (e : V ≃ₗ[k] W) (he : ∀ (c : E) (v : V), e (c • v) = c • e v) :
    smulDetBaseChange F E k V R = smulDetBaseChange F E k W R := by
  -- `e` is `E`-linear; conjugation by its base change intertwines the two actions.
  let eE : V ≃ₗ[E] W := { e.toAddEquiv with map_smul' := he }
  let eR := eE.baseChange E (E ⊗[F] R) V W
  ext a
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, ← LinearMap.det_conj _ eR]
  congr 1
  induction a with
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | tmul x r =>
    ext v
    simp [baseChangeSMulAlgHom_tmul, eR, eE]

/-- **Compatibility with the determinant on `V`.** For `V` free of finite rank over `E`, the
determinant of `a ⊗ 1` after base change is `det_E(a | V) ⊗ 1`. -/
theorem smulDetBaseChange_tmul_one [Module.Free E V] [Module.Finite E V] (a : k) :
    smulDetBaseChange F E k V R (a ⊗ₜ 1) =
      Algebra.TensorProduct.includeLeft (S := F) (smulDet E k V a) := by
  have : SMulCommClass k E V := .symm E k V
  rw [smulDetBaseChange_apply, baseChangeSMulAlgHom_tmul, ← Algebra.TensorProduct.one_def,
    map_one, mul_one, LinearMap.det_baseChange, smulDet_apply]
  rfl

/-- **Naturality in `R`.** For `V` free of finite rank over `E` and an `F`-algebra homomorphism
`φ : R → S`, `(id ⊗ φ)(N_R(a)) = N_S((id ⊗ φ)(a))`, where `N_R` is the determinant of the scalar
action after base change to `R`. -/
theorem smulDetBaseChange_map [Module.Free E V] [Module.Finite E V]
    {S : Type*} [CommRing S] [Algebra F S] (φ : R →ₐ[F] S) (a : k ⊗[F] R) :
    Algebra.TensorProduct.map (AlgHom.id F E) φ (smulDetBaseChange F E k V R a) =
      smulDetBaseChange F E k V S (Algebra.TensorProduct.map (AlgHom.id F k) φ a) := by
  classical
  -- In the bases `1 ⊗ b_i`, the matrices of the two actions are `F`-algebra homomorphisms
  -- `ΘR`, `ΘS` out of `k ⊗_F R`, `k ⊗_F S`, intertwined by `id ⊗ φ`.
  let b := Module.Free.chooseBasis E V
  let bR := Algebra.TensorProduct.basis (E ⊗[F] R) b
  let bS := Algebra.TensorProduct.basis (E ⊗[F] S) b
  let ψ := Algebra.TensorProduct.map (AlgHom.id F E) φ
  let ΘR : k ⊗[F] R →ₐ[F] Matrix _ _ (E ⊗[F] R) :=
    ((LinearMap.toMatrixAlgEquiv bR).toAlgHom.restrictScalars F).comp
      (baseChangeSMulAlgHom F E k V R)
  let ΘS : k ⊗[F] S →ₐ[F] Matrix _ _ (E ⊗[F] S) :=
    ((LinearMap.toMatrixAlgEquiv bS).toAlgHom.restrictScalars F).comp
      (baseChangeSMulAlgHom F E k V S)
  have hΘ : (ψ.mapMatrix).comp ΘR = ΘS.comp (Algebra.TensorProduct.map (AlgHom.id F k) φ) := by
    ext x : 2
    · ext i j
      simp only [ΘR, ΘS, ψ, bR, bS, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, baseChangeSMulAlgHom_tmul,
        ← Algebra.TensorProduct.one_def, mul_one, AlgHom.restrictScalars_apply,
        AlgEquiv.coe_toAlgHom, LinearMap.toMatrixAlgEquiv_apply, AlgHom.mapMatrix_apply,
        Matrix.map_apply]
      simp [Algebra.TensorProduct.algebraMap_apply]
    · ext i j
      simp only [ΘR, ΘS, ψ, bR, bS, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.map_tmul, baseChangeSMulAlgHom_tmul, map_one,
        AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, LinearMap.toMatrixAlgEquiv_apply,
        AlgHom.mapMatrix_apply, Matrix.map_apply]
      simp only [LinearMap.baseChange_one, one_mul, Algebra.TensorProduct.basis_apply,
        Module.algebraMap_end_apply, map_smul, Algebra.TensorProduct.basis_repr_tmul,
        Module.Basis.repr_self, Finsupp.mapRange_single, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, one_smul, Finsupp.smul_single, smul_eq_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
  rw [smulDetBaseChange_apply, smulDetBaseChange_apply, ← LinearMap.det_toMatrix bR,
    ← LinearMap.det_toMatrix bS]
  have := congr($hΘ a)
  simp only [AlgHom.comp_apply, ΘR, ΘS, AlgHom.restrictScalars_apply,
    AlgEquiv.coe_toAlgHom] at this
  rw [AlgHom.map_det]
  exact congrArg Matrix.det this

end TauCeti
