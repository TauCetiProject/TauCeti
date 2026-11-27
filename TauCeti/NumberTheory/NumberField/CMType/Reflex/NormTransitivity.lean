/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm

/-!
# The reflex norm through the norm to the reflex field

Let `Φ` be a CM type on a number field `E` with reflex field `E*`, and `k ⊆ ℂ` a subfield
containing `E*`. Then `N_{k,Φ} = N_Φ ∘ Nm_{k/E*}`, where `N_Φ = N_{E*,Φ}`
(`TauCeti.CMType.reflexNorm_apply_eq_reflexNorm_norm`; Milne, *Complex Multiplication*,
Proposition 1.23, p.16). If `V` is the representation of `E` over `E*` with the type trace, then
`k ⊗_{E*} V` is a representation over `k` with the type trace, and the reflex norms are the
determinants over `E` of the scalar actions on these.

The comparison of the determinants is a general base change statement. Let `V` be a module over
a commutative ring `E` with a commuting action of a field `C`, free and finite over `E`, and `k` an
extension of `C`. Then `E` acts on `k ⊗_C V` through `V` (`TauCeti.baseChangeAction`), commuting
with `k`, and for `a ∈ k`

`det_E(a | k ⊗_C V) = det_E(Nm_{k/C}(a) | V)`

(`TauCeti.smulDet_baseChange`). In the basis `κ_i ⊗ β_j` of `k ⊗_C V` the matrix of `a` is the
block matrix whose blocks are the matrices of the entries of the matrix of multiplication by `a`
on `k`; these commute, so Silvester's theorem `Matrix.det_det` computes its determinant. If `k`
has infinite degree over `C`, both sides are the junk value `1`.

## Main results

* `TauCeti.smulDet_baseChange`: `det_E(a | k ⊗_C V) = det_E(Nm_{k/C}(a) | V)`.
* `TauCeti.CMType.reflexNorm_apply_eq_reflexNorm_norm`: `N_{k,Φ} = N_Φ ∘ Nm_{k/E*}`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Proposition 1.23, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti

section BaseChange

variable (C k E V : Type*) [Field C] [Field k] [Algebra C k] [CommRing E]
  [AddCommGroup V] [Module E V] [Module C V] [SMulCommClass E C V]

/-- `E` acts on `k ⊗_C V` through `V`: `c (x ⊗ v) = x ⊗ c v`. -/
noncomputable def baseChangeAction : E →+* Module.End k (k ⊗[C] V) where
  toFun c := (DistribSMul.toLinearMap C V c).baseChange k
  map_one' := by
    ext
    simp
  map_mul' c d := by
    ext
    simp [mul_smul]
  map_zero' := by
    ext
    simp
  map_add' c d := by
    ext
    simp [add_smul, TensorProduct.tmul_add]

/-- The module structure of `k ⊗_C V` over `E` given by `TauCeti.baseChangeAction`. -/
noncomputable abbrev baseChangeModule : Module E (k ⊗[C] V) :=
  Module.compHom _ (baseChangeAction C k E V)

attribute [local instance] baseChangeModule

theorem smulCommClass_baseChangeModule : SMulCommClass E k (k ⊗[C] V) :=
  SMul.comp.smulCommClass (α := k ⊗[C] V) (β := k) (baseChangeAction C k E V)

attribute [local instance] smulCommClass_baseChangeModule

variable {C k E V}

theorem baseChangeModule_smul_tmul (c : E) (x : k) (v : V) :
    c • (x ⊗ₜ[C] v) = x ⊗ₜ[C] (c • v) := by
  change baseChangeAction C k E V c (x ⊗ₜ[C] v) = _
  simp [baseChangeAction]

open scoped Classical in
/-- The coordinates `k ⊗_C V ≃ (ι →₀ V)` in a basis `κ` of `k` over `C`, which are `E`-linear. -/
private noncomputable def baseChangeFinsuppEquiv {ι : Type*} (κ : Module.Basis ι C k) :
    k ⊗[C] V ≃ₗ[E] (ι →₀ V) :=
  { TensorProduct.equivFinsuppOfBasisLeft κ with
    map_smul' c z := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
          smul_add, map_add] at hx hy ⊢
        rw [hx, hy]
      | tmul x v =>
        ext i
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
          baseChangeModule_smul_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
          Finsupp.smul_apply]
        exact (smul_comm c (κ.repr x i) v).symm }

/-- The basis `κ_i ⊗ β_j` of `k ⊗_C V` over `E`. -/
private noncomputable def baseChangeBasis {ι n : Type*} (κ : Module.Basis ι C k)
    (β : Module.Basis n E V) : Module.Basis (ι × n) E (k ⊗[C] V) :=
  ((Finsupp.basis fun _ ↦ β).reindex (Equiv.sigmaEquivProd _ _)).map
    (baseChangeFinsuppEquiv κ).symm

private theorem smulDet_baseChange_of_finite [Module.Finite C k] [Module.Free E V]
    [Module.Finite E V] (a : k) :
    smulDet E k (k ⊗[C] V) a = smulDet E C V (Algebra.norm C a) := by
  classical
  have : SMulCommClass k E (k ⊗[C] V) := .symm E k _
  have : SMulCommClass C E V := .symm E C V
  let κ := Module.Free.chooseBasis C k
  let β := Module.Free.chooseBasis E V
  let γ := baseChangeBasis κ β
  let f : C →+* Matrix (Module.Free.ChooseBasisIndex E V) (Module.Free.ChooseBasisIndex E V) E :=
    (LinearMap.toMatrixAlgEquiv β).toRingHom.comp (Module.toModuleEnd E V)
  rw [smulDet_apply, smulDet_apply, ← LinearMap.det_toMatrix γ, ← LinearMap.det_toMatrix β,
    Algebra.norm_eq_matrix_det κ]
  change _ = (f (Algebra.leftMulMatrix κ a).det).det
  rw [Matrix.det_det]
  congr 1
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hγ : γ (i', j') = κ i' ⊗ₜ[C] β j' := by
    simp [γ, baseChangeBasis, baseChangeFinsuppEquiv,
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  rw [LinearMap.toMatrix_apply, hγ]
  simp only [γ, baseChangeBasis, baseChangeFinsuppEquiv, f]
  simp [TensorProduct.smul_tmul', LinearMap.toMatrixAlgEquiv_apply,
    Algebra.leftMulMatrix_eq_repr_mul]

/-- **Base change of the determinant of a scalar action.** For `a ∈ k`,
`det_E(a | k ⊗_C V) = det_E(Nm_{k/C}(a) | V)`. If `k` has infinite degree over `C`, both sides
are the junk value `1`. -/
theorem smulDet_baseChange [Module.Free E V] [Module.Finite E V] (a : k) :
    smulDet E k (k ⊗[C] V) a = smulDet E C V (Algebra.norm C a) := by
  by_cases hk : Module.Finite C k
  · exact smulDet_baseChange_of_finite a
  nontriviality E
  have : SMulCommClass k E (k ⊗[C] V) := .symm E k _
  rw [Algebra.norm_eq_one_of_not_module_finite hk, map_one, smulDet_apply]
  let κ := Module.Free.chooseBasis C k
  let β := Module.Free.chooseBasis E V
  have : Infinite (Module.Free.ChooseBasisIndex C k) :=
    not_finite_iff_infinite.1 fun _ ↦ hk (Module.Finite.of_basis κ)
  cases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex E V) with
  | inl _ =>
    have : Subsingleton (k ⊗[C] V) := (baseChangeBasis κ β).repr.toEquiv.subsingleton
    exact LinearMap.det_eq_one_of_subsingleton _
  | inr _ =>
    exact LinearMap.det_eq_one_of_not_module_finite
      (Module.not_finite_of_infinite_basis (baseChangeBasis κ β)) _

end BaseChange

namespace CMType

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ}

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable baseChangeModule
  smulCommClass_baseChangeModule

/-- **The reflex norm through the norm to the reflex field.** For a subfield `k ⊆ ℂ` containing
the reflex field `E*`, `N_{k,Φ} = N_Φ ∘ Nm_{k/E*}`, where `N_Φ = N_{E*,Φ}`. If `k` has infinite
degree, both sides are the junk value `1`. -/
theorem reflexNorm_apply_eq_reflexNorm_norm (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : k) :
    letI := (IntermediateField.inclusion hk).toRingHom.toAlgebra
    Φ.reflexNorm hk a = Φ.reflexNorm le_rfl (Algebra.norm Φ.reflexField a) := by
  let := (IntermediateField.inclusion hk).toRingHom.toAlgebra
  let C := Φ.reflexField
  -- The representation `V` of `E` over `E*` with the type trace, and its base change to `k`.
  obtain ⟨n, ρ, hρ⟩ := Φ.exists_trace_eq_typeTrace (le_refl Φ.reflexField)
  let V := Fin n → C
  let := Module.compHom V ρ
  have := SMul.comp.smulCommClass (α := V) (β := C) ρ
  have hV (c : E) : (LinearMap.trace C V (DistribSMul.toLinearMap C V c) : ℂ) = Φ.typeTrace c := by
    rw [DistribSMul.toLinearMap_compHom]
    exact hρ c
  have hW (c : E) : (LinearMap.trace k (k ⊗[C] V) (DistribSMul.toLinearMap k (k ⊗[C] V) c) : ℂ) =
      Φ.typeTrace c := by
    have h : DistribSMul.toLinearMap k (k ⊗[C] V) c =
        (DistribSMul.toLinearMap C V c).baseChange k := rfl
    rw [h, LinearMap.trace_baseChange, ← hV]
    rfl
  have : IsScalarTower ℚ E V := IsScalarTower.of_algebraMap_smul fun q v ↦ by
    change ρ (algebraMap ℚ E q) v = q • v
    rw [← RingHom.toRatAlgHom_apply, AlgHom.commutes, Module.algebraMap_end_apply]
  have : Module.Finite ℚ V := Module.Finite.trans C V
  have : Module.Finite E V := Module.Finite.of_restrictScalars_finite ℚ E V
  rw [reflexNorm_eq_smulDet Φ hk (k ⊗[C] V) hW, reflexNorm_eq_smulDet Φ le_rfl V hV,
    smulDet_baseChange]

end CMType

end TauCeti
