/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Determinant
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry

/-!
# Base change of signed hermitian spaces

Let `K → K'` be a map of commutative rings carrying involutions `σ` of `K` and `σ'` of `K'`
that are compatible: `σ' (algebraMap k) = algebraMap (σ k)`. A `σ`-sesquilinear form `h` on a
`K`-module `V` extends to a `σ'`-sesquilinear form `h_{K'}` on `V' = K' ⊗[K] V`, determined on
pure tensors by `h_{K'} (a ⊗ x) (b ⊗ y) = σ' a * b * h x y`. For a quadratic étale algebra
`E/F` with involution `σ`, a field extension `F'/F`, `E' = E ⊗_F F'` and `σ' = σ ⊗ 1`, this is
the base change `V ⊗_F F' = V ⊗_E E'` of a hermitian space.

The construction uses `TensorProduct.lift` for maps semilinear over `σ`, in each variable, since
Mathlib's `LinearMap.BilinMap.baseChange` covers bilinear forms only.

If `h` is `ε`-hermitian, so is `h_{K'}`, and in the basis `1 ⊗ bᵢ` of `V'` its Gram matrix is
the image of the Gram matrix of `h` in a basis `b` of `V`. Over an artinian ring `K`, such as a
field or a quadratic étale algebra over a field, the Gram matrix of a nondegenerate form is
invertible (`TauCeti.SignedHermitianSpace.isUnit_toMatrix₂`), so its image is invertible too and
`h_{K'}` is again nondegenerate: a finite free signed hermitian space `H` over `K` has a base
change `H.baseChange K' σ' hσ` over `K'`. Base change carries isometric equivalences to
isometric equivalences, and Gram determinants to their images.

## Main definitions

* `TauCeti.SignedHermitianSpace.baseChangeForm`: the base change of a sesquilinear form.
* `TauCeti.SignedHermitianSpace.baseChange`: the base change of a finite free signed hermitian
  space over an artinian ring.
* `TauCeti.SignedHermitianSpace.IsometryEquiv.baseChange`: the base change of an isometric
  equivalence.

## Main statements

* `TauCeti.SignedHermitianSpace.baseChangeForm_tmul`: the value on pure tensors.
* `TauCeti.SignedHermitianSpace.toMatrix₂_baseChangeForm`: the Gram matrix in the base-changed
  basis is the image of the Gram matrix.
* `TauCeti.SignedHermitianSpace.det_toMatrix₂_baseChange`: so is the Gram determinant.
* `TauCeti.SignedHermitianSpace.Equivalent.baseChange`: base change preserves isometry.
-/

public section

open Matrix Module TensorProduct

namespace TauCeti

namespace SignedHermitianSpace

variable {K K' V V₁ V₂ : Type*} [CommRing K] [CommRing K'] [Algebra K K'] {σ : K →+* K}
  {σ' : K' →+* K'} {ε : ℤˣ} [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

/-! ### The base change of a sesquilinear form -/

section Form

variable (K' σ')

/-- The first variable of the base-changed form, as a map semilinear over `σ` for the
`K`-module structures: `a ⊗ x ↦ σ' a • (h x)_{K'}`. -/
private noncomputable def baseChangeFormAux
    (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k)) (B : V →ₛₗ[σ] V →ₗ[K] K) :
    K' ⊗[K] V →ₛₗ[σ] Dual K' (K' ⊗[K] V) :=
  TensorProduct.lift <| LinearMap.mk₂'ₛₗ σ σ (fun a x ↦ σ' a • Dual.baseChange K' (B x))
    (fun a₁ a₂ x ↦ by rw [map_add, add_smul])
    (fun k a x ↦ by
      rw [Algebra.smul_def, map_mul, hσ, mul_smul, algebraMap_smul])
    (fun a x₁ x₂ ↦ by rw [map_add, map_add, smul_add])
    (fun k a x ↦ by rw [LinearMap.map_smulₛₗ, map_smul, smul_comm])

private theorem baseChangeFormAux_tmul
    (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k)) (B : V →ₛₗ[σ] V →ₗ[K] K)
    (a : K') (x : V) :
    baseChangeFormAux K' σ' hσ B (a ⊗ₜ x) = σ' a • Dual.baseChange K' (B x) :=
  rfl

/-- The **base change** `h_{K'}` of a `σ`-sesquilinear form `h` on `V` to `K' ⊗[K] V`, for an
involution `σ'` of `K'` compatible with `σ`: the `σ'`-sesquilinear form with
`h_{K'} (a ⊗ x) (b ⊗ y) = σ' a * b * h x y`
(`TauCeti.SignedHermitianSpace.baseChangeForm_tmul`). -/
noncomputable def baseChangeForm
    (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k)) (B : V →ₛₗ[σ] V →ₗ[K] K) :
    K' ⊗[K] V →ₛₗ[σ'] K' ⊗[K] V →ₗ[K'] K' where
  toFun := baseChangeFormAux K' σ' hσ B
  map_add' := map_add _
  map_smul' c u := by
    induction u using TensorProduct.inductionOn with
    | tmul a x =>
      rw [smul_tmul', baseChangeFormAux_tmul, baseChangeFormAux_tmul, smul_eq_mul, map_mul,
        mul_smul]
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]

variable {K' σ'} (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k))
  (B : V →ₛₗ[σ] V →ₗ[K] K)

/-- The base-changed form on pure tensors: `h_{K'} (a ⊗ x) (b ⊗ y) = σ' a * b * h x y`. -/
@[simp]
theorem baseChangeForm_tmul (a b : K') (x y : V) :
    baseChangeForm K' σ' hσ B (a ⊗ₜ x) (b ⊗ₜ y) = σ' a * b * algebraMap K K' (B x y) := by
  change (σ' a • Dual.baseChange K' (B x)) (b ⊗ₜ y) = _
  rw [LinearMap.smul_apply, Dual.baseChange_apply_tmul, smul_eq_mul, Algebra.smul_def]
  ring

/-- The base-changed form on vectors `1 ⊗ x`, `1 ⊗ y` is the image of the form. -/
theorem baseChangeForm_one_tmul (x y : V) :
    baseChangeForm K' σ' hσ B (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap K K' (B x y) := by
  rw [baseChangeForm_tmul, map_one, one_mul, one_mul]

/-- **The Gram matrix of the base-changed form** in the basis `1 ⊗ bᵢ` is the image of the Gram
matrix of the form in the basis `b`. -/
theorem toMatrix₂_baseChangeForm {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V) :
    LinearMap.toMatrix₂ (b.baseChange K') (b.baseChange K') (baseChangeForm K' σ' hσ B) =
      (LinearMap.toMatrix₂ b b B).map (algebraMap K K') := by
  ext i j
  simp [LinearMap.toMatrix₂_apply, Basis.baseChange_apply]

end Form

/-! ### The base change of a signed hermitian space -/

section Space

variable (K' σ') (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k))

/-- The base change of an `ε`-hermitian form is `ε`-hermitian. -/
theorem baseChangeForm_swap (H : SignedHermitianSpace K V σ ε) [RingHomInvPair σ' σ']
    (u v : K' ⊗[K] V) :
    baseChangeForm K' σ' hσ H.form v u = ε • σ' (baseChangeForm K' σ' hσ H.form u v) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, map_add, smul_add, h₁, h₂]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, map_add, smul_add, h₁, h₂]
    | tmul b y =>
      rw [baseChangeForm_tmul, baseChangeForm_tmul, H.form_swap x y]
      simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, hσ,
        RingHomInvPair.comp_apply_eq₂]
      ring

variable [IsArtinianRing K] [Module.Free K V] [Module.Finite K V] [RingHomInvPair σ' σ']

/-- The base change of a finite free signed hermitian space over an artinian ring is
nondegenerate: in the basis `1 ⊗ bᵢ` its Gram matrix is the image of the invertible Gram matrix
of the space (`TauCeti.SignedHermitianSpace.isUnit_toMatrix₂`). -/
theorem separatingLeft_baseChangeForm (H : SignedHermitianSpace K V σ ε) :
    (baseChangeForm K' σ' hσ H.form).SeparatingLeft := by
  classical
  let b := Module.Free.chooseBasis K V
  let b' := b.baseChange K'
  have hG : IsUnit
      (LinearMap.toMatrix₂ b' b' (baseChangeForm K' σ' hσ H.form)) := by
    rw [toMatrix₂_baseChangeForm]
    exact (H.isUnit_toMatrix₂ b).map (algebraMap K K').mapMatrix
  intro u hu
  -- The coordinates of `u`, conjugated, lie in the kernel of the invertible Gram matrix.
  have hvec : (fun i ↦ σ' (b'.repr u i)) ᵥ*
      LinearMap.toMatrix₂ b' b' (baseChangeForm K' σ' hσ H.form) = 0 := by
    ext j
    have key : baseChangeForm K' σ' hσ H.form u (b' j) =
        ∑ i, σ' (b'.repr u i) * baseChangeForm K' σ' hσ H.form (b' i) (b' j) := by
      conv_lhs => rw [← b'.sum_repr u]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    simpa [Matrix.vecMul, dotProduct, LinearMap.toMatrix₂_apply, ← key] using hu (b' j)
  have hzero : (fun i ↦ σ' (b'.repr u i)) = 0 :=
    Matrix.vecMul_injective_of_isUnit hG (by beta_reduce; rw [hvec, Matrix.zero_vecMul])
  refine b'.repr.injective (Finsupp.ext fun i ↦ ?_)
  have := congrFun hzero i
  rw [Pi.zero_apply] at this
  simpa using congrArg σ' this

/-- The **base change** of a finite free signed hermitian space `H` over an artinian ring `K`
to `K'`, along an involution `σ'` of `K'` compatible with the involution `σ` of `K`: the module
`K' ⊗[K] V` with the form `h_{K'} (a ⊗ x) (b ⊗ y) = σ' a * b * h x y`. -/
noncomputable def baseChange (H : SignedHermitianSpace K V σ ε) :
    SignedHermitianSpace K' (K' ⊗[K] V) σ' ε where
  form := baseChangeForm K' σ' hσ H.form
  form_swap := baseChangeForm_swap K' σ' hσ H
  separatingLeft := separatingLeft_baseChangeForm K' σ' hσ H

variable {K' σ' hσ}

@[simp]
theorem baseChange_form (H : SignedHermitianSpace K V σ ε) :
    (H.baseChange K' σ' hσ).form = baseChangeForm K' σ' hσ H.form :=
  (rfl)

/-- **The Gram determinant of the base change** in the basis `1 ⊗ bᵢ` is the image of the Gram
determinant. In particular the determinant class of the base change is the image of the
determinant class. -/
theorem det_toMatrix₂_baseChange (H : SignedHermitianSpace K V σ ε) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι K V) :
    (LinearMap.toMatrix₂ (b.baseChange K') (b.baseChange K') (H.baseChange K' σ' hσ).form).det =
      algebraMap K K' (LinearMap.toMatrix₂ b b H.form).det := by
  rw [baseChange_form, toMatrix₂_baseChangeForm, RingHom.map_det]
  rfl

variable [Module.Free K V₁] [Module.Finite K V₁] [Module.Free K V₂] [Module.Finite K V₂]
  {H₁ : SignedHermitianSpace K V₁ σ ε} {H₂ : SignedHermitianSpace K V₂ σ ε}

/-- The **base change of an isometric equivalence** `f : H₁ ≃ H₂`: the equivalence
`1 ⊗ f : K' ⊗[K] V₁ ≃ K' ⊗[K] V₂`. -/
noncomputable def IsometryEquiv.baseChange (f : IsometryEquiv H₁ H₂) :
    IsometryEquiv (H₁.baseChange K' σ' hσ) (H₂.baseChange K' σ' hσ) where
  toLinearEquiv := f.toLinearEquiv.baseChange K K' V₁ V₂
  map_app' u v := by
    change baseChangeForm K' σ' hσ H₂.form (f.toLinearEquiv.baseChange K K' V₁ V₂ u)
      (f.toLinearEquiv.baseChange K K' V₁ V₂ v) = baseChangeForm K' σ' hσ H₁.form u v
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul b y =>
        rw [LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, baseChangeForm_tmul,
          baseChangeForm_tmul, show H₂.form (f.toLinearEquiv x) (f.toLinearEquiv y) =
            H₁.form x y from f.map_app x y]

@[simp]
theorem IsometryEquiv.baseChange_tmul (f : IsometryEquiv H₁ H₂) (a : K') (x : V₁) :
    f.baseChange (K' := K') (σ' := σ') (hσ := hσ) (a ⊗ₜ x) = a ⊗ₜ f x :=
  (rfl)

/-- **Base change preserves isometry.** -/
theorem Equivalent.baseChange (h : Equivalent H₁ H₂) :
    Equivalent (H₁.baseChange K' σ' hσ) (H₂.baseChange K' σ' hσ) :=
  let ⟨f⟩ := h.nonempty
  f.baseChange.equivalent

end Space

end SignedHermitianSpace

end TauCeti
