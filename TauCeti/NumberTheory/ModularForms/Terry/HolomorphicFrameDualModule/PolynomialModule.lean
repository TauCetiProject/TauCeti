/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.HolomorphicFrameDualModule.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Weak-form modules of a frame are free over `ℂ[j]`

`VectorWeakForm d w σ` is a `ℂ[X]`-module through `P • F = P(j) F`. For a weak frame `Φ` of weight
`k` whose contragredient frame grows at most exponentially (`WeakFrame.DualGrowth`), the polynomial
combinations `τ ↦ Φ(τ) P(j(τ))` give a `ℂ[X]`-linear equivalence
`WeakFrame.polynomialCoordinatesEquiv` from `Fin d → ℂ[X]` onto the covariant weak forms, hence a
basis `WeakFrame.polynomialBasis` on the frame columns. The contragredient weak forms
`DualWeakForm Φ` are the covariant weak forms of `Φ.dualFrame h`, so the same declarations applied
to `Φ.dualFrame h` and `Φ.dualGrowth_dualFrame h` give their basis on the dual-frame columns.

`WeakFrame.polynomialPairing` pairs the two modules by the dot product of polynomial coordinates. It
is perfect and, evaluated at `j(τ)`, it is the pointwise bilinear pairing of the two vectors.
-/

public noncomputable section

open Function Matrix Module Polynomial
open scoped Matrix MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.Terry

namespace VectorWeakForm

variable {d : ℕ} {w : ℤ} {σ : SL(2, ℤ) → Matrix (Fin d) (Fin d) ℂ} (F : VectorWeakForm d w σ)

instance : Zero (VectorWeakForm d w σ) where
  zero :=
    { toFun := 0
      mdifferentiable_entry := fun _ ↦ mdifferentiable_const
      transform := by simp
      exists_isBigO_exp := fun _ ↦ (isWeakForm_zero (Γ := ⊥)).exists_isBigO_exp }

instance : Add (VectorWeakForm d w σ) where
  add F G :=
    { toFun := F.toFun + G.toFun
      mdifferentiable_entry := fun i ↦ (F.mdifferentiable_entry i).add (G.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        simp only [Pi.add_apply, F.transform, G.transform, mulVec_add, smul_add]
      exists_isBigO_exp := fun i ↦
        ((F.isWeakForm_bot i).add (G.isWeakForm_bot i)).exists_isBigO_exp }

@[simp] theorem zero_toFun : (0 : VectorWeakForm d w σ).toFun = 0 := rfl

@[simp] theorem add_toFun (G : VectorWeakForm d w σ) : (F + G).toFun = F.toFun + G.toFun := rfl

instance : SMul ℕ (VectorWeakForm d w σ) where
  smul := nsmulRec

@[simp] theorem nsmul_toFun (n : ℕ) : (n • F).toFun = n • F.toFun := by
  induction n with
  | zero =>
      change (0 : VectorWeakForm d w σ).toFun = 0 • F.toFun
      simp only [zero_toFun, zero_nsmul]
  | succ n hn =>
      change (n • F + F).toFun = (n + 1) • F.toFun
      rw [add_toFun, hn, succ_nsmul]

instance : AddCommMonoid (VectorWeakForm d w σ) :=
  Function.Injective.addCommMonoid VectorWeakForm.toFun (fun _ _ ↦ VectorWeakForm.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ nsmul_toFun _ _)

instance : SMul ℂ[X] (VectorWeakForm d w σ) where
  smul P F :=
    { toFun := fun τ ↦ aeval (ModularForm.j τ) P • F.toFun τ
      mdifferentiable_entry := fun i ↦
        (polynomialJ_isWeakForm P).mdifferentiable.mul (F.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        rw [F.transform, ModularForm.j_smul_SL2Z, mulVec_smul, smul_comm]
      exists_isBigO_exp := fun i ↦ by
        simpa only [zero_add, Pi.mul_def, Pi.smul_apply, smul_eq_mul] using
          (((polynomialJ_isWeakForm P).mono bot_le).mul (F.isWeakForm_bot i)).exists_isBigO_exp }

@[simp] theorem smul_toFun (P : ℂ[X]) :
    (P • F).toFun = fun τ ↦ aeval (ModularForm.j τ) P • F.toFun τ := rfl

instance : Module ℂ[X] (VectorWeakForm d w σ) where
  one_smul F := VectorWeakForm.ext <| by funext τ i; simp
  mul_smul P Q F := VectorWeakForm.ext <| by funext τ i; simp [map_mul, mul_assoc]
  smul_add P F G := VectorWeakForm.ext <| by funext τ i; simp [mul_add]
  smul_zero P := VectorWeakForm.ext <| by funext τ i; simp
  add_smul P Q F := VectorWeakForm.ext <| by funext τ i; simp [map_add, add_mul]
  zero_smul F := VectorWeakForm.ext <| by funext τ i; simp

end VectorWeakForm

namespace WeakFrame

variable {d : ℕ} {k : ℤ} (Φ : WeakFrame d k)

private theorem isWeakForm_bot_mulVec_aeval (P : Fin d → ℂ[X]) (i : Fin d) :
    IsWeakForm ⊥ k fun τ ↦ (Φ.toFun τ *ᵥ fun a ↦ aeval (ModularForm.j τ) (P a)) i :=
  Φ.isWeakForm_bot_mulVec (fun a ↦ (polynomialJ_isWeakForm (P a)).mono bot_le) i

/-- The covariant weak form `τ ↦ Φ(τ) P(j(τ))` with polynomial coordinates `P`, as a `ℂ[X]`-linear
map. -/
def polynomialWeakForm : (Fin d → ℂ[X]) →ₗ[ℂ[X]] CovariantWeakForm Φ where
  toFun P :=
    { toFun := fun τ ↦ Φ.toFun τ *ᵥ fun a ↦ aeval (ModularForm.j τ) (P a)
      mdifferentiable_entry := fun i ↦ (isWeakForm_bot_mulVec_aeval Φ P i).mdifferentiable
      transform := fun γ τ ↦ by
        simp only [Φ.transform, ModularForm.j_smul_SL2Z, smul_mulVec, mulVec_mulVec]
      exists_isBigO_exp := fun i ↦ (isWeakForm_bot_mulVec_aeval Φ P i).exists_isBigO_exp }
  map_add' P Q := VectorWeakForm.ext <| funext fun τ ↦ by
    change (Φ.toFun τ *ᵥ fun a ↦ aeval (ModularForm.j τ) (P a + Q a)) =
      (Φ.toFun τ *ᵥ fun a ↦ aeval (ModularForm.j τ) (P a)) +
        Φ.toFun τ *ᵥ fun a ↦ aeval (ModularForm.j τ) (Q a)
    simp only [map_add]
    exact mulVec_add _ _ _
  map_smul' R P := VectorWeakForm.ext <| funext fun τ ↦ by
    change (Φ.toFun τ *ᵥ fun a ↦ aeval (ModularForm.j τ) (R * P a)) =
      aeval (ModularForm.j τ) R • Φ.toFun τ *ᵥ fun a ↦ aeval (ModularForm.j τ) (P a)
    simp only [map_mul]
    exact mulVec_smul (Φ.toFun τ) (aeval (ModularForm.j τ) R) fun a ↦ aeval (ModularForm.j τ) (P a)

@[simp]
theorem polynomialWeakForm_toFun (P : Fin d → ℂ[X]) (τ : ℍ) :
    (Φ.polynomialWeakForm P).toFun τ = Φ.toFun τ *ᵥ fun a ↦ aeval (ModularForm.j τ) (P a) := by
  simp only [polynomialWeakForm, LinearMap.coe_mk, AddHom.coe_mk]

/-- The frame coordinates of `Φ.polynomialWeakForm P` are the values of `P` at `j`. -/
theorem coordinates_polynomialWeakForm (P : Fin d → ℂ[X]) (τ : ℍ) :
    (Φ.polynomialWeakForm P).coordinates τ = fun a ↦ aeval (ModularForm.j τ) (P a) := by
  rw [CovariantWeakForm.coordinates, polynomialWeakForm_toFun,
    nonsing_inv_mulVec_mulVec (isUnit_iff_ne_zero.mpr (Φ.det_ne_zero τ))]

/-- Distinct polynomial coordinates give distinct covariant weak forms. -/
theorem polynomialWeakForm_injective : Injective Φ.polynomialWeakForm := by
  intro P Q hPQ
  funext a
  refine ModularForm.aeval_j_injective (R := ℂ) (algebraMap ℂ ℂ).injective (funext fun τ ↦ ?_)
  simpa only [coordinates_polynomialWeakForm] using
    congrFun (congrArg (fun F : CovariantWeakForm Φ ↦ F.coordinates τ) hPQ) a

/-- If the contragredient frame grows at most exponentially, every covariant weak form has
polynomial coordinates: its frame coordinates are level-one weak forms of weight zero, hence
polynomials in `j`. -/
theorem polynomialWeakForm_surjective (h : Φ.DualGrowth) : Surjective Φ.polynomialWeakForm := by
  intro F
  choose P hP using fun i ↦ exists_aeval_j_eq_of_isWeakForm (F.isWeakForm_coordinates h i)
  refine ⟨P, VectorWeakForm.ext (funext fun τ ↦ ?_)⟩
  rw [polynomialWeakForm_toFun,
    show (fun a ↦ aeval (ModularForm.j τ) (P a)) = F.coordinates τ from funext fun a ↦ hP a τ,
    CovariantWeakForm.coordinates, mulVec_nonsing_inv_mulVec
      (isUnit_iff_ne_zero.mpr (Φ.det_ne_zero τ))]

/-- Polynomial coordinates in the frame, as a `ℂ[X]`-linear equivalence onto the covariant weak
forms. -/
@[expose] def polynomialCoordinatesEquiv (h : Φ.DualGrowth) :
    (Fin d → ℂ[X]) ≃ₗ[ℂ[X]] CovariantWeakForm Φ :=
  LinearEquiv.ofBijective Φ.polynomialWeakForm
    ⟨Φ.polynomialWeakForm_injective, Φ.polynomialWeakForm_surjective h⟩

/-- **The covariant weak forms are free over `ℂ[X]` on the frame columns.** Applied to
`Φ.dualFrame h` and `Φ.dualGrowth_dualFrame h`, this is a basis of `DualWeakForm Φ` on the columns
of the contragredient frame. -/
def polynomialBasis (h : Φ.DualGrowth) : Basis (Fin d) ℂ[X] (CovariantWeakForm Φ) :=
  (Pi.basisFun ℂ[X] (Fin d)).map (Φ.polynomialCoordinatesEquiv h)

/-- The `ℂ[X]`-bilinear pairing of the covariant and the contragredient weak forms: the dot product
of their polynomial coordinates in the frame and in the contragredient frame. -/
def polynomialPairing (h : Φ.DualGrowth) :
    CovariantWeakForm Φ →ₗ[ℂ[X]] DualWeakForm Φ →ₗ[ℂ[X]] ℂ[X] :=
  (dotProductBilin ℂ[X] ℂ[X]).compl₁₂ (Φ.polynomialCoordinatesEquiv h).symm.toLinearMap
    ((Φ.dualFrame h).polynomialCoordinatesEquiv (Φ.dualGrowth_dualFrame h)).symm.toLinearMap

/-- The coordinate pairing is perfect. -/
instance polynomialPairing_isPerfPair (h : Φ.DualGrowth) : (Φ.polynomialPairing h).IsPerfPair := by
  unfold polynomialPairing
  infer_instance

/-- On polynomial combinations of the frame and of the contragredient frame, the coordinate pairing
is the dot product of the coordinates. -/
@[simp]
theorem polynomialPairing_polynomialWeakForm (h : Φ.DualGrowth) (P Q : Fin d → ℂ[X]) :
    Φ.polynomialPairing h (Φ.polynomialWeakForm P) ((Φ.dualFrame h).polynomialWeakForm Q) =
      ∑ i, P i * Q i := by
  have hP : (Φ.polynomialCoordinatesEquiv h).symm (Φ.polynomialWeakForm P) = P :=
    (LinearEquiv.symm_apply_eq _).mpr (LinearEquiv.ofBijective_apply _ _).symm
  have hQ : ((Φ.dualFrame h).polynomialCoordinatesEquiv (Φ.dualGrowth_dualFrame h)).symm
      ((Φ.dualFrame h).polynomialWeakForm Q) = Q :=
    (LinearEquiv.symm_apply_eq _).mpr (LinearEquiv.ofBijective_apply _ _).symm
  rw [polynomialPairing, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, hP, hQ]
  simp [dotProduct]

/-- Evaluated at `j(τ)`, the coordinate pairing is the pointwise bilinear pairing of the two weak
forms. -/
theorem aeval_polynomialPairing (h : Φ.DualGrowth) (F : CovariantWeakForm Φ)
    (G : DualWeakForm Φ) (τ : ℍ) :
    aeval (ModularForm.j τ) (Φ.polynomialPairing h F G) = F.toFun τ ⬝ᵥ G.toFun τ := by
  obtain ⟨P, rfl⟩ := Φ.polynomialWeakForm_surjective h F
  obtain ⟨Q, rfl⟩ := (Φ.dualFrame h).polynomialWeakForm_surjective (Φ.dualGrowth_dualFrame h) G
  have hdet : IsUnit (Φ.toFun τ)ᵀ.det :=
    isUnit_iff_ne_zero.mpr (by rw [det_transpose]; exact Φ.det_ne_zero τ)
  rw [polynomialPairing_polynomialWeakForm, polynomialWeakForm_toFun, polynomialWeakForm_toFun]
  change _ = _ ⬝ᵥ (Φ.dual τ *ᵥ _)
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, HolomorphicFrame.dual,
    transpose_nonsing_inv, mulVec_nonsing_inv_mulVec hdet]
  simp [dotProduct, mul_comm]

end WeakFrame

end TauCeti.Terry
