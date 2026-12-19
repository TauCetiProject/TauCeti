/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.HolomorphicFrameDualModule.Basic
public import Mathlib.LinearAlgebra.StdBasis

/-! # Polynomial module structures on the two weak-form carriers -/

public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup Module Polynomial
open scoped BigOperators ENNReal Manifold Matrix Matrix.Norms.Operator Topology

namespace TauCeti.Terry

namespace DualWeakForm

variable {d : ℕ} {k : ℤ} {Φ : WeakFrame d k} (G : DualWeakForm Φ)

public instance : Zero (DualWeakForm Φ) where
  zero :=
    { toFun := 0
      mdifferentiable_entry := fun _ ↦ mdifferentiable_const
      transform := by simp
      translated_growth := fun _ _ ↦ by
        refine ⟨0, ?_⟩
        simpa only [Pi.zero_apply, mul_zero, norm_zero] using
          (Asymptotics.isBigO_zero (fun τ : UpperHalfPlane ↦ Real.exp (0 * τ.im))
            (Filter.atTop.comap UpperHalfPlane.im)) }

public instance : Add (DualWeakForm Φ) where
  add G H :=
    { toFun := G.toFun + H.toFun
      mdifferentiable_entry := fun i ↦ (G.mdifferentiable_entry i).add (H.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        simp only [Pi.add_apply, G.transform, H.transform, Matrix.mulVec_add, smul_add]
      translated_growth := fun g i ↦ by
        obtain ⟨CG, hG⟩ := G.translated_growth g i
        obtain ⟨CH, hH⟩ := H.translated_growth g i
        refine ⟨max CG CH, ?_⟩
        have h :=
          (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left CG CH) hG).of_norm_left.add
            (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right CG CH) hH).of_norm_left
        simpa only [Pi.add_apply, mul_add] using h.norm_left }

@[simp] public theorem zero_toFun : (0 : DualWeakForm Φ).toFun = 0 := rfl
@[simp] public theorem add_toFun (H : DualWeakForm Φ) : (G + H).toFun = G.toFun + H.toFun := rfl

public instance : SMul ℕ (DualWeakForm Φ) where
  smul := nsmulRec

@[simp] public theorem nsmul_toFun (n : ℕ) : (n • G).toFun = n • G.toFun := by
  induction n with
  | zero =>
      change (0 : DualWeakForm Φ).toFun = 0 • G.toFun
      simp only [zero_toFun, zero_nsmul]
  | succ n hn =>
      change (n • G + G).toFun = (n + 1) • G.toFun
      rw [add_toFun, hn, succ_nsmul]

public instance : AddCommMonoid (DualWeakForm Φ) :=
  Function.Injective.addCommMonoid DualWeakForm.toFun
    (fun _ _ h ↦ DualWeakForm.ext h) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ nsmul_toFun _ _)

public instance : SMul ℂ[X] (DualWeakForm Φ) where
  smul P G :=
    { toFun := fun τ ↦ aeval (ModularForm.j τ) P • G.toFun τ
      mdifferentiable_entry := fun i ↦
        (polynomialJ_isWeakForm P).mdifferentiable.mul (G.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        rw [G.transform]
        simp only [ModularForm.j_smul_SL2Z, Matrix.mulVec_smul, smul_smul]
        ring_nf
      translated_growth := fun g i ↦ by
        obtain ⟨CP, hP⟩ := polynomialJ_translated_growth P g
        obtain ⟨CG, hG⟩ := G.translated_growth g i
        refine ⟨CP + CG, ?_⟩
        have h := hP.mul hG
        simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, ← Real.exp_add, add_mul,
          mul_assoc, mul_comm, mul_left_comm] using h }

@[simp] public theorem smul_toFun (P : ℂ[X]) :
    (P • G).toFun = fun τ ↦ aeval (ModularForm.j τ) P • G.toFun τ := rfl

/-- The additive map sending a dual weak form to its underlying vector-valued function on the
upper half-plane. -/
public def toFunAddMonoidHom : DualWeakForm Φ →+ (UpperHalfPlane → CVector d) where
  toFun := DualWeakForm.toFun
  map_zero' := rfl
  map_add' _ _ := rfl

public instance : Module ℂ[X] (DualWeakForm Φ) where
  one_smul G := DualWeakForm.ext <| by funext τ i; simp
  mul_smul P Q G := DualWeakForm.ext <| by funext τ i; simp [map_mul, mul_assoc]
  smul_add P G H := DualWeakForm.ext <| by funext τ i; simp [mul_add]
  smul_zero P := DualWeakForm.ext <| by funext τ i; simp
  add_smul P Q G := DualWeakForm.ext <| by funext τ i; simp [map_add, add_mul]
  zero_smul G := DualWeakForm.ext <| by funext τ i; simp

/-- An actual contragredient weak vector has unique global polynomial coordinates in the dual
frame. -/
public theorem existsUnique_polynomial_coordinates :
    ∃! P : Fin d → ℂ[X],
      G.toFun = dualCombination Φ.toHolomorphicFrame ModularForm.j P := by
  apply Φ.toHolomorphicFrame.existsUnique_polynomial_coordinates_of_isWeakForm G.toFun
  intro i
  simpa only [pairing] using G.pairing_isWeakForm i

/-- Polynomial coordinates parametrize all actual contragredient weak vectors. -/
@[expose] public noncomputable def polynomialCoordinatesEquiv (c : CuspFactorization Φ) :
    (Fin d → ℂ[X]) ≃ DualWeakForm Φ :=
  Equiv.ofBijective (Φ.dualPolynomialWeakForm c) ⟨by
    intro P Q hPQ
    apply _root_.funext
    intro i
    apply ModularForm.aeval_j_injective (RingHom.injective (algebraMap ℂ ℂ))
    funext τ
    have hfun := congrArg DualWeakForm.toFun hPQ
    change dualCombination Φ.toHolomorphicFrame ModularForm.j P =
      dualCombination Φ.toHolomorphicFrame ModularForm.j Q at hfun
    have hpair := congrArg (fun H ↦ ((Φ.toFun τ)ᵀ *ᵥ H τ) i) hfun
    simpa only [HolomorphicFrame.pairing_dualCombination, evalCoordinates] using hpair, by
    intro H
    obtain ⟨P, hP, -⟩ := H.existsUnique_polynomial_coordinates
    exact ⟨P, DualWeakForm.ext hP.symm⟩⟩

@[simp]
public theorem pairing_dualPolynomialWeakForm (c : CuspFactorization Φ)
    (P : Fin d → ℂ[X]) (τ : UpperHalfPlane) :
    (Φ.dualPolynomialWeakForm c P).pairing τ = evalCoordinates ModularForm.j P τ :=
  Φ.toHolomorphicFrame.pairing_dualCombination ModularForm.j P τ

@[simp]
public theorem dualPolynomialWeakForm_add (c : CuspFactorization Φ)
    (P Q : Fin d → ℂ[X]) :
    Φ.dualPolynomialWeakForm c (P + Q) =
      Φ.dualPolynomialWeakForm c P + Φ.dualPolynomialWeakForm c Q := by
  apply DualWeakForm.ext
  funext τ i
  simp [WeakFrame.dualPolynomialWeakForm, dualCombination, evalCoordinates,
    Matrix.mulVec, dotProduct, map_add, mul_add, Finset.sum_add_distrib]

@[simp]
public theorem dualPolynomialWeakForm_smul (c : CuspFactorization Φ)
    (R : ℂ[X]) (P : Fin d → ℂ[X]) :
    Φ.dualPolynomialWeakForm c (R • P) = R • Φ.dualPolynomialWeakForm c P := by
  apply DualWeakForm.ext
  funext τ i
  simp [WeakFrame.dualPolynomialWeakForm, dualCombination, evalCoordinates,
    Matrix.mulVec, dotProduct, map_mul, Finset.mul_sum, mul_left_comm]

/-- Polynomial coordinates as a linear equivalence over `ℂ[X]`. -/
@[expose] public noncomputable def polynomialCoordinatesLinearEquiv (c : CuspFactorization Φ) :
    (Fin d → ℂ[X]) ≃ₗ[ℂ[X]] DualWeakForm Φ :=
  { polynomialCoordinatesEquiv c with
    map_add' := dualPolynomialWeakForm_add c
    map_smul' := dualPolynomialWeakForm_smul c }

@[simp]
public theorem polynomialCoordinatesLinearEquiv_apply (c : CuspFactorization Φ)
    (P : Fin d → ℂ[X]) :
    polynomialCoordinatesLinearEquiv c P = Φ.dualPolynomialWeakForm c P := rfl

/-- The actual contragredient weak-form module is free on the dual-frame columns. -/
public noncomputable def polynomialBasis (c : CuspFactorization Φ) :
    Basis (Fin d) ℂ[X] (DualWeakForm Φ) :=
  (Pi.basisFun ℂ[X] (Fin d)).map (polynomialCoordinatesLinearEquiv c)

public theorem isFree (c : CuspFactorization Φ) : Module.Free ℂ[X] (DualWeakForm Φ) :=
  Module.Free.of_basis (polynomialBasis c)

end DualWeakForm

namespace CovariantWeakForm

variable {d : ℕ} {k : ℤ} {Φ : WeakFrame d k} (F : CovariantWeakForm Φ)

public instance : Zero (CovariantWeakForm Φ) where
  zero :=
    { toFun := 0
      mdifferentiable_entry := fun _ ↦ mdifferentiable_const
      transform := by simp
      translated_growth := fun _ _ ↦ by
        refine ⟨0, ?_⟩
        simpa only [Pi.zero_apply, mul_zero, norm_zero] using
          (Asymptotics.isBigO_zero (fun τ : UpperHalfPlane ↦ Real.exp (0 * τ.im))
            (Filter.atTop.comap UpperHalfPlane.im)) }

public instance : Add (CovariantWeakForm Φ) where
  add F G :=
    { toFun := F.toFun + G.toFun
      mdifferentiable_entry := fun i ↦ (F.mdifferentiable_entry i).add (G.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        simp only [Pi.add_apply, F.transform, G.transform, Matrix.mulVec_add, smul_add]
      translated_growth := fun g i ↦ by
        obtain ⟨CF, hF⟩ := F.translated_growth g i
        obtain ⟨CG, hG⟩ := G.translated_growth g i
        refine ⟨max CF CG, ?_⟩
        have h :=
          (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left CF CG) hF).of_norm_left.add
            (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right CF CG) hG).of_norm_left
        simpa only [Pi.add_apply, mul_add] using h.norm_left }

@[simp] public theorem zero_toFun : (0 : CovariantWeakForm Φ).toFun = 0 := rfl
@[simp] public theorem add_toFun (G : CovariantWeakForm Φ) :
    (F + G).toFun = F.toFun + G.toFun := rfl

public instance : SMul ℕ (CovariantWeakForm Φ) where
  smul := nsmulRec

@[simp] public theorem nsmul_toFun (n : ℕ) : (n • F).toFun = n • F.toFun := by
  induction n with
  | zero =>
      change (0 : CovariantWeakForm Φ).toFun = 0 • F.toFun
      simp only [zero_toFun, zero_nsmul]
  | succ n hn =>
      change (n • F + F).toFun = (n + 1) • F.toFun
      rw [add_toFun, hn, succ_nsmul]

public instance : AddCommMonoid (CovariantWeakForm Φ) :=
  Function.Injective.addCommMonoid CovariantWeakForm.toFun
    (fun _ _ h ↦ CovariantWeakForm.ext h) rfl (fun _ _ ↦ rfl)
      (fun _ _ ↦ nsmul_toFun _ _)

public instance : SMul ℂ[X] (CovariantWeakForm Φ) where
  smul P F :=
    { toFun := fun τ ↦ aeval (ModularForm.j τ) P • F.toFun τ
      mdifferentiable_entry := fun i ↦
        (polynomialJ_isWeakForm P).mdifferentiable.mul (F.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        rw [F.transform]
        simp only [ModularForm.j_smul_SL2Z, Matrix.mulVec_smul, smul_smul]
        ring_nf
      translated_growth := fun g i ↦ by
        obtain ⟨CP, hP⟩ := polynomialJ_translated_growth P g
        obtain ⟨CF, hF⟩ := F.translated_growth g i
        refine ⟨CP + CF, ?_⟩
        have h := hP.mul hF
        simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, ← Real.exp_add, add_mul,
          mul_assoc, mul_comm, mul_left_comm] using h }

@[simp] public theorem smul_toFun (P : ℂ[X]) :
    (P • F).toFun = fun τ ↦ aeval (ModularForm.j τ) P • F.toFun τ := rfl

public instance : Module ℂ[X] (CovariantWeakForm Φ) where
  one_smul F := CovariantWeakForm.ext <| by funext τ i; simp
  mul_smul P Q F := CovariantWeakForm.ext <| by funext τ i; simp [map_mul, mul_assoc]
  smul_add P F G := CovariantWeakForm.ext <| by funext τ i; simp [mul_add]
  smul_zero P := CovariantWeakForm.ext <| by funext τ i; simp
  add_smul P Q F := CovariantWeakForm.ext <| by funext τ i; simp [map_add, add_mul]
  zero_smul F := CovariantWeakForm.ext <| by funext τ i; simp

/-- An actual rho-covariant weak vector has unique global polynomial coordinates in the original
frame. -/
public theorem existsUnique_polynomial_coordinates (c : CuspFactorization Φ) :
    ∃! P : Fin d → ℂ[X],
      F.toFun = covariantCombination Φ.toHolomorphicFrame ModularForm.j P := by
  apply Φ.toHolomorphicFrame.existsUnique_covariant_polynomial_coordinates_of_isWeakForm F.toFun
  intro i
  simpa only [pairing] using F.pairing_isWeakForm c i

/-- Polynomial coordinates parametrize all actual rho-covariant weak vectors. -/
@[expose] public noncomputable def polynomialCoordinatesEquiv (c : CuspFactorization Φ) :
    (Fin d → ℂ[X]) ≃ CovariantWeakForm Φ :=
  Equiv.ofBijective Φ.covariantPolynomialWeakForm ⟨by
    intro P Q hPQ
    apply _root_.funext
    intro i
    apply ModularForm.aeval_j_injective (RingHom.injective (algebraMap ℂ ℂ))
    funext τ
    have hfun := congrArg CovariantWeakForm.toFun hPQ
    have hpair := congrArg
      (fun H ↦ ((Φ.toHolomorphicFrame.dual τ)ᵀ *ᵥ H τ) i) hfun
    simpa only [WeakFrame.covariantPolynomialWeakForm,
      HolomorphicFrame.pairing_covariantCombination, evalCoordinates] using hpair, by
    intro H
    obtain ⟨P, hP, -⟩ := H.existsUnique_polynomial_coordinates c
    exact ⟨P, CovariantWeakForm.ext hP.symm⟩⟩

@[simp]
public theorem pairing_covariantPolynomialWeakForm (P : Fin d → ℂ[X])
    (τ : UpperHalfPlane) :
    (Φ.covariantPolynomialWeakForm P).pairing τ = evalCoordinates ModularForm.j P τ :=
  Φ.toHolomorphicFrame.pairing_covariantCombination ModularForm.j P τ

@[simp]
public theorem covariantPolynomialWeakForm_add (P Q : Fin d → ℂ[X]) :
    Φ.covariantPolynomialWeakForm (P + Q) =
      Φ.covariantPolynomialWeakForm P + Φ.covariantPolynomialWeakForm Q := by
  apply CovariantWeakForm.ext
  funext τ i
  simp [WeakFrame.covariantPolynomialWeakForm, covariantCombination, evalCoordinates,
    Matrix.mulVec, dotProduct, map_add, mul_add, Finset.sum_add_distrib]

@[simp]
public theorem covariantPolynomialWeakForm_smul (R : ℂ[X]) (P : Fin d → ℂ[X]) :
    Φ.covariantPolynomialWeakForm (R • P) = R • Φ.covariantPolynomialWeakForm P := by
  apply CovariantWeakForm.ext
  funext τ i
  simp [WeakFrame.covariantPolynomialWeakForm, covariantCombination, evalCoordinates,
    Matrix.mulVec, dotProduct, map_mul, Finset.mul_sum, mul_left_comm]

/-- Polynomial coordinates as a linear equivalence over `ℂ[X]`. -/
@[expose] public noncomputable def polynomialCoordinatesLinearEquiv (c : CuspFactorization Φ) :
    (Fin d → ℂ[X]) ≃ₗ[ℂ[X]] CovariantWeakForm Φ :=
  { polynomialCoordinatesEquiv c with
    map_add' := covariantPolynomialWeakForm_add
    map_smul' := covariantPolynomialWeakForm_smul }

@[simp]
public theorem polynomialCoordinatesLinearEquiv_apply (c : CuspFactorization Φ)
    (P : Fin d → ℂ[X]) :
    polynomialCoordinatesLinearEquiv c P = Φ.covariantPolynomialWeakForm P := rfl

/-- The actual rho-covariant weak-form module is free on the frame columns. -/
public noncomputable def polynomialBasis (c : CuspFactorization Φ) :
    Basis (Fin d) ℂ[X] (CovariantWeakForm Φ) :=
  (Pi.basisFun ℂ[X] (Fin d)).map (polynomialCoordinatesLinearEquiv c)

public theorem isFree (c : CuspFactorization Φ) : Module.Free ℂ[X] (CovariantWeakForm Φ) :=
  Module.Free.of_basis (polynomialBasis c)

end CovariantWeakForm

/-- The `ℂ[X]`-valued coordinate pairing between the two actual weak-form modules. -/
public noncomputable def polynomialPairing {d : ℕ} {k : ℤ} {Φ : WeakFrame d k}
    (c : CuspFactorization Φ) (F : CovariantWeakForm Φ) (G : DualWeakForm Φ) : ℂ[X] :=
  ∑ i, (CovariantWeakForm.polynomialCoordinatesLinearEquiv c).symm F i *
    (DualWeakForm.polynomialCoordinatesLinearEquiv c).symm G i

/-- The coordinate pairing is bilinear over `ℂ[X]`. -/
public noncomputable def polynomialPairingLinear {d : ℕ} {k : ℤ} {Φ : WeakFrame d k}
    (c : CuspFactorization Φ) :
    CovariantWeakForm Φ →ₗ[ℂ[X]] DualWeakForm Φ →ₗ[ℂ[X]] ℂ[X] :=
  LinearMap.mk₂ ℂ[X] (polynomialPairing c)
    (by
      intro F₁ F₂ G
      simp [polynomialPairing, Finset.sum_add_distrib, add_mul])
    (by
      intro P F G
      simp [polynomialPairing, Finset.mul_sum, mul_assoc])
    (by
      intro F G₁ G₂
      simp [polynomialPairing, Finset.sum_add_distrib, mul_add])
    (by
      intro F P G
      simp only [polynomialPairing, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring)

@[simp]
public theorem polynomialPairing_polynomialWeakForms {d : ℕ} {k : ℤ}
    {Φ : WeakFrame d k} (c : CuspFactorization Φ) (P Q : Fin d → ℂ[X]) :
    polynomialPairing c (Φ.covariantPolynomialWeakForm P)
      (Φ.dualPolynomialWeakForm c Q) = ∑ i, P i * Q i := by
  unfold polynomialPairing
  rw [← CovariantWeakForm.polynomialCoordinatesLinearEquiv_apply c P,
    LinearEquiv.symm_apply_apply,
    ← DualWeakForm.polynomialCoordinatesLinearEquiv_apply c Q,
    LinearEquiv.symm_apply_apply]

/-- The module pairing evaluates to the actual pointwise bilinear pairing of the two weak
vectors on the upper half-plane. -/
public theorem aeval_polynomialPairing_eq_dotProduct {d : ℕ} {k : ℤ}
    {Φ : WeakFrame d k} (c : CuspFactorization Φ)
    (F : CovariantWeakForm Φ) (G : DualWeakForm Φ) (τ : UpperHalfPlane) :
    aeval (ModularForm.j τ) (polynomialPairing c F G) =
      dotProduct (F.toFun τ) (G.toFun τ) := by
  let P := (CovariantWeakForm.polynomialCoordinatesLinearEquiv c).symm F
  let Q := (DualWeakForm.polynomialCoordinatesLinearEquiv c).symm G
  have hF : Φ.covariantPolynomialWeakForm P = F :=
    (CovariantWeakForm.polynomialCoordinatesLinearEquiv c).apply_symm_apply F
  have hG : Φ.dualPolynomialWeakForm c Q = G :=
    (DualWeakForm.polynomialCoordinatesLinearEquiv c).apply_symm_apply G
  rw [← hF, ← hG, polynomialPairing_polynomialWeakForms]
  rw [map_sum]
  simp only [map_mul, WeakFrame.covariantPolynomialWeakForm,
    WeakFrame.dualPolynomialWeakForm, covariantCombination, dualCombination]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
  rw [show (Φ.toFun τ)ᵀ *ᵥ
      (Φ.toHolomorphicFrame.dual τ *ᵥ evalCoordinates ModularForm.j Q τ) =
      evalCoordinates ModularForm.j Q τ by
    calc
      _ = ((Φ.toFun τ)ᵀ * Φ.toHolomorphicFrame.dual τ) *ᵥ
          evalCoordinates ModularForm.j Q τ :=
            Matrix.mulVec_mulVec (evalCoordinates ModularForm.j Q τ)
              (Φ.toFun τ)ᵀ (Φ.toHolomorphicFrame.dual τ)
      _ = _ := by rw [Φ.toHolomorphicFrame.transpose_mul_dual, Matrix.one_mulVec]]
  simp [dotProduct, evalCoordinates, mul_comm]

/-- The coordinate pairing is nondegenerate on the covariant side. -/
public theorem polynomialPairing_nondegenerate_left {d : ℕ} {k : ℤ}
    {Φ : WeakFrame d k} (c : CuspFactorization Φ) (F : CovariantWeakForm Φ)
    (hF : ∀ G, polynomialPairing c F G = 0) : F = 0 := by
  apply (CovariantWeakForm.polynomialCoordinatesLinearEquiv c).symm.injective
  rw [LinearEquiv.map_zero]
  funext i
  have h := hF ((DualWeakForm.polynomialCoordinatesLinearEquiv c) (Pi.single i 1))
  simp only [polynomialPairing] at h
  rw [LinearEquiv.symm_apply_apply] at h
  simpa [Pi.single_apply] using h

/-- The coordinate pairing is nondegenerate on the contragredient side. -/
public theorem polynomialPairing_nondegenerate_right {d : ℕ} {k : ℤ}
    {Φ : WeakFrame d k} (c : CuspFactorization Φ) (G : DualWeakForm Φ)
    (hG : ∀ F, polynomialPairing c F G = 0) : G = 0 := by
  apply (DualWeakForm.polynomialCoordinatesLinearEquiv c).symm.injective
  rw [LinearEquiv.map_zero]
  funext i
  have h := hG ((CovariantWeakForm.polynomialCoordinatesLinearEquiv c) (Pi.single i 1))
  simp only [polynomialPairing] at h
  rw [LinearEquiv.symm_apply_apply] at h
  simpa [Pi.single_apply] using h

end TauCeti.Terry
