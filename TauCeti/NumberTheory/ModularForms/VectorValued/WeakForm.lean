/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Vector-valued weak modular forms

A vector-valued weak form has holomorphic components on the upper half-plane, transforms
under the full modular group and has at most exponential growth after slashing at every cusp.
Polynomials act by pointwise multiplication after evaluating at the modular invariant `j`.
-/

public noncomputable section

open Complex Matrix Polynomial
open scoped Manifold MatrixGroups ModularForm Topology UpperHalfPlane

namespace TauCeti

/-- A vector-valued weak form of weight `w` for the matrix action `σ`: a function with holomorphic
components satisfying `F (γ • τ) = (cτ + d)ʷ σ(γ) F(τ)`, every component of which grows at most
exponentially at every cusp. -/
@[ext]
structure VectorWeakForm (ι : Type*) [Fintype ι] (w : ℤ) (σ : SL(2, ℤ) → Matrix ι ι ℂ) where
  /-- The vector-valued function. -/
  toFun : ℍ → ι → ℂ
  /-- Every component is holomorphic on the upper half-plane. -/
  mdifferentiable_entry : ∀ i, MDiff fun τ ↦ toFun τ i
  /-- The weight-`w` transformation law for the matrix action `σ`. -/
  transform : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    toFun (γ • τ) = UpperHalfPlane.denom γ τ ^ w • (σ γ *ᵥ toFun τ)
  /-- Every component grows at most exponentially at every cusp. -/
  exists_isBigO_exp : ∀ (i : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
    ((fun τ ↦ toFun τ i) ∣[w] g) =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (C * τ.im)

/-- Every component of a vector-valued weak form is a weak form for the trivial group. -/
theorem VectorWeakForm.isWeakForm_bot {ι : Type*} [Fintype ι] {w : ℤ}
    {σ : SL(2, ℤ) → Matrix ι ι ℂ}
    (F : VectorWeakForm ι w σ) (i : ι) : IsWeakForm ⊥ w fun τ ↦ F.toFun τ i :=
  ⟨F.mdifferentiable_entry i, fun g hg ↦ by rw [Subgroup.mem_bot.mp hg, SlashAction.slash_one],
    F.exists_isBigO_exp i⟩

namespace VectorWeakForm

variable {ι : Type*} [Fintype ι] {w : ℤ} {σ : SL(2, ℤ) → Matrix ι ι ℂ}
  (F : VectorWeakForm ι w σ)

instance : Zero (VectorWeakForm ι w σ) where
  zero :=
    { toFun := 0
      mdifferentiable_entry := fun _ ↦ mdifferentiable_const
      transform := by simp
      exists_isBigO_exp := fun _ ↦ (isWeakForm_zero (Γ := ⊥)).exists_isBigO_exp }

instance : Add (VectorWeakForm ι w σ) where
  add F G :=
    { toFun := F.toFun + G.toFun
      mdifferentiable_entry := fun i ↦ (F.mdifferentiable_entry i).add (G.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        simp only [Pi.add_apply, F.transform, G.transform, mulVec_add, smul_add]
      exists_isBigO_exp := fun i ↦
        ((F.isWeakForm_bot i).add (G.isWeakForm_bot i)).exists_isBigO_exp }

@[simp] theorem zero_toFun : (0 : VectorWeakForm ι w σ).toFun = 0 := rfl

@[simp] theorem add_toFun (G : VectorWeakForm ι w σ) : (F + G).toFun = F.toFun + G.toFun := rfl

instance : Neg (VectorWeakForm ι w σ) where
  neg F :=
    { toFun := -F.toFun
      mdifferentiable_entry := fun i ↦ (F.mdifferentiable_entry i).neg
      transform := fun γ τ ↦ by
        simpa only [Pi.neg_apply, mulVec_neg, smul_neg] using
          congrArg Neg.neg (F.transform γ τ)
      exists_isBigO_exp := fun i ↦ (F.isWeakForm_bot i).neg.exists_isBigO_exp }

instance : Sub (VectorWeakForm ι w σ) := ⟨fun F G ↦ F + -G⟩

@[simp] theorem neg_toFun : (-F).toFun = -F.toFun := rfl

@[simp] theorem sub_toFun (G : VectorWeakForm ι w σ) :
    (F - G).toFun = F.toFun - G.toFun := by
  -- Subtraction was defined as addition of the negative form.
  change (F + -G).toFun = F.toFun - G.toFun
  rw [add_toFun, neg_toFun, sub_eq_add_neg]

instance : SMul ℕ (VectorWeakForm ι w σ) where
  smul := nsmulRec

@[simp] theorem nsmul_toFun (n : ℕ) : (n • F).toFun = n • F.toFun := by
  induction n with
  | zero =>
      -- The recursive natural action unfolds to zero in this branch.
      change (0 : VectorWeakForm ι w σ).toFun = 0 • F.toFun
      simp only [zero_toFun, zero_nsmul]
  | succ n hn =>
      -- The recursive successor is addition of one more copy of `F`.
      change (n • F + F).toFun = (n + 1) • F.toFun
      rw [add_toFun, hn, succ_nsmul]

instance : SMul ℤ (VectorWeakForm ι w σ) where
  smul := zsmulRec

@[simp] theorem zsmul_toFun (n : ℤ) : (n • F).toFun = n • F.toFun := by
  cases n with
  | ofNat n =>
      -- The nonnegative branch of `zsmulRec` is the natural action on both sides.
      rw [Int.ofNat_eq_natCast, natCast_zsmul F.toFun]
      change (n • F).toFun = n • F.toFun
      exact nsmul_toFun F n
  | negSucc n =>
      -- The negative branch of `zsmulRec` negates the successor natural action.
      rw [negSucc_zsmul F.toFun]
      change (-((n + 1) • F)).toFun = -((n + 1) • F.toFun)
      rw [neg_toFun, nsmul_toFun]

instance : AddCommGroup (VectorWeakForm ι w σ) :=
  Function.Injective.addCommGroup VectorWeakForm.toFun (fun _ _ ↦ VectorWeakForm.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ sub_toFun _ _)
    (fun _ _ ↦ nsmul_toFun _ _) (fun _ _ ↦ zsmul_toFun _ _)

/-- Evaluating a polynomial at `j` is a scalar weak form of weight zero for the full group. -/
theorem isWeakForm_aeval_j (P : ℂ[X]) :
    IsWeakForm ⊤ 0 fun τ : ℍ ↦ aeval (ModularForm.j τ) P := by
  have hslash (g : SL(2, ℤ)) :
      (fun τ : ℍ ↦ aeval (ModularForm.j τ) P) ∣[(0 : ℤ)] g =
        fun τ ↦ aeval (ModularForm.j τ) P := by
    rw [ModularForm.SL_slash_zero]
    funext τ
    simp only [ModularForm.j_smul_SL2Z]
  refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨Polynomial.mdifferentiable_aeval_j P, fun g _ ↦ hslash g, fun g ↦
      ⟨1, one_pos, ?_, ?_⟩⟩
  · rw [hslash, Nat.cast_one]
    intro z
    exact congrArg (fun w ↦ aeval w P) (ModularForm.periodic_j_comp_ofComplex z)
  · rw [hslash, Nat.cast_one]
    exact Polynomial.meromorphicAt_cuspFunction_aeval_j P

/-- Polynomials act by pointwise multiplication after evaluation at `j`. -/
instance : SMul ℂ[X] (VectorWeakForm ι w σ) where
  smul P F :=
    { toFun := fun τ ↦ aeval (ModularForm.j τ) P • F.toFun τ
      mdifferentiable_entry := fun i ↦
        (Polynomial.mdifferentiable_aeval_j P).mul (F.mdifferentiable_entry i)
      transform := fun γ τ ↦ by
        rw [F.transform, ModularForm.j_smul_SL2Z, mulVec_smul, smul_comm]
      exists_isBigO_exp := fun i ↦ by
        simpa only [zero_add, Pi.mul_def, Pi.smul_apply, smul_eq_mul] using
          (((isWeakForm_aeval_j P).mono bot_le).mul (F.isWeakForm_bot i)).exists_isBigO_exp }

@[simp] theorem smul_toFun (P : ℂ[X]) :
    (P • F).toFun = fun τ ↦ aeval (ModularForm.j τ) P • F.toFun τ := rfl

/-- The polynomial module structure with `X` acting as multiplication by `j`. -/
instance : Module ℂ[X] (VectorWeakForm ι w σ) where
  one_smul F := VectorWeakForm.ext <| by funext τ i; simp
  mul_smul P Q F := VectorWeakForm.ext <| by funext τ i; simp [map_mul, mul_assoc]
  smul_add P F G := VectorWeakForm.ext <| by funext τ i; simp [mul_add]
  smul_zero P := VectorWeakForm.ext <| by funext τ i; simp
  add_smul P Q F := VectorWeakForm.ext <| by funext τ i; simp [map_add, add_mul]
  zero_smul F := VectorWeakForm.ext <| by funext τ i; simp

/-- Complex scalar multiplication of vector-valued weak forms. -/
instance : SMul ℂ (VectorWeakForm ι w σ) where
  smul c F := Polynomial.C c • F

/-- Complex scalars act through constant polynomials. -/
theorem complex_smul_def (c : ℂ) : c • F = Polynomial.C c • F := rfl

@[simp] theorem C_smul (c : ℂ) : Polynomial.C c • F = c • F := rfl

@[simp] theorem complex_smul_toFun (c : ℂ) : (c • F).toFun = c • F.toFun := by
  rw [complex_smul_def, smul_toFun]
  simp only [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_def]


instance : Module ℂ (VectorWeakForm ι w σ) :=
  Module.compHom (VectorWeakForm ι w σ) (Polynomial.C : ℂ →+* Polynomial ℂ)

instance : IsScalarTower ℂ ℂ[X] (VectorWeakForm ι w σ) where
  smul_assoc c P F := by
    rw [complex_smul_def, ← mul_smul, Polynomial.smul_eq_C_mul]

/-- Taking the underlying function preserves finite sums of weak forms. -/
@[simp] theorem sum_toFun {α : Type*} (s : Finset α) (G : α → VectorWeakForm ι w σ) :
    (∑ a ∈ s, G a).toFun = ∑ a ∈ s, (G a).toFun := by
  let φ : VectorWeakForm ι w σ →+ (ℍ → ι → ℂ) :=
    { toFun := VectorWeakForm.toFun
      map_zero' := zero_toFun
      map_add' := fun _ _ ↦ add_toFun _ _ }
  exact map_sum φ G s

end VectorWeakForm

end TauCeti
