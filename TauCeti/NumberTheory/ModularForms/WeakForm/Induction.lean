/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.RepresentationTheory.Coset
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# Inducing scalar weak forms to the right-coset representation

This file realizes a scalar weak form on an arbitrary subgroup as an actual vector-valued
function on its right-coset space. Evaluation at the identity coset recovers the scalar function
by `scalarWeakInduce_base`, and scalar induction is a complex-linear equivalence onto the
covariant vector functions whose coordinates are weak forms on the normal core.

For finite-index subgroups, the right-coset representation has finite image. Consequently every
operator in the image has finite order and is semisimple over `ℂ`. Boundedness and vanishing at
all cusps are transported using Mathlib's `OnePoint.IsBoundedAt` and `OnePoint.IsZeroAt`, and the
Laurent expansions of all coordinates have a common principal-part cutoff.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, Definition 7.3.1 and Remark 7.3.2.
* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, 2014, §2.
-/

public section

open UpperHalfPlane ModularForm Filter Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups Pointwise

namespace TauCeti

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ}

/-- Slashing an invariant function by the normalized representative is independent of all
choices. -/
theorem slash_rightCosetRep_eq_of_mk_eq {f : ℍ → ℂ} (hf : ∀ γ ∈ Γ, f ∣[k] γ = f)
    {g : SL(2, ℤ)} {x : Γ.RightCosetSpace} (hg : Quotient.mk'' g = x) :
    f ∣[k] Γ.rightCosetRep x = f ∣[k] g := by
  apply SlashAction.slash_eq_of_rightCoset_eq k hf
  apply (rightCoset_eq_iff Γ).mpr
  rw [← QuotientGroup.rightRel_apply]
  exact Quotient.exact ((Γ.mk_rightCosetRep x).trans hg.symm)

/-- The `x`-coordinate is the weight-`k` slash of `f` by its normalized representative.
For slash-invariant `f` under `Γ`, it is independent of the representative chosen for `x`. -/
public noncomputable def scalarWeakInduce (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) :
    ℍ → Γ.RightCosetSpace → ℂ :=
  fun τ x ↦ (f ∣[k] Γ.rightCosetRep x) τ

@[simp] theorem scalarWeakInduce_apply (f : ℍ → ℂ) (τ : ℍ)
    (x : Γ.RightCosetSpace) :
    scalarWeakInduce Γ k f τ x = (f ∣[k] Γ.rightCosetRep x) τ := by
  simp [scalarWeakInduce]

/-- An induced coordinate is the slash by its normalized right-coset representative. -/
theorem scalarWeakInduce_coord (f : ℍ → ℂ) (x : Γ.RightCosetSpace) :
    (fun τ ↦ scalarWeakInduce Γ k f τ x) = f ∣[k] Γ.rightCosetRep x := by
  funext τ
  exact scalarWeakInduce_apply f τ x

/-- Evaluation at the distinguished coordinate recovers the original scalar function. -/
theorem scalarWeakInduce_base (f : ℍ → ℂ) (τ : ℍ) :
    scalarWeakInduce Γ k f τ (Γ.rightCosetBase) = f τ := by
  simp [scalarWeakInduce]

/-- Scalar induction is injective on all functions `ℍ → ℂ`. -/
theorem scalarWeakInduce_injective :
    Function.Injective (scalarWeakInduce Γ k : (ℍ → ℂ) → ℍ → Γ.RightCosetSpace → ℂ) := by
  intro f g h
  funext τ
  have := congrFun (congrFun h τ) (Γ.rightCosetBase)
  simpa using this

/-- Covariance for an actual function with values in the right-coset representation. -/
public def ScalarWeakCovariant (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (F : ℍ → Γ.RightCosetSpace → ℂ) : Prop :=
  ∀ g x, (fun τ ↦ F τ x) ∣[k] g =
    fun τ ↦ F τ (Γ.rightCosetPerm g x)

/-- Coordinate covariance is precisely covariance by the linearized right-coset representation. -/
theorem scalarWeakCovariant_iff_representation {F : ℍ → Γ.RightCosetSpace → ℂ} :
    ScalarWeakCovariant Γ k F ↔
      ∀ g x, (fun τ ↦ F τ x) ∣[k] g =
        fun τ ↦ Γ.rightCosetRepresentation (R := ℂ) g (F τ) x := by
  simp only [ScalarWeakCovariant, Subgroup.rightCosetRepresentation_apply]

/-- The induced function has the required right-coset covariance. -/
theorem scalarWeakCovariant_scalarWeakInduce {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, f ∣[k] γ = f) :
    ScalarWeakCovariant Γ k (scalarWeakInduce Γ k f) := by
  intro g x
  calc
    (fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g =
        f ∣[k] (Γ.rightCosetRep x * g) := by
      rw [scalarWeakInduce_coord, SlashAction.slash_mul]
    _ = f ∣[k] Γ.rightCosetRep (Γ.rightCosetPerm g x) := by
      symm
      apply slash_rightCosetRep_eq_of_mk_eq hf
      calc
        Quotient.mk'' (Γ.rightCosetRep x * g) =
            Γ.rightCosetPerm g (Quotient.mk'' (Γ.rightCosetRep x)) :=
          (Γ.rightCosetPerm_mk g _).symm
        _ = Γ.rightCosetPerm g x := congrArg _ (Γ.mk_rightCosetRep x)
    _ = fun τ ↦ scalarWeakInduce Γ k f τ (Γ.rightCosetPerm g x) := rfl

/-- Every induced coordinate is a native weak form on the normal core. -/
theorem isWeakForm_scalarWeakInduce_coord {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (x : Γ.RightCosetSpace) :
    IsWeakForm Γ.normalCore k (fun τ ↦ scalarWeakInduce Γ k f τ x) := by
  rw [scalarWeakInduce_coord]
  apply (hf.slash _).mono
  have h := smul_mono_right
    (ConjAct.toConjAct (Γ.rightCosetRep x)⁻¹) Γ.normalCore_le
  rwa [Subgroup.Normal.conjAct Γ.normalCore_normal] at h

/-- Native scalar weak forms, as a complex subspace of actual functions. -/
public def scalarWeakFormSubmodule (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsWeakForm Γ k f}
  zero_mem' := isWeakForm_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp] theorem mem_scalarWeakFormSubmodule {f : ℍ → ℂ} :
    f ∈ scalarWeakFormSubmodule Γ k ↔ IsWeakForm Γ k f := Iff.rfl

/-- Actual covariant vector functions whose coordinates are native weak forms on the normal core. -/
public def scalarWeakVectorSubmodule (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    Submodule ℂ (ℍ → Γ.RightCosetSpace → ℂ) where
  carrier := {F | ScalarWeakCovariant Γ k F ∧
    ∀ x, IsWeakForm Γ.normalCore k (fun τ ↦ F τ x)}
  zero_mem' := ⟨fun g _x ↦ by
    -- The coordinate of the zero vector function is the zero scalar function.
    exact SlashAction.zero_slash k g,
    fun _ ↦ isWeakForm_zero⟩
  add_mem' := by
    intro F G hF hG
    refine ⟨fun g x ↦ ?_, fun x ↦ (hF.2 x).add (hG.2 x)⟩
    -- Addition in the ambient function space is pointwise in both arguments.
    change ((fun τ ↦ F τ x) + (fun τ ↦ G τ x)) ∣[k] g = _
    rw [SlashAction.add_slash, hF.1 g x, hG.1 g x]
    rfl
  smul_mem' := by
    intro c F hF
    refine ⟨fun g x ↦ ?_, fun x ↦ (hF.2 x).smul c⟩
    -- Scalar multiplication in the ambient function space is pointwise in both arguments.
    change (c • (fun τ ↦ F τ x)) ∣[k] g = _
    rw [SL_smul_slash, hF.1 g x]
    rfl

@[simp] theorem mem_scalarWeakVectorSubmodule {F : ℍ → Γ.RightCosetSpace → ℂ} :
    F ∈ scalarWeakVectorSubmodule Γ k ↔
      ScalarWeakCovariant Γ k F ∧
        ∀ x, IsWeakForm Γ.normalCore k (fun τ ↦ F τ x) := Iff.rfl

/-- Scalar induction as a complex-linear map into actual covariant vector functions. -/
public noncomputable def scalarWeakInductionLinear :
    scalarWeakFormSubmodule Γ k →ₗ[ℂ] scalarWeakVectorSubmodule Γ k where
  toFun f := ⟨scalarWeakInduce Γ k f.val,
    ⟨scalarWeakCovariant_scalarWeakInduce f.property.slash_eq,
      isWeakForm_scalarWeakInduce_coord f.property⟩⟩
  map_add' f g := by
    ext τ x
    simp [scalarWeakInduce, SlashAction.add_slash]
  map_smul' c f := by
    ext τ x
    simp [scalarWeakInduce, SL_smul_slash]

@[simp] theorem scalarWeakInductionLinear_apply
    (f : scalarWeakFormSubmodule Γ k) :
    (scalarWeakInductionLinear f).val = scalarWeakInduce Γ k f.val := by
  simp [scalarWeakInductionLinear]

/-- Evaluation at the identity coordinate recovers a native scalar weak form. -/
public def scalarWeakBaseEvaluation :
    scalarWeakVectorSubmodule Γ k →ₗ[ℂ] scalarWeakFormSubmodule Γ k where
  toFun F := ⟨fun τ ↦ F.val τ (Γ.rightCosetBase), by
    have hF := mem_scalarWeakVectorSubmodule.mp F.property
    exact (hF.2 (Γ.rightCosetBase)).of_slash_eq fun g hg ↦ by
      rw [hF.1 g (Γ.rightCosetBase),
        Γ.rightCosetPerm_rightCosetBase_of_mem hg]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem scalarWeakBaseEvaluation_apply
    (F : scalarWeakVectorSubmodule Γ k) :
    (scalarWeakBaseEvaluation F).val = fun τ ↦ F.val τ (Γ.rightCosetBase) := by
  simp [scalarWeakBaseEvaluation]

/-- Evaluating an induced scalar weak form at the distinguished coordinate recovers it. -/
theorem scalarWeakBaseEvaluation_inductionLinear
    (f : scalarWeakFormSubmodule Γ k) :
    scalarWeakBaseEvaluation (scalarWeakInductionLinear f) = f := by
  ext τ
  rw [scalarWeakBaseEvaluation_apply, scalarWeakInductionLinear_apply]
  exact scalarWeakInduce_base f.val τ

/-- Inducing the distinguished coordinate of a covariant vector weak form recovers the vector
weak form. -/
theorem scalarWeakInductionLinear_baseEvaluation
    (F : scalarWeakVectorSubmodule Γ k) :
    scalarWeakInductionLinear (scalarWeakBaseEvaluation F) = F := by
  ext τ x
  have hF := mem_scalarWeakVectorSubmodule.mp F.property
  have h := congrFun (hF.1 (Γ.rightCosetRep x)
    (Γ.rightCosetBase)) τ
  rw [Subgroup.rightCosetPerm_rightCosetRep_rightCosetBase] at h
  rw [scalarWeakInductionLinear_apply, scalarWeakInduce_apply,
    scalarWeakBaseEvaluation_apply]
  exact h

/-- Scalar induction and identity-coordinate evaluation are mutually inverse. -/
public noncomputable def scalarWeakInductionEquiv :
    scalarWeakFormSubmodule Γ k ≃ₗ[ℂ] scalarWeakVectorSubmodule Γ k :=
  LinearEquiv.ofLinearMap scalarWeakInductionLinear scalarWeakBaseEvaluation
    (LinearMap.ext scalarWeakInductionLinear_baseEvaluation)
    (LinearMap.ext scalarWeakBaseEvaluation_inductionLinear)

@[simp] theorem scalarWeakInductionEquiv_apply
    (f : scalarWeakFormSubmodule Γ k) :
    (scalarWeakInductionEquiv f).val = scalarWeakInduce Γ k f.val := by
  simp [scalarWeakInductionEquiv]

@[simp] theorem scalarWeakInductionEquiv_symm_apply
    (F : scalarWeakVectorSubmodule Γ k) :
    ((scalarWeakInductionEquiv (Γ := Γ) (k := k)).symm F).val =
      fun τ ↦ F.val τ Γ.rightCosetBase := by
  simp [scalarWeakInductionEquiv]

/-- If `-1` lies in `Γ`, the central element acts trivially on all coset coordinates. -/
theorem rightCosetRepresentation_neg_one (hneg : (-1 : SL(2, ℤ)) ∈ Γ) :
    Γ.rightCosetRepresentation (R := ℂ) (-1) = 1 :=
  Γ.rightCosetRepresentation_eq_one_of_mem_center (by simp [Subgroup.mem_center_iff]) hneg

/-- The `n`-th coefficient of the Laurent `q`-expansion at `i∞`, in the parameter
`q = exp (2πiτ / Γ.strictLevel)`, of the `x`-coordinate induced from `f`. -/
public noncomputable def scalarWeakInducedCoeff (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (f : ℍ → ℂ) (x : Γ.RightCosetSpace) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion Γ.strictLevel
    (f ∣[k] Γ.rightCosetRep x)).coeff n

theorem scalarWeakInducedCoeff_def (f : ℍ → ℂ) (x : Γ.RightCosetSpace) (n : ℤ) :
    scalarWeakInducedCoeff Γ k f x n =
      (UpperHalfPlane.laurentQExpansion Γ.strictLevel
        (f ∣[k] Γ.rightCosetRep x)).coeff n := by
  simp [scalarWeakInducedCoeff]

/-- The distinguished coordinate of the induced function is the input function. -/
theorem scalarWeakInduce_base_coord (f : ℍ → ℂ) :
    (fun τ ↦ scalarWeakInduce Γ k f τ Γ.rightCosetBase) = f :=
  funext (scalarWeakInduce_base f)

/-- Coordinatewise boundedness at all cusps is equivalent to scalar boundedness at all cusps. -/
theorem forall_isBoundedAt_scalarWeakInduce_iff {f : ℍ → ℂ} :
    (∀ (x : Γ.RightCosetSpace) (c : OnePoint ℝ), IsCusp c 𝒮ℒ →
      c.IsBoundedAt (fun τ ↦ scalarWeakInduce Γ k f τ x) k) ↔
        ∀ (c : OnePoint ℝ), IsCusp c 𝒮ℒ → c.IsBoundedAt f k := by
  constructor
  · intro h c hc
    simpa only [scalarWeakInduce_base_coord] using h Γ.rightCosetBase c hc
  · intro h x c hc
    rw [scalarWeakInduce_coord, ModularForm.SL_slash]
    exact OnePoint.IsBoundedAt.smul_iff.mp
      (h _ (hc.smul_of_mem ⟨_, rfl⟩))

/-- Coordinatewise vanishing at all cusps is equivalent to scalar vanishing at all cusps. -/
theorem forall_isZeroAt_scalarWeakInduce_iff {f : ℍ → ℂ} :
    (∀ (x : Γ.RightCosetSpace) (c : OnePoint ℝ), IsCusp c 𝒮ℒ →
      c.IsZeroAt (fun τ ↦ scalarWeakInduce Γ k f τ x) k) ↔
        ∀ (c : OnePoint ℝ), IsCusp c 𝒮ℒ → c.IsZeroAt f k := by
  constructor
  · intro h c hc
    simpa only [scalarWeakInduce_base_coord] using h Γ.rightCosetBase c hc
  · intro h x c hc
    rw [scalarWeakInduce_coord, ModularForm.SL_slash]
    exact OnePoint.IsZeroAt.smul_iff.mp
      (h _ (hc.smul_of_mem ⟨_, rfl⟩))

/-- One exponential rate controls every coordinate and every slash of the induced function. -/
theorem exists_forall_isBigO_exp_scalarWeakInduce [Γ.FiniteIndex] {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) : ∃ C : ℝ,
      ∀ (x : Γ.RightCosetSpace) (g : SL(2, ℤ)),
      ((fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g) =O[atImInfty]
        fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ := hf.exists_forall_isBigO_exp
  refine ⟨C, fun x g ↦ ?_⟩
  rw [scalarWeakInduce_coord, ← SlashAction.slash_mul]
  exact hC _

/-- Finitely many coordinates admit one common Laurent principal-part cutoff. -/
theorem exists_scalarWeakInducedCoeff_eq_zero_of_lt_neg [Γ.FiniteIndex] (f : ℍ → ℂ) :
    ∃ N : ℕ, ∀ x n, n < -(N : ℤ) →
      scalarWeakInducedCoeff Γ k f x n = 0 := by
  classical
  let _ := Γ.fintypeQuotientOfFiniteIndex
  let : Fintype (Γ.RightCosetSpace) := QuotientGroup.fintypeQuotientRightRel
  choose N hN using fun x : Γ.RightCosetSpace ↦
    UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction
      Γ.strictLevel (f ∣[k] Γ.rightCosetRep x)
  let M := Finset.univ.sup N
  refine ⟨M, fun x n hn ↦ ?_⟩
  apply UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg
    (k := M) (f := f ∣[k] Γ.rightCosetRep x)
  · have hx : N x ≤ M := Finset.le_sup (Finset.mem_univ x)
    have hx' : (N x : ℤ) ≤ (M : ℤ) := by exact_mod_cast hx
    exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg hx')) (hN x)
  · exact hn

/-- Every operator in the finite-image scalar right-coset representation is semisimple. -/
theorem isSemisimple_rightCosetRepresentation [Γ.FiniteIndex] (g : SL(2, ℤ)) :
    Module.End.IsSemisimple (Γ.rightCosetRepresentation (R := ℂ) g) :=
  Γ.isSemisimple_rightCosetRepresentation g
    (Nat.cast_ne_zero.mpr (Γ.isOfFinOrder_rightCosetRepresentation (R := ℂ) g).orderOf_pos.ne')

/-- Translation raised to the strict level acts as the identity. -/
theorem rightCosetRepresentation_T_pow_strictLevel_eq_one :
    (Γ.rightCosetRepresentation (R := ℂ) ModularGroup.T) ^ Γ.strictLevel = 1 := by
  rw [← map_pow]
  apply MonoidHom.mem_ker.mp
  rw [Subgroup.ker_rightCosetRepresentation]
  exact Subgroup.strictLevel_dvd_iff_T_pow_mem_normalCore.mp dvd_rfl

end TauCeti
