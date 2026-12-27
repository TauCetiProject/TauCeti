/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import TauCeti.RepresentationTheory.RightCoset
import Mathlib.Data.Fintype.Order

/-!
# Inducing scalar weak forms to the right-coset representation

This file realizes a scalar weak form on an arbitrary subgroup as an actual vector-valued
function on its right-coset space. Evaluation at the identity coset recovers the scalar function
by `scalarWeakInduce_base`, and scalar induction is a complex-linear equivalence onto the
covariant vector functions whose coordinates are weak forms on the normal core.

Boundedness and vanishing at all cusps are transported using Mathlib's `OnePoint.IsBoundedAt`
and `OnePoint.IsZeroAt`. For finite-index subgroups, all induced coordinates share an
exponential growth rate under every slash and a Laurent principal-part cutoff.
See `TauCeti.RepresentationTheory.RightCoset` for finite image, finite operator order and
semisimplicity of the right-coset representation.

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
theorem slash_rightCosetRep_eq_of_mk_eq {β G A : Type*} [Group G] [AddMonoid A]
    [SlashAction β G A] {Γ : Subgroup G} {k : β} {f : A} (hf : ∀ γ ∈ Γ, f ∣[k] γ = f)
    {g : G} {x : Γ.RightCosetSpace} (hg : Quotient.mk'' g = x) :
    f ∣[k] Γ.rightCosetRep x = f ∣[k] g := by
  apply SlashAction.slash_eq_of_rightCoset_eq k hf
  apply (rightCoset_eq_iff Γ).mpr
  rw [← QuotientGroup.rightRel_apply]
  exact Quotient.exact ((Γ.mk_rightCosetRep x).trans hg.symm)

/-- The `x`-coordinate is the weight-`k` slash of `f` by its normalized representative.
For slash-invariant `f` under `Γ`, it is independent of the representative chosen for `x`. -/
public noncomputable def _root_.Subgroup.scalarWeakInduce (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (f : ℍ → ℂ) : ℍ → Γ.RightCosetSpace → ℂ :=
  fun τ x ↦ (f ∣[k] Γ.rightCosetRep x) τ

@[simp] theorem scalarWeakInduce_apply (f : ℍ → ℂ) (τ : ℍ)
    (x : Γ.RightCosetSpace) :
    Γ.scalarWeakInduce k f τ x = (f ∣[k] Γ.rightCosetRep x) τ := by
  simp [Subgroup.scalarWeakInduce]

/-- An induced coordinate is the slash by its normalized right-coset representative. -/
theorem scalarWeakInduce_coord (f : ℍ → ℂ) (x : Γ.RightCosetSpace) :
    (fun τ ↦ Γ.scalarWeakInduce k f τ x) = f ∣[k] Γ.rightCosetRep x := by
  funext τ
  exact scalarWeakInduce_apply f τ x

/-- Evaluation at the distinguished coordinate recovers the original scalar function. -/
theorem scalarWeakInduce_base (f : ℍ → ℂ) (τ : ℍ) :
    Γ.scalarWeakInduce k f τ (Γ.rightCosetBase) = f τ := by
  simp [Subgroup.scalarWeakInduce]

/-- Scalar induction is injective on all functions `ℍ → ℂ`. -/
theorem scalarWeakInduce_injective :
    Function.Injective (Γ.scalarWeakInduce k : (ℍ → ℂ) → ℍ → Γ.RightCosetSpace → ℂ) := by
  intro f g h
  funext τ
  have := congrFun (congrFun h τ) (Γ.rightCosetBase)
  simpa using this

/-- Covariance for an actual function with values in the right-coset representation. -/
public def _root_.Subgroup.ScalarWeakCovariant (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (F : ℍ → Γ.RightCosetSpace → ℂ) : Prop :=
  ∀ g x, (fun τ ↦ F τ x) ∣[k] g =
    fun τ ↦ F τ (Γ.rightCosetPerm g x)

/-- Coordinate covariance is precisely covariance by the linearized right-coset representation. -/
theorem scalarWeakCovariant_iff_representation {F : ℍ → Γ.RightCosetSpace → ℂ} :
    Γ.ScalarWeakCovariant k F ↔
      ∀ g x, (fun τ ↦ F τ x) ∣[k] g =
        fun τ ↦ Γ.rightCosetRepresentation (R := ℂ) g (F τ) x := by
  simp only [Subgroup.ScalarWeakCovariant, Subgroup.rightCosetRepresentation_apply]

/-- The induced function has the required right-coset covariance. -/
theorem scalarWeakCovariant_scalarWeakInduce {f : ℍ → ℂ}
    (hf : ∀ γ ∈ Γ, f ∣[k] γ = f) :
    Γ.ScalarWeakCovariant k (Γ.scalarWeakInduce k f) := by
  intro g x
  calc
    (fun τ ↦ Γ.scalarWeakInduce k f τ x) ∣[k] g =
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
    _ = fun τ ↦ Γ.scalarWeakInduce k f τ (Γ.rightCosetPerm g x) :=
      (scalarWeakInduce_coord f (Γ.rightCosetPerm g x)).symm

/-- Every induced coordinate is a native weak form on the normal core. -/
theorem isWeakForm_scalarWeakInduce_coord {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (x : Γ.RightCosetSpace) :
    IsWeakForm Γ.normalCore k (fun τ ↦ Γ.scalarWeakInduce k f τ x) := by
  rw [scalarWeakInduce_coord]
  exact (hf.mono Γ.normalCore_le).slash_of_normal _

/-- Actual covariant vector functions whose coordinates are native weak forms on the normal core. -/
public def _root_.Subgroup.scalarWeakVectorSubmodule (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    Submodule ℂ (ℍ → Γ.RightCosetSpace → ℂ) where
  carrier := {F | Γ.ScalarWeakCovariant k F ∧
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
    F ∈ Γ.scalarWeakVectorSubmodule k ↔
      Γ.ScalarWeakCovariant k F ∧
        ∀ x, IsWeakForm Γ.normalCore k (fun τ ↦ F τ x) := Iff.rfl

/-- Scalar induction as a complex-linear map into actual covariant vector functions. -/
public noncomputable def scalarWeakInductionLinear :
    weakFormCarrier Γ k →ₗ[ℂ] Γ.scalarWeakVectorSubmodule k where
  toFun f := by
    have hf := (mem_weakFormCarrier_iff Γ k f.val).mp f.property
    exact ⟨Γ.scalarWeakInduce k f.val,
      ⟨scalarWeakCovariant_scalarWeakInduce hf.slash_eq, isWeakForm_scalarWeakInduce_coord hf⟩⟩
  map_add' f g := by
    ext τ x
    simp [Subgroup.scalarWeakInduce, SlashAction.add_slash]
  map_smul' c f := by
    ext τ x
    simp [Subgroup.scalarWeakInduce, SL_smul_slash]

@[simp] theorem scalarWeakInductionLinear_apply
    (f : weakFormCarrier Γ k) :
    (scalarWeakInductionLinear f).val = Γ.scalarWeakInduce k f.val := by
  simp [scalarWeakInductionLinear]

/-- Evaluation at the identity coordinate recovers a native scalar weak form. -/
public def scalarWeakBaseEvaluation :
    Γ.scalarWeakVectorSubmodule k →ₗ[ℂ] weakFormCarrier Γ k where
  toFun F := ⟨fun τ ↦ F.val τ (Γ.rightCosetBase), by
    apply (mem_weakFormCarrier_iff Γ k _).mpr
    have hF := mem_scalarWeakVectorSubmodule.mp F.property
    exact (hF.2 (Γ.rightCosetBase)).of_slash_eq fun g hg ↦ by
      rw [hF.1 g (Γ.rightCosetBase),
        Γ.rightCosetPerm_rightCosetBase_of_mem hg]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem scalarWeakBaseEvaluation_apply
    (F : Γ.scalarWeakVectorSubmodule k) :
    (scalarWeakBaseEvaluation F).val = fun τ ↦ F.val τ (Γ.rightCosetBase) := by
  simp [scalarWeakBaseEvaluation]

/-- Evaluating an induced scalar weak form at the distinguished coordinate recovers it. -/
@[simp] theorem scalarWeakBaseEvaluation_inductionLinear
    (f : weakFormCarrier Γ k) :
    scalarWeakBaseEvaluation (scalarWeakInductionLinear f) = f := by
  ext τ
  rw [scalarWeakBaseEvaluation_apply, scalarWeakInductionLinear_apply]
  exact scalarWeakInduce_base f.val τ

/-- Inducing the distinguished coordinate of a covariant vector weak form recovers the vector
weak form. -/
@[simp] theorem scalarWeakInductionLinear_baseEvaluation
    (F : Γ.scalarWeakVectorSubmodule k) :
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
    weakFormCarrier Γ k ≃ₗ[ℂ] Γ.scalarWeakVectorSubmodule k :=
  LinearEquiv.ofLinearMap scalarWeakInductionLinear scalarWeakBaseEvaluation
    (LinearMap.ext scalarWeakInductionLinear_baseEvaluation)
    (LinearMap.ext scalarWeakBaseEvaluation_inductionLinear)

@[simp] theorem scalarWeakInductionEquiv_toLinearMap :
    (scalarWeakInductionEquiv (Γ := Γ) (k := k)).toLinearMap = scalarWeakInductionLinear := by
  simp [scalarWeakInductionEquiv]

@[simp] theorem scalarWeakInductionEquiv_symm_toLinearMap :
    (scalarWeakInductionEquiv (Γ := Γ) (k := k)).symm.toLinearMap = scalarWeakBaseEvaluation := by
  simp [scalarWeakInductionEquiv]

@[simp] theorem scalarWeakInductionEquiv_apply
    (f : weakFormCarrier Γ k) :
    (scalarWeakInductionEquiv f).val = Γ.scalarWeakInduce k f.val := by
  simp [scalarWeakInductionEquiv]

@[simp] theorem scalarWeakInductionEquiv_symm_apply
    (F : Γ.scalarWeakVectorSubmodule k) :
    ((scalarWeakInductionEquiv (Γ := Γ) (k := k)).symm F).val =
      fun τ ↦ F.val τ Γ.rightCosetBase := by
  simp [scalarWeakInductionEquiv]

/-- If `-1` lies in `Γ`, the central element acts trivially on all coset coordinates. -/
theorem rightCosetRepresentation_neg_one_eq_one_of_neg_one_mem {R : Type*} [Semiring R]
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ) : Γ.rightCosetRepresentation (R := R) (-1) = 1 :=
  Γ.rightCosetRepresentation_eq_one_of_mem_center (by simp [Subgroup.mem_center_iff]) hneg

/-- The `n`-th coefficient of the Laurent `q`-expansion at `i∞`, in the parameter
`q = exp (2πiτ / Γ.strictLevel)`, of the `x`-coordinate induced from `f`. -/
public noncomputable def _root_.Subgroup.scalarWeakInducedCoeff (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (f : ℍ → ℂ) (x : Γ.RightCosetSpace) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion Γ.strictLevel
    (f ∣[k] Γ.rightCosetRep x)).coeff n

theorem scalarWeakInducedCoeff_def (f : ℍ → ℂ) (x : Γ.RightCosetSpace) (n : ℤ) :
    Γ.scalarWeakInducedCoeff k f x n =
      (UpperHalfPlane.laurentQExpansion Γ.strictLevel
        (f ∣[k] Γ.rightCosetRep x)).coeff n := by
  simp [Subgroup.scalarWeakInducedCoeff]

/-- The distinguished coordinate of the induced function is the input function. -/
theorem scalarWeakInduce_base_coord (f : ℍ → ℂ) :
    (fun τ ↦ Γ.scalarWeakInduce k f τ Γ.rightCosetBase) = f :=
  funext (scalarWeakInduce_base f)

/-- Coordinatewise boundedness at all cusps is equivalent to scalar boundedness at all cusps. -/
theorem forall_isBoundedAt_scalarWeakInduce_iff {f : ℍ → ℂ} :
    (∀ (x : Γ.RightCosetSpace) (c : OnePoint ℝ), IsCusp c 𝒮ℒ →
      c.IsBoundedAt (fun τ ↦ Γ.scalarWeakInduce k f τ x) k) ↔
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
      c.IsZeroAt (fun τ ↦ Γ.scalarWeakInduce k f τ x) k) ↔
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
      ((fun τ ↦ Γ.scalarWeakInduce k f τ x) ∣[k] g) =O[atImInfty]
        fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ := hf.exists_forall_isBigO_exp
  refine ⟨C, fun x g ↦ ?_⟩
  rw [scalarWeakInduce_coord, ← SlashAction.slash_mul]
  exact hC _

/-- Finitely many coordinates admit one common Laurent principal-part cutoff. -/
theorem exists_scalarWeakInducedCoeff_eq_zero_of_lt_neg [Γ.FiniteIndex] (f : ℍ → ℂ) :
    ∃ N : ℕ, ∀ x n, n < -(N : ℤ) →
      Γ.scalarWeakInducedCoeff k f x n = 0 := by
  let : Finite (Γ.RightCosetSpace) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ).symm
  choose N hN using fun x : Γ.RightCosetSpace ↦
    UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction
      Γ.strictLevel (f ∣[k] Γ.rightCosetRep x)
  obtain ⟨M, hM⟩ := Finite.exists_le N
  refine ⟨M, fun x n hn ↦ ?_⟩
  apply UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg
    (k := M) (f := f ∣[k] Γ.rightCosetRep x)
  · have hx' : (N x : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM x
    exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg hx')) (hN x)
  · exact hn

/-- Translation raised to the strict level acts as the identity. -/
theorem rightCosetRepresentation_T_pow_strictLevel_eq_one {R : Type*} [Semiring R] :
    (Γ.rightCosetRepresentation (R := R) ModularGroup.T) ^ Γ.strictLevel = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [← map_pow]
    apply MonoidHom.mem_ker.mp
    rw [Subgroup.ker_rightCosetRepresentation]
    exact Subgroup.strictLevel_dvd_iff_T_pow_mem_normalCore.mp dvd_rfl

end TauCeti
