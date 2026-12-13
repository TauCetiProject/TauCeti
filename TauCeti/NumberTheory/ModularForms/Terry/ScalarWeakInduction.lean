/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Inducing scalar weak forms to the right-coset representation

This file realizes a scalar weak form on a finite-index subgroup as an actual
vector-valued function on its finite right-coset space.  The construction uses a
normalized representative of every coset, so evaluation at the identity coset is
definitionally the original scalar function.
-/

public section

open UpperHalfPlane ModularForm Filter Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups Pointwise

namespace TauCeti

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ}

/-- The finite coordinate set used for scalar induction. -/
abbrev ScalarWeakRightCoset (Γ : Subgroup SL(2, ℤ)) :=
  Quotient (QuotientGroup.rightRel Γ)

/-- The distinguished coset `Γ`. -/
public def scalarWeakBaseCoset (Γ : Subgroup SL(2, ℤ)) : ScalarWeakRightCoset Γ :=
  Quotient.mk'' (1 : SL(2, ℤ))

/-- A representative system normalized to be exactly `1` at the distinguished coset. -/
public noncomputable def scalarWeakCosetRep (Γ : Subgroup SL(2, ℤ))
    (x : ScalarWeakRightCoset Γ) : SL(2, ℤ) := by
  classical
  exact if x = scalarWeakBaseCoset Γ then 1 else x.out

@[simp] theorem scalarWeakCosetRep_base :
    scalarWeakCosetRep Γ (scalarWeakBaseCoset Γ) = 1 := by
  simp [scalarWeakCosetRep]

theorem mk_scalarWeakCosetRep (x : ScalarWeakRightCoset Γ) :
    Quotient.mk'' (scalarWeakCosetRep Γ x) = x := by
  by_cases hx : x = scalarWeakBaseCoset Γ
  · simp [scalarWeakCosetRep, hx, scalarWeakBaseCoset]
  · simp [scalarWeakCosetRep, hx, Quotient.out_eq' x]

/-- Slashing an invariant function by the normalized representative is independent of all
choices. -/
theorem slash_scalarWeakCosetRep_eq_of_mk_eq {f : ℍ → ℂ} (hf : IsWeakForm Γ k f)
    {g : SL(2, ℤ)} {x : ScalarWeakRightCoset Γ} (hg : Quotient.mk'' g = x) :
    f ∣[k] scalarWeakCosetRep Γ x = f ∣[k] g := by
  apply SlashAction.slash_eq_of_rightCoset_eq k hf.slash_eq
  apply (rightCoset_eq_iff Γ).mpr
  rw [← QuotientGroup.rightRel_apply]
  exact Quotient.exact ((mk_scalarWeakCosetRep x).trans hg.symm)

/-- The right-coset permutation representation, linearized on complex-valued coordinates. -/
public def scalarWeakCosetRepresentation (Γ : Subgroup SL(2, ℤ)) :
    Representation ℂ SL(2, ℤ) (ScalarWeakRightCoset Γ → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (Γ.rightCosetPerm g)
  map_one' := by ext v x; simp [LinearMap.funLeft_apply]
  map_mul' g h := by
    ext v x
    simp only [mul_apply_eq_comp, LinearMap.funLeft_apply]
    rw [← Equiv.Perm.mul_apply, ← Γ.rightCosetPerm_mul h g]

@[simp] theorem scalarWeakCosetRepresentation_apply (g : SL(2, ℤ))
    (v : ScalarWeakRightCoset Γ → ℂ) (x : ScalarWeakRightCoset Γ) :
    scalarWeakCosetRepresentation Γ g v x = v (Γ.rightCosetPerm g x) := by
  simp [scalarWeakCosetRepresentation, LinearMap.funLeft_apply]

/-- The actual vector-valued function induced from a scalar function. -/
public noncomputable def scalarWeakInduce (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) :
    ℍ → ScalarWeakRightCoset Γ → ℂ :=
  fun τ x ↦ (f ∣[k] scalarWeakCosetRep Γ x) τ

@[simp] theorem scalarWeakInduce_apply (f : ℍ → ℂ) (τ : ℍ)
    (x : ScalarWeakRightCoset Γ) :
    scalarWeakInduce Γ k f τ x = (f ∣[k] scalarWeakCosetRep Γ x) τ := by
  simp [scalarWeakInduce]

theorem scalarWeakInduce_base (f : ℍ → ℂ) (τ : ℍ) :
    scalarWeakInduce Γ k f τ (scalarWeakBaseCoset Γ) = f τ := by
  simp [scalarWeakInduce]

theorem scalarWeakInduce_injective :
    Function.Injective (scalarWeakInduce Γ k : (ℍ → ℂ) → ℍ → ScalarWeakRightCoset Γ → ℂ) := by
  intro f g h
  funext τ
  have := congrFun (congrFun h τ) (scalarWeakBaseCoset Γ)
  simpa using this

/-- Covariance for an actual function with values in the right-coset representation. -/
def ScalarWeakCovariant (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (F : ℍ → ScalarWeakRightCoset Γ → ℂ) : Prop :=
  ∀ g x, (fun τ ↦ F τ x) ∣[k] g =
    fun τ ↦ F τ (Γ.rightCosetPerm g x)

/-- The induced function has the required right-coset covariance. -/
theorem scalarWeakInduce_covariant {f : ℍ → ℂ} (hf : IsWeakForm Γ k f) :
    ScalarWeakCovariant Γ k (scalarWeakInduce Γ k f) := by
  intro g x
  calc
    (fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g =
        f ∣[k] (scalarWeakCosetRep Γ x * g) := by
      rw [show (fun τ ↦ scalarWeakInduce Γ k f τ x) =
        f ∣[k] scalarWeakCosetRep Γ x from rfl, SlashAction.slash_mul]
    _ = f ∣[k] scalarWeakCosetRep Γ (Γ.rightCosetPerm g x) := by
      symm
      apply slash_scalarWeakCosetRep_eq_of_mk_eq hf
      calc
        Quotient.mk'' (scalarWeakCosetRep Γ x * g) =
            Γ.rightCosetPerm g (Quotient.mk'' (scalarWeakCosetRep Γ x)) :=
          (Γ.rightCosetPerm_mk g _).symm
        _ = Γ.rightCosetPerm g x := congrArg _ (mk_scalarWeakCosetRep x)
    _ = fun τ ↦ scalarWeakInduce Γ k f τ (Γ.rightCosetPerm g x) := rfl

/-- Every induced coordinate is a native weak form on the normal core. -/
theorem isWeakForm_scalarWeakInduce_coord {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (x : ScalarWeakRightCoset Γ) :
    IsWeakForm Γ.normalCore k (fun τ ↦ scalarWeakInduce Γ k f τ x) := by
  rw [show (fun τ ↦ scalarWeakInduce Γ k f τ x) =
      f ∣[k] scalarWeakCosetRep Γ x from rfl]
  apply (hf.slash _).mono
  have h := smul_mono_right
    (ConjAct.toConjAct (scalarWeakCosetRep Γ x)⁻¹) Γ.normalCore_le
  rwa [Subgroup.Normal.conjAct Γ.normalCore_normal] at h

/-- Native scalar weak forms, as a complex subspace of actual functions. -/
def scalarWeakFormSubmodule (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsWeakForm Γ k f}
  zero_mem' := isWeakForm_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Actual covariant vector functions whose coordinates are native weak forms on the normal core. -/
def scalarWeakVectorSubmodule (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    Submodule ℂ (ℍ → ScalarWeakRightCoset Γ → ℂ) where
  carrier := {F | ScalarWeakCovariant Γ k F ∧
    ∀ x, IsWeakForm Γ.normalCore k (fun τ ↦ F τ x)}
  zero_mem' := ⟨fun g x ↦ by
    change (0 : ℍ → ℂ) ∣[k] g = 0
    exact SlashAction.zero_slash k g,
    fun _ ↦ isWeakForm_zero⟩
  add_mem' := by
    intro F G hF hG
    refine ⟨fun g x ↦ ?_, fun x ↦ (hF.2 x).add (hG.2 x)⟩
    change ((fun τ ↦ F τ x) + (fun τ ↦ G τ x)) ∣[k] g = _
    rw [SlashAction.add_slash, hF.1 g x, hG.1 g x]
    rfl
  smul_mem' := by
    intro c F hF
    refine ⟨fun g x ↦ ?_, fun x ↦ (hF.2 x).smul c⟩
    change (c • (fun τ ↦ F τ x)) ∣[k] g = _
    rw [SL_smul_slash, hF.1 g x]
    rfl

/-- Scalar induction as a complex-linear map into actual covariant vector functions. -/
noncomputable def scalarWeakInductionLinear :
    scalarWeakFormSubmodule Γ k →ₗ[ℂ] scalarWeakVectorSubmodule Γ k where
  toFun f := ⟨scalarWeakInduce Γ k f.val,
    ⟨scalarWeakInduce_covariant f.property,
      isWeakForm_scalarWeakInduce_coord f.property⟩⟩
  map_add' f g := by
    ext τ x
    simp [scalarWeakInduce, SlashAction.add_slash]
  map_smul' c f := by
    ext τ x
    simp [scalarWeakInduce, SL_smul_slash]

theorem rightCosetPerm_base_of_mem {g : SL(2, ℤ)} (hg : g ∈ Γ) :
    Γ.rightCosetPerm g (scalarWeakBaseCoset Γ) = scalarWeakBaseCoset Γ := by
  rw [scalarWeakBaseCoset, Γ.rightCosetPerm_mk, one_mul]
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using inv_mem hg))

theorem rightCosetPerm_base_rep (x : ScalarWeakRightCoset Γ) :
    Γ.rightCosetPerm (scalarWeakCosetRep Γ x) (scalarWeakBaseCoset Γ) = x := by
  rw [scalarWeakBaseCoset, Γ.rightCosetPerm_mk, one_mul, mk_scalarWeakCosetRep]

/-- Evaluation at the identity coordinate recovers a native scalar weak form. -/
def scalarWeakBaseEvaluation :
    scalarWeakVectorSubmodule Γ k →ₗ[ℂ] scalarWeakFormSubmodule Γ k where
  toFun F := ⟨fun τ ↦ F.val τ (scalarWeakBaseCoset Γ), by
    have hF := F.property
    change ScalarWeakCovariant Γ k F.val ∧
      (∀ x, IsWeakForm Γ.normalCore k (fun τ ↦ F.val τ x)) at hF
    exact (hF.2 (scalarWeakBaseCoset Γ)).of_slash_eq fun g hg ↦ by
      rw [hF.1 g (scalarWeakBaseCoset Γ), rightCosetPerm_base_of_mem hg]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Scalar induction and identity-coordinate evaluation are mutually inverse. -/
noncomputable def scalarWeakInductionEquiv :
    scalarWeakFormSubmodule Γ k ≃ₗ[ℂ] scalarWeakVectorSubmodule Γ k where
  toLinearMap := scalarWeakInductionLinear
  invFun := scalarWeakBaseEvaluation
  left_inv f := by
    ext τ
    simp [scalarWeakInductionLinear, scalarWeakBaseEvaluation]
  right_inv F := by
    ext τ x
    have hF := F.property
    change ScalarWeakCovariant Γ k F.val ∧
      (∀ x, IsWeakForm Γ.normalCore k (fun τ ↦ F.val τ x)) at hF
    have h := congrFun (hF.1 (scalarWeakCosetRep Γ x)
      (scalarWeakBaseCoset Γ)) τ
    rw [rightCosetPerm_base_rep] at h
    simpa [scalarWeakInductionLinear, scalarWeakBaseEvaluation, scalarWeakInduce] using h

/-- The kernel of scalar induction is the finite-index normal core. -/
theorem scalarWeakCosetRepresentation_ker :
    (scalarWeakCosetRepresentation Γ).ker = Γ.normalCore := by
  let e : SL(2, ℤ) ⧸ Γ ≃ ScalarWeakRightCoset Γ :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ).symm
  rw [← e.ker_permutationRepresentation_quotient]
  ext g
  simp only [MonoidHom.mem_ker]
  have htransport :
      Γ.rightCosetPerm g = (e.permutationRepresentation g)⁻¹ := by
    ext x
    have h := congrArg (fun p : Equiv.Perm (ScalarWeakRightCoset Γ) ↦ p x)
      (Equiv.permCongr_rightCosetPerm
        (H := Γ) (Equiv.refl (ScalarWeakRightCoset Γ)) g)
    simpa [e, Equiv.permCongr_apply] using h
  constructor
  · intro h
    have hr : Γ.rightCosetPerm g = 1 := by
      classical
      ext x
      by_contra hx
      have hx' : Γ.rightCosetPerm g x ≠ x := by simpa using hx
      let v : ScalarWeakRightCoset Γ → ℂ :=
        Pi.single (Γ.rightCosetPerm g x) 1
      have hv := congrArg
        (fun L : Module.End ℂ (ScalarWeakRightCoset Γ → ℂ) ↦ L v x) h
      simp only [scalarWeakCosetRepresentation_apply, one_apply_eq_self] at hv
      change v (Γ.rightCosetPerm g x) = v x at hv
      rw [show v (Γ.rightCosetPerm g x) = 1 by simp [v],
        show v x = 0 by simp [v, hx']] at hv
      exact one_ne_zero hv
    rw [htransport] at hr
    exact inv_eq_one.mp hr
  · intro h
    have hr : Γ.rightCosetPerm g = 1 := by
      rw [htransport, h, inv_one]
    ext v x
    simp [scalarWeakCosetRepresentation, LinearMap.funLeft_apply, hr]

instance scalarWeakCosetRepresentation_ker_normal :
    (scalarWeakCosetRepresentation Γ).ker.Normal := by
  rw [scalarWeakCosetRepresentation_ker]
  infer_instance

instance scalarWeakCosetRepresentation_ker_finiteIndex [Γ.FiniteIndex] :
    (scalarWeakCosetRepresentation Γ).ker.FiniteIndex := by
  rw [scalarWeakCosetRepresentation_ker]
  infer_instance

/-- The representation has finite image because it only permutes finitely many cosets. -/
theorem scalarWeakCosetRepresentation_finite_range [Γ.FiniteIndex] :
    (Set.range (scalarWeakCosetRepresentation Γ)).Finite := by
  let _ := Γ.fintypeQuotientOfFiniteIndex
  let : Fintype (ScalarWeakRightCoset Γ) := QuotientGroup.fintypeQuotientRightRel
  let p : SL(2, ℤ) → Equiv.Perm (ScalarWeakRightCoset Γ) := Γ.rightCosetPerm
  let L : Equiv.Perm (ScalarWeakRightCoset Γ) →
      Module.End ℂ (ScalarWeakRightCoset Γ → ℂ) :=
    fun e ↦ LinearMap.funLeft ℂ ℂ e
  have hp : (Set.range p).Finite := Set.finite_univ.subset (Set.subset_univ _)
  refine (hp.image L).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨p g, ⟨g, rfl⟩, by
    simp [L, p, scalarWeakCosetRepresentation]⟩

/-- If `-1` lies in `Γ`, the central element acts trivially on all coset coordinates. -/
theorem scalarWeakCosetRepresentation_neg_one (hneg : (-1 : SL(2, ℤ)) ∈ Γ) :
    scalarWeakCosetRepresentation Γ (-1) = 1 := by
  apply MonoidHom.mem_ker.mp
  rw [scalarWeakCosetRepresentation_ker]
  intro g
  simpa using hneg

/-- The coefficient in coordinate `x`, with all integral indices retained. -/
public noncomputable def scalarWeakInducedCoeff (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (f : ℍ → ℂ) (x : ScalarWeakRightCoset Γ) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion Γ.strictLevel
    (f ∣[k] scalarWeakCosetRep Γ x)).coeff n

theorem scalarWeakInducedCoeff_formula (f : ℍ → ℂ) (x : ScalarWeakRightCoset Γ) (n : ℤ) :
    scalarWeakInducedCoeff Γ k f x n =
      (UpperHalfPlane.laurentQExpansion Γ.strictLevel
        (f ∣[k] scalarWeakCosetRep Γ x)).coeff n := by
  simp [scalarWeakInducedCoeff]

/-- A scalar function is bounded at every cusp when every slash is bounded at `i∞`. -/
def ScalarWeakAllCuspsBounded (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] g)

/-- A scalar function vanishes at every cusp when every slash tends to zero at `i∞`. -/
def ScalarWeakAllCuspsVanishing (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ g : SL(2, ℤ), Tendsto (f ∣[k] g) atImInfty (nhds 0)

/-- A vector function is bounded at every cusp when every coordinate slash is bounded at `i∞`. -/
def ScalarWeakVectorAllCuspsBounded (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (F : ℍ → ScalarWeakRightCoset Γ → ℂ) : Prop :=
  ∀ (x : ScalarWeakRightCoset Γ) (g : SL(2, ℤ)),
    IsBoundedAtImInfty ((fun τ ↦ F τ x) ∣[k] g)

/-- A vector function vanishes at every cusp when every coordinate slash tends to zero at `i∞`. -/
def ScalarWeakVectorAllCuspsVanishing (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (F : ℍ → ScalarWeakRightCoset Γ → ℂ) : Prop :=
  ∀ (x : ScalarWeakRightCoset Γ) (g : SL(2, ℤ)),
    Tendsto ((fun τ ↦ F τ x) ∣[k] g) atImInfty (nhds 0)

theorem scalarWeakInduce_allCuspsBounded_iff {f : ℍ → ℂ} :
    ScalarWeakVectorAllCuspsBounded Γ k (scalarWeakInduce Γ k f) ↔
      ScalarWeakAllCuspsBounded k f := by
  change (∀ (x : ScalarWeakRightCoset Γ) (g : SL(2, ℤ)),
    IsBoundedAtImInfty ((fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g)) ↔
      ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] g)
  constructor
  · intro h g
    simpa [scalarWeakInduce] using h (scalarWeakBaseCoset Γ) g
  · intro h x g
    rw [show (fun τ ↦ scalarWeakInduce Γ k f τ x) =
      f ∣[k] scalarWeakCosetRep Γ x from rfl, ← SlashAction.slash_mul]
    exact h _

theorem scalarWeakInduce_allCuspsVanishing_iff {f : ℍ → ℂ} :
    ScalarWeakVectorAllCuspsVanishing Γ k (scalarWeakInduce Γ k f) ↔
      ScalarWeakAllCuspsVanishing k f := by
  change (∀ (x : ScalarWeakRightCoset Γ) (g : SL(2, ℤ)),
    Tendsto ((fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g) atImInfty (nhds 0)) ↔
      ∀ g : SL(2, ℤ), Tendsto (f ∣[k] g) atImInfty (nhds 0)
  constructor
  · intro h g
    simpa [scalarWeakInduce] using h (scalarWeakBaseCoset Γ) g
  · intro h x g
    rw [show (fun τ ↦ scalarWeakInduce Γ k f τ x) =
      f ∣[k] scalarWeakCosetRep Γ x from rfl, ← SlashAction.slash_mul]
    exact h _

/-- One exponential rate controls every coordinate and every slash of the induced function. -/
theorem scalarWeakInduce_exists_uniform_growth [Γ.FiniteIndex] {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) : ∃ C : ℝ,
      ∀ (x : ScalarWeakRightCoset Γ) (g : SL(2, ℤ)),
      ((fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g) =O[atImInfty]
        fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ := hf.exists_forall_isBigO_exp
  refine ⟨C, fun x g ↦ ?_⟩
  rw [show (fun τ ↦ scalarWeakInduce Γ k f τ x) =
    f ∣[k] scalarWeakCosetRep Γ x from rfl, ← SlashAction.slash_mul]
  exact hC _

/-- Finitely many coordinates admit one common Laurent principal-part cutoff. -/
theorem scalarWeakInduce_exists_common_coeff_cutoff [Γ.FiniteIndex] (f : ℍ → ℂ) :
    ∃ N : ℕ, ∀ x n, n < -(N : ℤ) →
      scalarWeakInducedCoeff Γ k f x n = 0 := by
  classical
  let _ := Γ.fintypeQuotientOfFiniteIndex
  let : Fintype (ScalarWeakRightCoset Γ) := QuotientGroup.fintypeQuotientRightRel
  choose N hN using fun x : ScalarWeakRightCoset Γ ↦
    UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction
      Γ.strictLevel (f ∣[k] scalarWeakCosetRep Γ x)
  let M := Finset.univ.sup N
  refine ⟨M, fun x n hn ↦ ?_⟩
  apply UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg
    (k := M) (f := f ∣[k] scalarWeakCosetRep Γ x)
  · have hx : N x ≤ M := Finset.le_sup (Finset.mem_univ x)
    have hx' : (N x : ℤ) ≤ (M : ℤ) := by exact_mod_cast hx
    exact le_trans (WithTop.coe_le_coe.mpr (neg_le_neg hx')) (hN x)
  · exact hn

/-- Translation has finite order, bounded by the strict level of `Γ`. -/
theorem scalarWeakCosetRepresentation_T_pow [Γ.FiniteIndex] :
    0 < Γ.strictLevel ∧
      (scalarWeakCosetRepresentation Γ ModularGroup.T) ^ Γ.strictLevel = 1 := by
  refine ⟨Γ.strictLevel_pos, ?_⟩
  rw [← map_pow]
  apply MonoidHom.mem_ker.mp
  rw [scalarWeakCosetRepresentation_ker]
  exact Subgroup.strictLevel_dvd_iff_T_pow_mem_normalCore.mp dvd_rfl

/-- Over `ℂ`, the finite-order translation operator is semisimple. -/
theorem scalarWeakCosetRepresentation_T_isSemisimple [Γ.FiniteIndex] :
    Module.End.IsSemisimple (scalarWeakCosetRepresentation Γ ModularGroup.T) := by
  let N := Γ.strictLevel
  have hN : N ≠ 0 := (Γ.strictLevel_pos).ne'
  let p : Polynomial ℂ := Polynomial.X ^ N - 1
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := p)
  · exact (Polynomial.X_pow_sub_one_separable_iff.mpr (by
      exact_mod_cast hN)).squarefree
  · simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_one]
    change (scalarWeakCosetRepresentation Γ ModularGroup.T) ^ N - 1 = 0
    change (scalarWeakCosetRepresentation Γ ModularGroup.T) ^ Γ.strictLevel - 1 = 0
    rw [(scalarWeakCosetRepresentation_T_pow (Γ := Γ)).2]
    exact sub_self 1

/-- Explicit multiplication orientation, useful in particular for the noncommuting pair `S,T`. -/
theorem scalarWeakCosetRepresentation_mul_apply (g h : SL(2, ℤ))
    (v : ScalarWeakRightCoset Γ → ℂ) (x : ScalarWeakRightCoset Γ) :
    scalarWeakCosetRepresentation Γ (g * h) v x =
      v (Γ.rightCosetPerm h (Γ.rightCosetPerm g x)) := by
  rw [map_mul, mul_apply_eq_comp]
  simp

/-- For the full modular group every induced tuple has one coordinate. -/
theorem scalarWeakInduce_top_apply (f : ℍ → ℂ) (τ : ℍ)
    (x : ScalarWeakRightCoset (⊤ : Subgroup SL(2, ℤ))) :
    scalarWeakInduce (⊤ : Subgroup SL(2, ℤ)) k f τ x = f τ := by
  have hx : x = scalarWeakBaseCoset (⊤ : Subgroup SL(2, ℤ)) := by
    induction x using Quotient.inductionOn with
    | _ g =>
      apply (Quotient.eq'').mpr
      simp [QuotientGroup.rightRel_apply]
  rw [hx, scalarWeakInduce_base]

theorem scalarWeakInduce_zero_allCuspsVanishing :
    ScalarWeakVectorAllCuspsVanishing Γ k (scalarWeakInduce Γ k 0) := by
  rw [scalarWeakInduce_allCuspsVanishing_iff]
  intro g
  rw [SlashAction.zero_slash]
  exact tendsto_const_nhds

theorem scalarWeakInduce_one_allCuspsBounded :
    ScalarWeakVectorAllCuspsBounded Γ 0 (scalarWeakInduce Γ 0 (fun _ ↦ 1)) := by
  rw [scalarWeakInduce_allCuspsBounded_iff]
  intro g
  rw [show (fun _ : ℍ ↦ (1 : ℂ)) = Function.const ℍ 1 from rfl,
    is_invariant_const]
  exact tendsto_const_nhds.isBigO_one ℝ

/-! ### A nontrivial congruence-subgroup consumer -/

/-- `Δ⁻¹`, restricted from the full modular group to `Γ₀(2)`. -/
noncomputable def gamma0TwoInvDiscriminant :
    scalarWeakFormSubmodule (CongruenceSubgroup.Gamma0 2) (-12) :=
  ⟨discriminant⁻¹, isWeakForm_inv_discriminant.mono le_top⟩

end TauCeti
