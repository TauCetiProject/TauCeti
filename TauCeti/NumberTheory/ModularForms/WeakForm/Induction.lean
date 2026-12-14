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
public import Mathlib.FieldTheory.Separable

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

This implements the scalar-induction step in ModularFormsPartII §7.5. The §7.3
`IsVectorValuedForm` carrier is not yet available on main, so the target here is the interim
covariant-function submodule. The representation covariance theorem and the computation lemmas
for the linear equivalence expose the data needed to package the same construction into that
carrier when it lands.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, Definition 7.3.1 and Remark 7.3.2.
* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, 2014, §2.
-/

public section

open UpperHalfPlane ModularForm Filter Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups Pointwise

/-! ### Linearized right-coset representations -/

/-- The space of right cosets of a subgroup. -/
public abbrev Subgroup.RightCosetSpace {G : Type*} [Group G] (H : Subgroup G) :=
  Quotient (QuotientGroup.rightRel H)

namespace Subgroup

variable {G R : Type*} [Group G] [CommSemiring R] (H : Subgroup G)

/-- The distinguished right coset `H`. -/
public def rightCosetBase : Subgroup.RightCosetSpace H := Quotient.mk'' (1 : G)

/-- A representative system normalized to be exactly `1` at the distinguished right coset. -/
public noncomputable def rightCosetRep (x : Subgroup.RightCosetSpace H) : G := by
  classical
  exact if x = H.rightCosetBase then 1 else x.out

@[simp] theorem rightCosetRep_base : H.rightCosetRep H.rightCosetBase = 1 := by
  simp [rightCosetRep]

/-- The normalized representative belongs to the right coset it represents. -/
theorem mk_rightCosetRep (x : Subgroup.RightCosetSpace H) :
    Quotient.mk'' (H.rightCosetRep x) = x := by
  by_cases hx : x = H.rightCosetBase
  · simp [rightCosetRep, hx, rightCosetBase]
  · simp [rightCosetRep, hx, Quotient.out_eq' x]

/-- A subgroup member fixes the distinguished right coset. -/
theorem rightCosetPerm_rightCosetBase_of_mem {g : G} (hg : g ∈ H) :
    H.rightCosetPerm g H.rightCosetBase = H.rightCosetBase := by
  rw [rightCosetBase, H.rightCosetPerm_mk, one_mul]
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using inv_mem hg))

/-- The normalized representative sends the distinguished right coset to its represented coset. -/
theorem rightCosetPerm_rightCosetRep_rightCosetBase (x : Subgroup.RightCosetSpace H) :
    H.rightCosetPerm (H.rightCosetRep x) H.rightCosetBase = x := by
  rw [rightCosetBase, H.rightCosetPerm_mk, one_mul, H.mk_rightCosetRep]

/-- The right-coset permutation representation, linearized over a commutative semiring. -/
public def rightCosetRepresentation : Representation R G (Subgroup.RightCosetSpace H → R) where
  toFun g := LinearMap.funLeft R R (H.rightCosetPerm g)
  map_one' := by ext v x; simp [LinearMap.funLeft_apply]
  map_mul' g h := by
    ext v x
    simp only [mul_apply_eq_comp, LinearMap.funLeft_apply]
    rw [← Equiv.Perm.mul_apply, ← H.rightCosetPerm_mul h g]

@[simp] theorem rightCosetRepresentation_apply (g : G)
    (v : Subgroup.RightCosetSpace H → R) (x : Subgroup.RightCosetSpace H) :
    H.rightCosetRepresentation (R := R) g v x = v (H.rightCosetPerm g x) := by
  simp [rightCosetRepresentation]

/-- The linearized right-coset operator is the identity exactly when its underlying permutation
is the identity. -/
theorem rightCosetRepresentation_eq_one_iff [Nontrivial R] (g : G) :
    H.rightCosetRepresentation (R := R) g = 1 ↔ H.rightCosetPerm g = 1 := by
  constructor
  · intro h
    classical
    ext x
    by_contra hx
    have hx' : H.rightCosetPerm g x ≠ x := by simpa using hx
    let v : Subgroup.RightCosetSpace H → R := Pi.single (H.rightCosetPerm g x) 1
    have hv := congrArg
      (fun L : Module.End R (Subgroup.RightCosetSpace H → R) ↦ L v x) h
    simp only [H.rightCosetRepresentation_apply, one_apply_eq_self] at hv
    -- Evaluate the two coordinate functions after the operator equality has been specialized.
    change v (H.rightCosetPerm g x) = v x at hv
    rw [show v (H.rightCosetPerm g x) = 1 by simp [v],
      show v x = 0 by simp [v, hx']] at hv
    exact one_ne_zero hv
  · intro h
    ext v x
    simp [H.rightCosetRepresentation_apply, h]

/-- The kernel of the linearized right-coset representation is the normal core. -/
theorem rightCosetRepresentation_ker [Nontrivial R] :
    (H.rightCosetRepresentation (R := R)).ker = H.normalCore := by
  let e : G ⧸ H ≃ Subgroup.RightCosetSpace H :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  rw [← e.ker_permutationRepresentation_quotient]
  ext g
  simp only [MonoidHom.mem_ker]
  have htransport : H.rightCosetPerm g = (e.permutationRepresentation g)⁻¹ := by
    ext x
    have h := congrArg (fun p : Equiv.Perm (Subgroup.RightCosetSpace H) ↦ p x)
      (Equiv.permCongr_rightCosetPerm (H := H)
        (Equiv.refl (Subgroup.RightCosetSpace H)) g)
    simpa [e, Equiv.permCongr_apply] using h
  constructor
  · intro h
    have hr := (H.rightCosetRepresentation_eq_one_iff (R := R) g).mp h
    rw [htransport] at hr
    exact inv_eq_one.mp hr
  · intro h
    have hr : H.rightCosetPerm g = 1 := by rw [htransport, h, inv_one]
    exact (H.rightCosetRepresentation_eq_one_iff (R := R) g).mpr hr

instance rightCosetRepresentation_ker_normal [Nontrivial R] :
    (H.rightCosetRepresentation (R := R)).ker.Normal := by
  rw [H.rightCosetRepresentation_ker (R := R)]
  infer_instance

instance rightCosetRepresentation_ker_finiteIndex [Nontrivial R] [H.FiniteIndex] :
    (H.rightCosetRepresentation (R := R)).ker.FiniteIndex := by
  rw [H.rightCosetRepresentation_ker (R := R)]
  infer_instance

/-- A finite right-coset space gives a finite image of the linearized representation. -/
theorem rightCosetRepresentation_finite_range [H.FiniteIndex] :
    (Set.range (H.rightCosetRepresentation (R := R))).Finite := by
  let _ := H.fintypeQuotientOfFiniteIndex
  let : Fintype (Subgroup.RightCosetSpace H) := QuotientGroup.fintypeQuotientRightRel
  let p : G → Equiv.Perm (Subgroup.RightCosetSpace H) := H.rightCosetPerm
  let L : Equiv.Perm (Subgroup.RightCosetSpace H) →
      Module.End R (Subgroup.RightCosetSpace H → R) :=
    fun e ↦ LinearMap.funLeft R R e
  refine (Set.finite_range L).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨p g, by simp [L, p, rightCosetRepresentation]⟩

end Subgroup

/-- An endomorphism of finite multiplicative order over a characteristic-zero field is
semisimple. -/
theorem Module.End.isSemisimple_of_isOfFinOrder {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (f : Module.End K V) (hf : IsOfFinOrder f) :
    Module.End.IsSemisimple f := by
  let p : Polynomial K := Polynomial.X ^ orderOf f - 1
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := p)
  · exact (Polynomial.X_pow_sub_one_separable_iff.mpr (by
      exact_mod_cast hf.orderOf_pos.ne')).squarefree
  · simp [p, pow_orderOf_eq_one f]

namespace TauCeti

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ}

/-- The finite coordinate set used for scalar induction. -/
public abbrev ScalarWeakRightCoset (Γ : Subgroup SL(2, ℤ)) :=
  Subgroup.RightCosetSpace Γ

/-- The distinguished coset `Γ`. -/
public def scalarWeakBaseCoset (Γ : Subgroup SL(2, ℤ)) : ScalarWeakRightCoset Γ :=
  Γ.rightCosetBase

/-- A representative system normalized to be exactly `1` at the distinguished coset. -/
public noncomputable def scalarWeakCosetRep (Γ : Subgroup SL(2, ℤ))
    (x : ScalarWeakRightCoset Γ) : SL(2, ℤ) := Γ.rightCosetRep x

@[simp] theorem scalarWeakCosetRep_base :
    scalarWeakCosetRep Γ (scalarWeakBaseCoset Γ) = 1 := by
  exact Γ.rightCosetRep_base

theorem mk_scalarWeakCosetRep (x : ScalarWeakRightCoset Γ) :
    Quotient.mk'' (scalarWeakCosetRep Γ x) = x := by
  exact Γ.mk_rightCosetRep x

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
    Representation ℂ SL(2, ℤ) (ScalarWeakRightCoset Γ → ℂ) :=
  Γ.rightCosetRepresentation (R := ℂ)

@[simp] theorem scalarWeakCosetRepresentation_apply (g : SL(2, ℤ))
    (v : ScalarWeakRightCoset Γ → ℂ) (x : ScalarWeakRightCoset Γ) :
    scalarWeakCosetRepresentation Γ g v x = v (Γ.rightCosetPerm g x) := by
  simp [scalarWeakCosetRepresentation]

/-- The actual vector-valued function induced from a scalar function. -/
public noncomputable def scalarWeakInduce (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) :
    ℍ → ScalarWeakRightCoset Γ → ℂ :=
  fun τ x ↦ (f ∣[k] scalarWeakCosetRep Γ x) τ

@[simp] theorem scalarWeakInduce_apply (f : ℍ → ℂ) (τ : ℍ)
    (x : ScalarWeakRightCoset Γ) :
    scalarWeakInduce Γ k f τ x = (f ∣[k] scalarWeakCosetRep Γ x) τ := by
  simp [scalarWeakInduce]

/-- An induced coordinate is the slash by its normalized right-coset representative. -/
theorem scalarWeakInduce_coord (f : ℍ → ℂ) (x : ScalarWeakRightCoset Γ) :
    (fun τ ↦ scalarWeakInduce Γ k f τ x) = f ∣[k] scalarWeakCosetRep Γ x := by
  funext τ
  exact scalarWeakInduce_apply f τ x

/-- Evaluation at the distinguished coordinate recovers the original scalar function. -/
theorem scalarWeakInduce_base (f : ℍ → ℂ) (τ : ℍ) :
    scalarWeakInduce Γ k f τ (scalarWeakBaseCoset Γ) = f τ := by
  simp [scalarWeakInduce]

/-- Scalar induction is injective because the distinguished coordinate recovers the input. -/
theorem scalarWeakInduce_injective :
    Function.Injective (scalarWeakInduce Γ k : (ℍ → ℂ) → ℍ → ScalarWeakRightCoset Γ → ℂ) := by
  intro f g h
  funext τ
  have := congrFun (congrFun h τ) (scalarWeakBaseCoset Γ)
  simpa using this

/-- Covariance for an actual function with values in the right-coset representation. -/
public def ScalarWeakCovariant (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (F : ℍ → ScalarWeakRightCoset Γ → ℂ) : Prop :=
  ∀ g x, (fun τ ↦ F τ x) ∣[k] g =
    fun τ ↦ F τ (Γ.rightCosetPerm g x)

/-- Coordinate covariance is precisely covariance by the linearized right-coset representation. -/
theorem scalarWeakCovariant_iff_representation {F : ℍ → ScalarWeakRightCoset Γ → ℂ} :
    ScalarWeakCovariant Γ k F ↔
      ∀ g x, (fun τ ↦ F τ x) ∣[k] g =
        fun τ ↦ scalarWeakCosetRepresentation Γ g (F τ) x := by
  simp only [ScalarWeakCovariant, scalarWeakCosetRepresentation_apply]

/-- The induced function has the required right-coset covariance. -/
theorem scalarWeakInduce_covariant {f : ℍ → ℂ} (hf : IsWeakForm Γ k f) :
    ScalarWeakCovariant Γ k (scalarWeakInduce Γ k f) := by
  intro g x
  calc
    (fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g =
        f ∣[k] (scalarWeakCosetRep Γ x * g) := by
      rw [scalarWeakInduce_coord, SlashAction.slash_mul]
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
  rw [scalarWeakInduce_coord]
  apply (hf.slash _).mono
  have h := smul_mono_right
    (ConjAct.toConjAct (scalarWeakCosetRep Γ x)⁻¹) Γ.normalCore_le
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

@[simp] theorem mem_scalarWeakVectorSubmodule {F : ℍ → ScalarWeakRightCoset Γ → ℂ} :
    F ∈ scalarWeakVectorSubmodule Γ k ↔
      ScalarWeakCovariant Γ k F ∧
        ∀ x, IsWeakForm Γ.normalCore k (fun τ ↦ F τ x) := Iff.rfl

/-- Scalar induction as a complex-linear map into actual covariant vector functions. -/
public noncomputable def scalarWeakInductionLinear :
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

@[simp] theorem scalarWeakInductionLinear_apply
    (f : scalarWeakFormSubmodule Γ k) :
    (scalarWeakInductionLinear f).val = scalarWeakInduce Γ k f.val := by
  simp [scalarWeakInductionLinear]

/-- A subgroup member fixes the distinguished scalar-induction coordinate. -/
theorem rightCosetPerm_scalarWeakBaseCoset_of_mem {g : SL(2, ℤ)} (hg : g ∈ Γ) :
    Γ.rightCosetPerm g (scalarWeakBaseCoset Γ) = scalarWeakBaseCoset Γ := by
  exact Γ.rightCosetPerm_rightCosetBase_of_mem hg

/-- A normalized representative sends the distinguished coordinate to its represented coset. -/
theorem rightCosetPerm_scalarWeakCosetRep_scalarWeakBaseCoset
    (x : ScalarWeakRightCoset Γ) :
    Γ.rightCosetPerm (scalarWeakCosetRep Γ x) (scalarWeakBaseCoset Γ) = x := by
  exact Γ.rightCosetPerm_rightCosetRep_rightCosetBase x

/-- Evaluation at the identity coordinate recovers a native scalar weak form. -/
public def scalarWeakBaseEvaluation :
    scalarWeakVectorSubmodule Γ k →ₗ[ℂ] scalarWeakFormSubmodule Γ k where
  toFun F := ⟨fun τ ↦ F.val τ (scalarWeakBaseCoset Γ), by
    have hF := mem_scalarWeakVectorSubmodule.mp F.property
    exact (hF.2 (scalarWeakBaseCoset Γ)).of_slash_eq fun g hg ↦ by
      rw [hF.1 g (scalarWeakBaseCoset Γ),
        rightCosetPerm_scalarWeakBaseCoset_of_mem hg]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem scalarWeakBaseEvaluation_apply
    (F : scalarWeakVectorSubmodule Γ k) :
    (scalarWeakBaseEvaluation F).val = fun τ ↦ F.val τ (scalarWeakBaseCoset Γ) := by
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
  have h := congrFun (hF.1 (scalarWeakCosetRep Γ x)
    (scalarWeakBaseCoset Γ)) τ
  rw [rightCosetPerm_scalarWeakCosetRep_scalarWeakBaseCoset] at h
  rw [scalarWeakInductionLinear_apply, scalarWeakInduce_apply,
    scalarWeakBaseEvaluation_apply]
  exact h

/-- Scalar induction and identity-coordinate evaluation are mutually inverse. -/
public noncomputable def scalarWeakInductionEquiv :
    scalarWeakFormSubmodule Γ k ≃ₗ[ℂ] scalarWeakVectorSubmodule Γ k where
  toLinearMap := scalarWeakInductionLinear
  invFun := scalarWeakBaseEvaluation
  left_inv := scalarWeakBaseEvaluation_inductionLinear
  right_inv := scalarWeakInductionLinear_baseEvaluation

@[simp] theorem scalarWeakInductionEquiv_apply
    (f : scalarWeakFormSubmodule Γ k) :
    (scalarWeakInductionEquiv f).val = scalarWeakInduce Γ k f.val := by
  change (scalarWeakInductionLinear f).val = scalarWeakInduce Γ k f.val
  exact scalarWeakInductionLinear_apply f

@[simp] theorem scalarWeakInductionEquiv_symm_apply
    (F : scalarWeakVectorSubmodule Γ k) :
    ((scalarWeakInductionEquiv (Γ := Γ) (k := k)).symm F).val =
      fun τ ↦ F.val τ (scalarWeakBaseCoset Γ) := by
  change (scalarWeakBaseEvaluation F).val = _
  exact scalarWeakBaseEvaluation_apply F

/-- The kernel of the scalar right-coset representation is the normal core of `Γ`. -/
theorem scalarWeakCosetRepresentation_ker :
    (scalarWeakCosetRepresentation Γ).ker = Γ.normalCore :=
  Γ.rightCosetRepresentation_ker (R := ℂ)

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
    (Set.range (scalarWeakCosetRepresentation Γ)).Finite :=
  Γ.rightCosetRepresentation_finite_range (R := ℂ)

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

theorem scalarWeakInducedCoeff_def (f : ℍ → ℂ) (x : ScalarWeakRightCoset Γ) (n : ℤ) :
    scalarWeakInducedCoeff Γ k f x n =
      (UpperHalfPlane.laurentQExpansion Γ.strictLevel
        (f ∣[k] scalarWeakCosetRep Γ x)).coeff n := by
  simp [scalarWeakInducedCoeff]

/-- In the `SL₂(ℤ)` description of cusps, coordinatewise boundedness of the induced function is
equivalent to boundedness of the scalar function. -/
private theorem scalarWeakInduce_forall_isBoundedAtImInfty_iff {f : ℍ → ℂ} :
    (∀ (x : ScalarWeakRightCoset Γ) (g : SL(2, ℤ)),
      IsBoundedAtImInfty ((fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g)) ↔
        ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] g) := by
  constructor
  · intro h g
    simpa using h (scalarWeakBaseCoset Γ) g
  · intro h x g
    rw [scalarWeakInduce_coord, ← SlashAction.slash_mul]
    exact h _

/-- In the `SL₂(ℤ)` description of cusps, coordinatewise vanishing of the induced function is
equivalent to vanishing of the scalar function. -/
private theorem scalarWeakInduce_forall_isZeroAtImInfty_iff {f : ℍ → ℂ} :
    (∀ (x : ScalarWeakRightCoset Γ) (g : SL(2, ℤ)),
      IsZeroAtImInfty ((fun τ ↦ scalarWeakInduce Γ k f τ x) ∣[k] g)) ↔
        ∀ g : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] g) := by
  constructor
  · intro h g
    simpa using h (scalarWeakBaseCoset Γ) g
  · intro h x g
    rw [scalarWeakInduce_coord, ← SlashAction.slash_mul]
    exact h _

/-- The induced vector function is bounded at every cusp coordinatewise if and only if the scalar
function is bounded at every cusp, using Mathlib's native cusp predicate. -/
theorem scalarWeakInduce_isBoundedAt_iff {f : ℍ → ℂ} :
    (∀ (x : ScalarWeakRightCoset Γ) (c : OnePoint ℝ), IsCusp c 𝒮ℒ →
      c.IsBoundedAt (fun τ ↦ scalarWeakInduce Γ k f τ x) k) ↔
        ∀ (c : OnePoint ℝ), IsCusp c 𝒮ℒ → c.IsBoundedAt f k := by
  constructor
  · intro h c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _hg
    have hc' : IsCusp (mapGL ℝ g • OnePoint.infty) 𝒮ℒ :=
      isCusp_SL2Z_iff'.2 ⟨g, rfl⟩
    have hx := h (scalarWeakBaseCoset Γ) (mapGL ℝ g • OnePoint.infty) hc'
    have hbase : (fun τ ↦ scalarWeakInduce Γ k f τ (scalarWeakBaseCoset Γ)) = f := by
      funext τ
      exact scalarWeakInduce_base f τ
    simpa only [hbase] using (OnePoint.isBoundedAt_iff_forall_SL2Z hc').mp hx g rfl
  · intro h x c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _hg
    have hscalar : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] g) := by
      intro a
      have ha : IsCusp (mapGL ℝ a • OnePoint.infty) 𝒮ℒ :=
        isCusp_SL2Z_iff'.2 ⟨a, rfl⟩
      exact (OnePoint.isBoundedAt_iff_forall_SL2Z ha).mp (h _ ha) a rfl
    exact scalarWeakInduce_forall_isBoundedAtImInfty_iff.mpr hscalar x g

/-- The induced vector function vanishes at every cusp coordinatewise if and only if the scalar
function vanishes at every cusp, using Mathlib's native cusp predicate. -/
theorem scalarWeakInduce_isZeroAt_iff {f : ℍ → ℂ} :
    (∀ (x : ScalarWeakRightCoset Γ) (c : OnePoint ℝ), IsCusp c 𝒮ℒ →
      c.IsZeroAt (fun τ ↦ scalarWeakInduce Γ k f τ x) k) ↔
        ∀ (c : OnePoint ℝ), IsCusp c 𝒮ℒ → c.IsZeroAt f k := by
  constructor
  · intro h c hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro g _hg
    have hc' : IsCusp (mapGL ℝ g • OnePoint.infty) 𝒮ℒ :=
      isCusp_SL2Z_iff'.2 ⟨g, rfl⟩
    have hx := h (scalarWeakBaseCoset Γ) (mapGL ℝ g • OnePoint.infty) hc'
    have hbase : (fun τ ↦ scalarWeakInduce Γ k f τ (scalarWeakBaseCoset Γ)) = f := by
      funext τ
      exact scalarWeakInduce_base f τ
    simpa only [hbase] using (OnePoint.isZeroAt_iff_forall_SL2Z hc').mp hx g rfl
  · intro h x c hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro g _hg
    have hscalar : ∀ g : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] g) := by
      intro a
      have ha : IsCusp (mapGL ℝ a • OnePoint.infty) 𝒮ℒ :=
        isCusp_SL2Z_iff'.2 ⟨a, rfl⟩
      exact (OnePoint.isZeroAt_iff_forall_SL2Z ha).mp (h _ ha) a rfl
    exact scalarWeakInduce_forall_isZeroAtImInfty_iff.mpr hscalar x g

/-- One exponential rate controls every coordinate and every slash of the induced function. -/
theorem scalarWeakInduce_exists_forall_isBigO_exp [Γ.FiniteIndex] {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) : ∃ C : ℝ,
      ∀ (x : ScalarWeakRightCoset Γ) (g : SL(2, ℤ)),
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

/-- Every operator in the scalar right-coset representation has finite order when `Γ` has finite
index. -/
theorem scalarWeakCosetRepresentation_isOfFinOrder [Γ.FiniteIndex] (g : SL(2, ℤ)) :
    IsOfFinOrder (scalarWeakCosetRepresentation Γ g) := by
  let _ := Γ.fintypeQuotientOfFiniteIndex
  let : Fintype (ScalarWeakRightCoset Γ) := QuotientGroup.fintypeQuotientRightRel
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (Γ.rightCosetPerm g))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow]
  ext v x
  simp only [scalarWeakCosetRepresentation_apply, one_apply_eq_self]
  rw [Γ.rightCosetPerm_pow, hpow]
  rfl

/-- Every operator in the finite-image scalar right-coset representation is semisimple. -/
theorem scalarWeakCosetRepresentation_isSemisimple [Γ.FiniteIndex] (g : SL(2, ℤ)) :
    Module.End.IsSemisimple (scalarWeakCosetRepresentation Γ g) :=
  Module.End.isSemisimple_of_isOfFinOrder _
    (scalarWeakCosetRepresentation_isOfFinOrder g)

/-- Translation raised to the strict level acts as the identity. -/
theorem scalarWeakCosetRepresentation_T_pow_strictLevel_eq_one :
    (scalarWeakCosetRepresentation Γ ModularGroup.T) ^ Γ.strictLevel = 1 := by
  rw [← map_pow]
  apply MonoidHom.mem_ker.mp
  rw [scalarWeakCosetRepresentation_ker]
  exact Subgroup.strictLevel_dvd_iff_T_pow_mem_normalCore.mp dvd_rfl

end TauCeti
