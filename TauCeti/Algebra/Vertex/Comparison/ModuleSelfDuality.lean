/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu (jcguu95@gmail.com)
-/
module

/- AI assistance: aided by Muse Spark and Codex -/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import TauCeti.Algebra.Vertex.Conformal.SelfProduct
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic

/-!
# Invariant forms on ordinary vertex-operator modules

The opposite-coordinate pairing uses the actual weight spaces of an ordinary module.
We use the finite coefficient expansion described in Popov and Rastelli with Claude,
*Vertex Operator Algebras in Lean*, v1.1, Definition 12.29, pp. 598–599.
The form comparison follows the weightwise method of
[the maintained Lean VOA development][lean-voa-self-dual].

[lean-voa-self-dual]: https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Contragredient/Modules/SelfDualContragredient.lean
-/

public section

open scoped VertexOperator

open scoped BigOperators DirectSum

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {A : VertexOperatorAlgebraAxioms ℂ V} (B : A.WeakModule M)

/-- The direct sum of the duals of the actual weight spaces. -/
abbrev RestrictedWeightDual :=
  ⨁ α : ℂ, Module.Dual ℂ (B.weightSpace α)

open Classical in
/-- Evaluate a restricted weight functional on the corresponding coordinates of a vector. -/
def restrictedWeightPairing (hB : DirectSum.IsInternal B.weightSpace) :
    B.RestrictedWeightDual →ₗ[ℂ] Module.Dual ℂ M :=
  letI := hB.chooseDecomposition
  DirectSum.toModule ℂ ℂ (Module.Dual ℂ M) fun α ↦
    (homogeneousProj B.weightSpace α).dualMap

open Classical in
/-- Evaluating a dual coordinate applies it to the matching projection. -/
@[simp]
theorem restrictedWeightPairing_lof (hB : DirectSum.IsInternal B.weightSpace) (α : ℂ)
    (f : Module.Dual ℂ (B.weightSpace α)) (x : M) :
    letI := hB.chooseDecomposition
    B.restrictedWeightPairing hB
      (DirectSum.lof ℂ ℂ (fun γ ↦ Module.Dual ℂ (B.weightSpace γ)) α f) x =
    f (homogeneousProj B.weightSpace α x) := by
  rw [restrictedWeightPairing, DirectSum.toModule_lof, LinearMap.dualMap_apply]

/-- Evaluation on a homogeneous vector uses only its own weight coordinate. -/
theorem restrictedWeightPairing_apply_weightSpace (hB : DirectSum.IsInternal B.weightSpace) (α : ℂ)
    (f : B.RestrictedWeightDual) (x : B.weightSpace α) :
    B.restrictedWeightPairing hB f x.val = f α x := by
  classical
  let := hB.chooseDecomposition
  refine DirectSum.induction_on f ?_ ?_ ?_
  · simp
  · intro γ g
    by_cases h : γ = α
    · subst γ
      rw [← DirectSum.lof_eq_of ℂ, B.restrictedWeightPairing_lof,
        homogeneousProj_apply_of_mem B.weightSpace x.property]
      simp [DirectSum.lof_eq_of]
    · rw [← DirectSum.lof_eq_of ℂ, B.restrictedWeightPairing_lof,
        homogeneousProj_apply_of_mem_ne B.weightSpace x.property (Ne.symm h), map_zero]
      change 0 = (DFinsupp.single (β := fun i ↦ Module.Dual ℂ (B.weightSpace i)) γ g α) x
      rw [DFinsupp.single_eq_of_ne (Ne.symm h), LinearMap.zero_apply]
  · intro f g hf hg
    change _ = ((f α + g α) x)
    simp [hf, hg]

/-- Evaluation on weight vectors determines a restricted weight functional. -/
theorem restrictedWeightPairing_injective (hB : DirectSum.IsInternal B.weightSpace) :
    Function.Injective (B.restrictedWeightPairing hB) := by
  classical
  intro f g h
  apply DFinsupp.ext
  intro α
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h x.val
  simpa only [B.restrictedWeightPairing_apply_weightSpace hB] using hx

/-- Restricted weight functionals separate ordinary module vectors. -/
theorem restrictedWeightPairing_separates (hB : DirectSum.IsInternal B.weightSpace) {x y : M}
    (h : ∀ f : B.RestrictedWeightDual,
      B.restrictedWeightPairing hB f x = B.restrictedWeightPairing hB f y) : x = y := by
  classical
  let := hB.chooseDecomposition
  apply (DirectSum.decomposeLinearEquiv B.weightSpace).injective
  apply DFinsupp.ext
  intro α
  change DirectSum.decompose B.weightSpace x α = DirectSum.decompose B.weightSpace y α
  rw [← homogeneousProj_apply, ← homogeneousProj_apply]
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro f
  change f (homogeneousProj B.weightSpace α x) = f (homogeneousProj B.weightSpace α y)
  simpa only [B.restrictedWeightPairing_lof hB] using
    h (DirectSum.lof ℂ ℂ (fun γ ↦ Module.Dual ℂ (B.weightSpace γ)) α f)

/-- A cutoff bounds the nonzero powers of the positive Virasoro mode on a state. -/
abbrev IsOppositeModeCutoff (a : V) (q : ℕ) : Prop :=
  ∀ j : ℕ, q ≤ j → (A.L 1 ^ j) a = 0

private theorem exists_uniformOppositeModeCutoff (d : ℤ) :
    ∃ q, ∀ a ∈ A.grading d, IsOppositeModeCutoff (A := A) a q := by
  obtain ⟨b, hb⟩ := A.grading_bounded_below
  refine ⟨(d - b + 1).toNat, fun a ha j hj ↦ ?_⟩
  have hL : (A.L 1).IsHomogeneous A.grading A.grading (-1 : ℤ) := by
    simpa [A.L_def] using (A.hasWeight_field A.conformalVector_mem_grading_two).isHomogeneous 2
  have hw : (A.L 1 ^ j) a ∈ A.grading (d - (j : ℤ)) := by
    simpa [nsmul_eq_mul, sub_eq_add_neg] using (hL.pow j).map_mem ha
  rwa [hb _ (by omega), Submodule.mem_bot] at hw

/-- A homogeneous state has a cutoff, using the actual lower grading bound. -/
theorem exists_oppositeModeCutoff {d : ℤ} {a : V} (ha : a ∈ A.grading d) :
    ∃ q : ℕ, IsOppositeModeCutoff (A := A) a q := by
  obtain ⟨q, hq⟩ := exists_uniformOppositeModeCutoff (A := A) d
  exact ⟨q, hq a ha⟩

/-- The opposite coefficient on all states, defined by linear extension from the VOA grading. -/
def oppositeMode (n : ℤ) : V →ₗ[ℂ] Module.End ℂ M :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.homogeneousExtend A.grading fun d ↦
    ((-1 : ℂ) ^ d • ∑ j ∈ Finset.range (exists_uniformOppositeModeCutoff (A := A) d).choose,
      ((j.factorial : ℂ)⁻¹) •
        (LinearMap.proj (2 * d - n - 2 - j)).comp
          (VertexOperator.ncoeff.comp (B.field.comp (A.L 1 ^ j)))).comp (A.grading d).subtype

/-- On a homogeneous state the opposite mode is the finite opposite-coordinate coefficient
at any valid cutoff. The weight can be any integer. -/
theorem oppositeMode_of_mem (n : ℤ) {d : ℤ} {a : V} (ha : a ∈ A.grading d)
    {q : ℕ} (hq : IsOppositeModeCutoff (A := A) a q) :
    B.oppositeMode n a = (-1 : ℂ) ^ d • ∑ j ∈ Finset.range q,
      ((j.factorial : ℂ)⁻¹) • (B.field ((A.L 1 ^ j) a))[[2 * d - n - 2 - j]] := by
  let := A.isInternal_grading.chooseDecomposition
  rw [oppositeMode, DirectSum.homogeneousExtend_of_mem A.grading _ ha]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Submodule.subtype_apply, LinearMap.proj_apply]
  congr 1
  let r := (exists_uniformOppositeModeCutoff (A := A) d).choose
  have hr : IsOppositeModeCutoff (A := A) a r :=
    (exists_uniformOppositeModeCutoff (A := A) d).choose_spec a ha
  let coeff (j : ℕ) : Module.End ℂ M :=
    ((j.factorial : ℂ)⁻¹) • (B.field ((A.L 1 ^ j) a))[[2 * d - n - 2 - j]]
  change (∑ j ∈ Finset.range r, coeff j) = ∑ j ∈ Finset.range q, coeff j
  have enlarge {i : ℕ} (hi : IsOppositeModeCutoff (A := A) a i) (hi' : i ≤ max r q) :
      (∑ j ∈ Finset.range i, coeff j) = ∑ j ∈ Finset.range (max r q), coeff j := by
    refine Finset.sum_subset (Finset.range_mono hi') ?_
    intro j _ hj
    have hij : i ≤ j := Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))
    simp [coeff, hi j hij]
  exact (enlarge hr (le_max_left r q)).trans (enlarge hq (le_max_right r q)).symm

private theorem oppositeMode_conformalVector_one :
    B.oppositeMode 1 A.conformalVector = B.L 0 := by
  have homega : A.L 1 A.conformalVector = 0 := by
    simpa [A.L_def] using A.ncoeff_field_conformalVector_apply_conformalVector 2
  have hcut : IsOppositeModeCutoff (A := A) A.conformalVector 1 := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [pow_succ, mul_apply_eq_comp, homega, map_zero]
  rw [B.oppositeMode_of_mem 1 A.conformalVector_mem_grading_two hcut]
  norm_num [L_def, Finset.sum_range_one]

/-- A supplied weak action on the restricted dual is paired with the opposite modes. -/
abbrev HasOppositeModePairing (hB : DirectSum.IsInternal B.weightSpace)
    (D : A.WeakModule B.RestrictedWeightDual) : Prop :=
  ∀ (a : V) (n : ℤ) (f : B.RestrictedWeightDual) (x : M),
    B.restrictedWeightPairing hB (((D.field a)[[n]]) f) x =
      B.restrictedWeightPairing hB f (B.oppositeMode n a x)

/-- Checking the opposite-coordinate identity at one valid cutoff per homogeneous
state and index supplies the paired action criterion on all states. -/
theorem HasOppositeModePairing.of_homogeneous {hB : DirectSum.IsInternal B.weightSpace}
    {D : A.WeakModule B.RestrictedWeightDual}
    (h : ∀ (d : ℤ) (a : V), a ∈ A.grading d → ∀ (n : ℤ), ∃ q : ℕ,
      IsOppositeModeCutoff (A := A) a q ∧ ∀ f x,
        B.restrictedWeightPairing hB (((D.field a)[[n]]) f) x =
          B.restrictedWeightPairing hB f (((-1 : ℂ) ^ d • ∑ j ∈ Finset.range q,
            ((j.factorial : ℂ)⁻¹) • (B.field ((A.L 1 ^ j) a))[[2 * d - n - 2 - j]]) x)) :
    B.HasOppositeModePairing hB D := by
  intro a n f x
  have ha : a ∈ ⨆ d, A.grading d := by
    rw [A.isInternal_grading.submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction A.grading
    (motive := fun a ↦ B.restrictedWeightPairing hB (((D.field a)[[n]]) f) x =
      B.restrictedWeightPairing hB f (B.oppositeMode n a x)) ha ?_ (by simp) ?_
  · intro d a ha
    obtain ⟨q, hq, hpair⟩ := h d a ha n
    rw [B.oppositeMode_of_mem n ha hq]
    exact hpair f x
  · intro a b ha hb
    simp only [map_add, Pi.add_apply, LinearMap.add_apply, ha, hb]

/-- A bilinear form satisfying the opposite-mode identity and having zero left radical.
Invariance at the conformal state gives orthogonality of distinct weights. -/
@[ext]
structure InvariantWeightForm where
  /-- The form, with the first variable mapped to its weightwise functional. -/
  form : M →ₗ[ℂ] Module.Dual ℂ M
  /-- The opposite-mode identity for every state and every mode. -/
  invariant : ∀ (a : V) (n : ℤ) (x y : M),
    form (((B.field a)[[n]]) x) y = form x (B.oppositeMode n a y)
  /-- The left radical is zero. -/
  left_separates : ∀ x : M, (∀ y, form x y = 0) → x = 0

namespace InvariantWeightForm

variable {B} (F : B.InvariantWeightForm)

/-- The conformal mode makes distinct weight spaces orthogonal for an invariant form. -/
theorem orthogonal {α γ : ℂ} (x : B.weightSpace α) (y : B.weightSpace γ)
    (h : α ≠ γ) : F.form x.val y.val = 0 := by
  have hadj := F.invariant A.conformalVector 1 x.val y.val
  rw [B.oppositeMode_conformalVector_one] at hadj
  have hzero : B.L 0 = (B.field A.conformalVector)[[1]] := by
    simpa only [zero_add] using B.L_def 0
  rw [← hzero] at hadj
  rw [mem_weightSpace_iff.mp x.property, mem_weightSpace_iff.mp y.property,
    map_smul, LinearMap.smul_apply, map_smul] at hadj
  change α * F.form x.val y.val = γ * F.form x.val y.val at hadj
  exact (mul_eq_zero.mp (show (α - γ) * F.form x.val y.val = 0 by
    rw [sub_mul, hadj, sub_self])).resolve_left (sub_ne_zero.mpr h)

/-- Restrict both variables of the form to one weight space. -/
def weightForm (α : ℂ) : B.weightSpace α →ₗ[ℂ] Module.Dual ℂ (B.weightSpace α) :=
  ((B.weightSpace α).subtype.dualMap.comp F.form).comp (B.weightSpace α).subtype

open Classical in
/-- The finite direct sum of the weightwise form maps, applied to the ordinary decomposition. -/
def toRestrictedDual (hB : DirectSum.IsInternal B.weightSpace) : M →ₗ[ℂ] B.RestrictedWeightDual :=
  letI := hB.chooseDecomposition
  DirectSum.homogeneousExtend B.weightSpace fun α ↦
    (DirectSum.lof ℂ ℂ (fun γ ↦ Module.Dual ℂ (B.weightSpace γ)) α).comp (F.weightForm α)

/-- The representative of a homogeneous vector is supported in its weight coordinate. -/
theorem toRestrictedDual_of_mem (hB : DirectSum.IsInternal B.weightSpace) {α : ℂ}
    (x : B.weightSpace α) :
    F.toRestrictedDual hB x.val =
      DirectSum.lof ℂ ℂ (fun γ ↦ Module.Dual ℂ (B.weightSpace γ)) α (F.weightForm α x) := by
  classical
  let := hB.chooseDecomposition
  rw [toRestrictedDual, DirectSum.homogeneousExtend_of_mem B.weightSpace _ x.property]
  rfl

/-- The weightwise form map evaluates to the original form. -/
@[simp]
theorem restrictedWeightPairing_toRestrictedDual (hB : DirectSum.IsInternal B.weightSpace)
    (x y : M) :
    B.restrictedWeightPairing hB (F.toRestrictedDual hB x) y = F.form x y := by
  classical
  let := hB.chooseDecomposition
  have heq : (B.restrictedWeightPairing hB).comp (F.toRestrictedDual hB) = F.form := by
    apply DirectSum.decompose_lhom_ext₂ B.weightSpace B.weightSpace
    intro α γ a ha b hb
    change B.restrictedWeightPairing hB (F.toRestrictedDual hB a) b = F.form a b
    rw [F.toRestrictedDual_of_mem hB ⟨a, ha⟩, B.restrictedWeightPairing_lof]
    by_cases h : α = γ
    · subst γ
      rw [homogeneousProj_apply_of_mem B.weightSpace hb]
      rfl
    · rw [homogeneousProj_apply_of_mem_ne B.weightSpace hb (Ne.symm h), map_zero]
      exact (F.orthogonal ⟨a, ha⟩ ⟨b, hb⟩ h).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

/-- The left radical condition makes the restricted-dual map injective. -/
theorem toRestrictedDual_injective (hB : DirectSum.IsInternal B.weightSpace) :
    Function.Injective (F.toRestrictedDual hB) := by
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  apply F.left_separates x
  intro y
  rw [← F.restrictedWeightPairing_toRestrictedDual hB, hx, map_zero, LinearMap.zero_apply]

/-- The form gives an injective map on each weight space. -/
theorem weightForm_injective (hB : DirectSum.IsInternal B.weightSpace) (α : ℂ) :
    Function.Injective (F.weightForm α) := by
  intro x y h
  apply Subtype.ext
  apply F.toRestrictedDual_injective hB
  rw [F.toRestrictedDual_of_mem hB x, F.toRestrictedDual_of_mem hB y, h]

/-- Finite-dimensionality gives surjectivity on each weight space. -/
theorem weightForm_surjective (hB : DirectSum.IsInternal B.weightSpace) (α : ℂ)
    [FiniteDimensional ℂ (B.weightSpace α)] : Function.Surjective (F.weightForm α) := by
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp (F.weightForm_injective hB α)

/-- Each restricted functional has a preimage obtained from its finite support. -/
theorem toRestrictedDual_surjective (hB : DirectSum.IsInternal B.weightSpace)
    (hfin : ∀ α, FiniteDimensional ℂ (B.weightSpace α)) :
    Function.Surjective (F.toRestrictedDual hB) := by
  classical
  intro f
  refine DirectSum.induction_on f ⟨0, map_zero _⟩ ?_ ?_
  · intro α g
    let := hfin α
    obtain ⟨x, rfl⟩ := F.weightForm_surjective hB α g
    simpa only [DirectSum.lof_eq_of] using
      Exists.intro x.val (F.toRestrictedDual_of_mem hB x)
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩

/-- Invariance intertwines every state mode on the original and the supplied dual action. -/
def toHom (hB : DirectSum.IsInternal B.weightSpace) {D : A.WeakModule B.RestrictedWeightDual}
    (hD : B.HasOppositeModePairing hB D) : Hom B D where
  toLinearMap := F.toRestrictedDual hB
  map_ncoeff_field_apply' a n x := by
    apply B.restrictedWeightPairing_injective hB
    apply LinearMap.ext
    intro y
    change B.restrictedWeightPairing hB (F.toRestrictedDual hB (((B.field a)[[n]]) x)) y =
      B.restrictedWeightPairing hB (((D.field a)[[n]]) (F.toRestrictedDual hB x)) y
    rw [F.restrictedWeightPairing_toRestrictedDual hB, hD a n,
      F.restrictedWeightPairing_toRestrictedDual hB]
    exact F.invariant a n x y

end InvariantWeightForm

/-- A bijective native morphism to the supplied weak action on the restricted dual. Its
inverse is also a weak-module morphism. -/
abbrev SelfContragredientIso (D : A.WeakModule B.RestrictedWeightDual) :=
  {f : Hom B D // Function.Bijective f}

namespace SelfContragredientIso

variable {B} {D : A.WeakModule B.RestrictedWeightDual} (e : B.SelfContragredientIso D)

/-- The inverse all-mode morphism, using the inverse of the underlying linear equivalence. -/
def inverse : Hom D B :=
  e.val.symmOfLinearEquiv (LinearEquiv.ofBijective e.val.toLinearMap e.property) rfl

/-- The inverse followed after the original map is the identity on the ordinary module. -/
@[simp]
theorem inverse_comp : e.inverse.comp e.val = Hom.id B :=
  e.val.symmOfLinearEquiv_comp _ rfl

/-- The original map followed after its inverse is the identity on the supplied dual module. -/
@[simp]
theorem comp_inverse : e.val.comp e.inverse = Hom.id D :=
  e.val.comp_symmOfLinearEquiv _ rfl

end SelfContragredientIso

variable {B}

/-- The opposite-coordinate pairing makes the dual zero Virasoro mode adjoint to that
on the original module. -/
theorem HasOppositeModePairing.pair_L_zero {hB : DirectSum.IsInternal B.weightSpace}
    {D : A.WeakModule B.RestrictedWeightDual} (hD : B.HasOppositeModePairing hB D)
    (f : B.RestrictedWeightDual) (x : M) :
    B.restrictedWeightPairing hB (D.L 0 f) x = B.restrictedWeightPairing hB f (B.L 0 x) := by
  have h := hD A.conformalVector 1 f x
  rw [B.oppositeMode_conformalVector_one] at h
  simpa only [D.L_def, zero_add] using h

namespace InvariantWeightForm

variable (F : B.InvariantWeightForm)

/-- A fully invariant orthogonal form with zero left radical determines an all-mode
isomorphism to the supplied dual action. -/
def toSelfContragredientIso (hB : DirectSum.IsInternal B.weightSpace)
    (hfin : ∀ α, FiniteDimensional ℂ (B.weightSpace α)) {D : A.WeakModule B.RestrictedWeightDual}
    (hD : B.HasOppositeModePairing hB D) : B.SelfContragredientIso D :=
  ⟨F.toHom hB hD, F.toRestrictedDual_injective hB, F.toRestrictedDual_surjective hB hfin⟩

/-- The underlying all-mode map is the weightwise representative of the form. -/
@[simp]
theorem toSelfContragredientIso_hom_apply (hB : DirectSum.IsInternal B.weightSpace)
    (hfin : ∀ α, FiniteDimensional ℂ (B.weightSpace α))
    {D : A.WeakModule B.RestrictedWeightDual} (hD : B.HasOppositeModePairing hB D)
    (x : M) : (F.toSelfContragredientIso hB hfin hD).val x = F.toRestrictedDual hB x := (rfl)

end InvariantWeightForm

namespace SelfContragredientIso

variable {D : A.WeakModule B.RestrictedWeightDual} (e : B.SelfContragredientIso D)

/-- The evaluation form obtained from a bijective native module morphism. -/
def pairingForm (hB : DirectSum.IsInternal B.weightSpace) : M →ₗ[ℂ] Module.Dual ℂ M :=
  (B.restrictedWeightPairing hB).comp e.val.toLinearMap

/-- The pulled-back bilinear form evaluates the image of the first vector on the second. -/
@[simp]
theorem pairingForm_apply (hB : DirectSum.IsInternal B.weightSpace) (x y : M) :
    e.pairingForm hB x y = B.restrictedWeightPairing hB (e.val x) y := (rfl)

/-- The evaluation form of an isomorphism is fully invariant, orthogonal, and separates
its first variable. -/
def toInvariantWeightForm (hB : DirectSum.IsInternal B.weightSpace)
    (hD : B.HasOppositeModePairing hB D) :
    B.InvariantWeightForm where
  form := e.pairingForm hB
  invariant a n x y := by
    rw [pairingForm_apply, pairingForm_apply, Hom.map_ncoeff_field_apply, hD a n]
  left_separates x hx := by
    apply e.property.injective
    apply B.restrictedWeightPairing_injective hB
    apply LinearMap.ext
    intro y
    simpa only [map_zero, LinearMap.zero_apply, pairingForm_apply] using hx y

/-- The evaluation form of an isomorphism also separates its second variable. -/
theorem pairingForm_right_separates (hB : DirectSum.IsInternal B.weightSpace) (y : M)
    (hy : ∀ x, e.pairingForm hB x y = 0) : y = 0 := by
  apply B.restrictedWeightPairing_separates hB
  intro f
  obtain ⟨x, rfl⟩ := e.property.surjective f
  simpa only [map_zero, pairingForm_apply] using hy x

end SelfContragredientIso

/-- Evaluation and taking weightwise functional representatives are mutually inverse. -/
def invariantWeightFormEquivSelfContragredientIso (hB : DirectSum.IsInternal B.weightSpace)
    (hfin : ∀ α, FiniteDimensional ℂ (B.weightSpace α))
    {D : A.WeakModule B.RestrictedWeightDual} (hD : B.HasOppositeModePairing hB D) :
    B.InvariantWeightForm ≃ B.SelfContragredientIso D where
  toFun F := F.toSelfContragredientIso hB hfin hD
  invFun e := e.toInvariantWeightForm hB hD
  left_inv F := by
    apply InvariantWeightForm.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact F.restrictedWeightPairing_toRestrictedDual hB x y
  right_inv e := by
    apply Subtype.ext
    apply Hom.ext
    intro x
    apply B.restrictedWeightPairing_injective hB
    apply LinearMap.ext
    intro y
    exact (e.toInvariantWeightForm hB hD).restrictedWeightPairing_toRestrictedDual hB x y

/-- A fully invariant orthogonal form with zero left radical also has zero right radical. -/
theorem InvariantWeightForm.right_separates (F : B.InvariantWeightForm)
    (hB : DirectSum.IsInternal B.weightSpace)
    (hfin : ∀ α, FiniteDimensional ℂ (B.weightSpace α)) (y : M)
    (hy : ∀ x, F.form x y = 0) : y = 0 := by
  apply B.restrictedWeightPairing_separates hB
  intro f
  obtain ⟨x, rfl⟩ := F.toRestrictedDual_surjective hB hfin f
  simpa only [map_zero, F.restrictedWeightPairing_toRestrictedDual hB] using hy x

end TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperatorAlgebraAxioms

open FormalVertexAxioms.WeakModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [HasUniqueDiv V]
  (A : VertexOperatorAlgebraAxioms ℂ V)

/-- Specialization to the native adjoint ordinary module. -/
def adjointSelfContragredientIso {D : A.WeakModule A.adjointWeakModule.RestrictedWeightDual}
    (hD : A.adjointWeakModule.HasOppositeModePairing A.isOrdinary_adjointWeakModule.isInternal D)
    (F : A.adjointWeakModule.InvariantWeightForm) : A.adjointWeakModule.SelfContragredientIso D :=
  F.toSelfContragredientIso A.isOrdinary_adjointWeakModule.isInternal
    A.isOrdinary_adjointWeakModule.finiteDimensional_weightSpace hD

end TauCeti.VertexOperatorAlgebraAxioms
