/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Virasoro
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic

/-!
# Opposite conformal coefficients and the dual Virasoro action

The actual finite opposite coefficient of the conformal vector has original mode
1−m at output mode m+1, hence its transpose is the transpose of the original L(−m).
References: Huang, Lepowsky and Zhang, Logarithmic tensor category theory I,
arXiv:1012.4193, author pages 58–59 (2.59), (2.63), 61–62 (2.73)–(2.77),
and 66–68, Definition 2.32. Fedor Popov and Leonardo Rastelli, with Claude
(Anthropic), supplied the maintained contragredient comparison source.
Tau Ceti integration aided by Muse Spark and Codex.
-/

public section
noncomputable section
open scoped VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- The actual mode-two conformal self product vanishes. -/
theorem L_one_conformalVector_eq_zero : A.L 1 A.conformalVector = 0 := by
  simpa [L_def] using A.ncoeff_field_conformalVector_apply_conformalVector 2

/-- Every positive conformal descendant vanishes, independently of a grading bound. -/
theorem L_one_pow_succ_conformalVector_eq_zero (j : ℕ) :
    (A.L 1 ^ (j + 1)) A.conformalVector = 0 := by
  rw [pow_succ, mul_apply_eq_comp, A.L_one_conformalVector_eq_zero, map_zero]
end TauCeti.VertexOperatorAlgebraAxioms

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] {A : VertexOperatorAlgebraAxioms K V}
  (B : A.WeakModule M)


/-- The finite HLZ (2.59) coefficient of the conformal state at output mode m+1.
The conformal sign is (−1)² = 1; the source mode is 1−m−j. -/
def oppositeConformalCoefficient (q : ℕ) (m : ℤ) : Module.End K M :=
  ∑ j ∈ Finset.range q, (j.factorial : K)⁻¹ •
    (B.field ((A.L 1 ^ j) A.conformalVector))[[1 - m - (j : ℤ)]]

/-- Any positive cutoff gives the original signed Virasoro mode. -/
theorem oppositeConformalCoefficient_succ (q : ℕ) (m : ℤ) :
    B.oppositeConformalCoefficient (q + 1) m = B.L (-m) := by
  classical
  rw [oppositeConformalCoefficient, Finset.sum_eq_single 0]
  · simp [L_def, show (1 - m : ℤ) = -m + 1 by omega]
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [A.L_one_pow_succ_conformalVector_eq_zero]
  · simp

/-- Any valid cutoff, including zero for the zero conformal state, gives the same coefficient. -/
theorem oppositeConformalCoefficient_eq (q : ℕ) (m : ℤ)
    (hq : ∀ j : ℕ, q ≤ j → (A.L 1 ^ j) A.conformalVector = 0) :
    B.oppositeConformalCoefficient q m = B.L (-m) := by
  cases q with
  | zero =>
    have hω : A.conformalVector = 0 := by simpa using hq 0 (by omega)
    simp [oppositeConformalCoefficient, L_def, hω]
  | succ q => exact B.oppositeConformalCoefficient_succ q m

/-- The concrete conformal transpose on the full algebraic dual. -/
def oppositeDualL (m : ℤ) : Module.End K (Module.Dual K M) :=
  (B.oppositeConformalCoefficient 1 m).dualMap

/-- The operator is the transpose of the original L(−m). -/
theorem oppositeDualL_eq (m : ℤ) : B.oppositeDualL m = (B.L (-m)).dualMap := by
  rw [oppositeDualL, B.oppositeConformalCoefficient_succ 0]

/-- The exact full-dual pairing, including m=0. -/
theorem oppositeDualL_apply (m : ℤ) (φ : Module.Dual K M) (x : M) :
    B.oppositeDualL m φ x = (φ : Module.Dual K M) (B.L (-m) x) := by
  rw [B.oppositeDualL_eq, LinearMap.dualMap_apply]

private def finiteWeightSupport (G : K → Submodule K M) (φ : Module.Dual K M) : Set K :=
  {h | ∃ x : M, x ∈ G h ∧ φ x ≠ 0}

private def finiteWeightDual (G : K → Submodule K M) : Submodule K (Module.Dual K M) where
  carrier := {φ | (finiteWeightSupport G φ).Finite}
  zero_mem' := by simp [finiteWeightSupport]
  add_mem' := by
    intro φ ψ hφ hψ
    apply (hφ.union hψ).subset
    rintro h ⟨x, hx, hneq⟩
    by_cases hφx : φ x = 0
    · right
      exact ⟨x, hx, by simpa [hφx] using hneq⟩
    · exact Or.inl ⟨x, hx, hφx⟩
  smul_mem' := by
    intro c φ hφ
    apply hφ.subset
    rintro h ⟨x, hx, hneq⟩
    exact ⟨x, hx, fun hzero ↦ hneq (by simp [hzero])⟩

omit [CharZero K] in
private theorem transpose_mem_finiteWeightDual (G : K → Submodule K M) (T : Module.End K M)
    (d : K) (hT : ∀ h, Set.MapsTo T (G h) (G (h + d)))
    (φ : Module.Dual K M) (hφ : φ ∈ finiteWeightDual G) :
    T.dualMap φ ∈ finiteWeightDual G := by
  have hfinite : (finiteWeightSupport G φ).Finite := hφ
  apply (hfinite.preimage (f := fun a : K ↦ a + d) (fun a _ b _ hab ↦ add_right_cancel hab)).subset
  rintro h ⟨x, hx, hneq⟩
  exact ⟨T x, hT h hx, hneq⟩

omit [CharZero K] in
private theorem transpose_shift_finiteWeightSupport (G : K → Submodule K M) (T : Module.End K M)
    (d h : K) (hT : ∀ a, Set.MapsTo T (G a) (G (a + d)))
    (φ : Module.Dual K M) (hφ : finiteWeightSupport G φ ⊆ {h}) :
    finiteWeightSupport G (T.dualMap φ) ⊆ {h - d} := by
  rintro a ⟨x, hx, hneq⟩
  have he : a + d = h := hφ ⟨T x, hT a hx, hneq⟩
  exact (eq_sub_iff_add_eq).mpr he

omit [CharZero K] in
private theorem transpose_virasoro (L : ℤ → Module.End K M) (c : K)
    (hVir : ∀ m n : ℤ, ⁅L m, L n⁆ = ((m : K) - n) • L (m + n) +
      (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * c) •
        (1 : Module.End K M) else 0)) (m n : ℤ) :
    ⁅(L (-m)).dualMap, (L (-n)).dualMap⁆ =
      ((m : K) - n) • (L (-(m + n))).dualMap +
        (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * c) •
          (1 : Module.End K (Module.Dual K M)) else 0) := by
  have htranspose : ⁅(L (-m)).dualMap, (L (-n)).dualMap⁆ =
      -Module.Dual.transpose (⁅L (-m), L (-n)⁆) := by
    change (L (-m)).dualMap.comp (L (-n)).dualMap -
      (L (-n)).dualMap.comp (L (-m)).dualMap =
        -Module.Dual.transpose ((L (-m)).comp (L (-n)) - (L (-n)).comp (L (-m)))
    rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap]
    change Module.Dual.transpose ((L (-n)).comp (L (-m))) -
      Module.Dual.transpose ((L (-m)).comp (L (-n))) = _
    rw [map_sub]
    abel
  rw [htranspose]
  ext φ x
  have h := congrArg φ (LinearMap.congr_fun (hVir (-m) (-n)) x)
  have hsum : -m + -n = -(m + n) := by omega
  have hcoeff : (((-m : ℤ) : K) - (-n : ℤ)) = -((m : K) - n) := by push_cast; ring
  have hcentral : ((((-m : ℤ) : K) ^ 3 - (-m : ℤ)) / 12 * c) =
      -(((m : K) ^ 3 - m) / 12 * c) := by push_cast; ring
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_add, map_smul] at h
  simp only [LinearMap.neg_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.dualMap_apply]
  by_cases hmn : m + n = 0
  · simp only [hsum, hmn, neg_zero, ite_true, LinearMap.smul_apply,
      one_apply_eq_self, hcoeff, hcentral, neg_smul] at h ⊢
    simp only [LinearMap.neg_apply, map_neg, LinearMap.smul_apply, map_smul,
      one_apply_eq_self] at h
    rw [h]
    module
  · simp only [hsum, neg_eq_zero, hmn, ite_false, LinearMap.zero_apply,
      map_zero, add_zero, hcoeff, neg_smul] at h ⊢
    rw [h]
    module

/-- The full-dual Virasoro relation retains the original central charge. -/
theorem lie_oppositeDualL (m n : ℤ) :
    ⁅B.oppositeDualL m, B.oppositeDualL n⁆ = ((m : K) - n) • B.oppositeDualL (m + n) +
      (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * A.centralCharge) •
        (1 : Module.End K (Module.Dual K M)) else 0) := by
  simpa only [B.oppositeDualL_eq] using transpose_virasoro B.L A.centralCharge B.lie_L m n

/-- Every original signed Virasoro mode shifts each actual generalized L(0) space. -/
theorem mapsTo_genEigenspace_L_neg (m : ℤ) (h : K) (k : ℕ∞) :
    Set.MapsTo (B.L (-m)) ((B.L 0).genEigenspace h k)
      ((B.L 0).genEigenspace (h + (m : K)) k) := by
  have hT : (B.L 0).comp (B.L (-m)) =
      (B.L (-m)).comp (B.L 0) + (m : K) • B.L (-m) := by
    have hc := B.lie_L 0 (-m)
    simp [Ring.lie_def] at hc
    change B.L 0 * B.L (-m) = B.L (-m) * B.L 0 + (m : K) • B.L (-m)
    exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)
  have hc : (B.L 0 - (h + (m : K)) • 1).comp (B.L (-m)) =
      (B.L (-m)).comp (B.L 0 - h • 1) := by
    ext x
    have he := LinearMap.congr_fun hT x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at he
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul]
    rw [he]
    module
  simpa only [Module.End.genEigenspace, zero_smul, sub_zero] using
    Module.End.mapsTo_genEigenspace_of_comp (B.L (-m)) hc 0 k

/-- The same shift on the actual ordinary weight spaces. -/
theorem mapsTo_weightSpace_L_neg (m : ℤ) (h : K) :
    Set.MapsTo (B.L (-m)) (B.weightSpace h) (B.weightSpace (h + (m : K))) :=
  by simpa only [weightSpace_def] using B.mapsTo_genEigenspace_L_neg m h 1

/-- Functionals with finite support on the actual maximal generalized L(0) spaces. -/
def generalizedRestrictedDual : Submodule K (Module.Dual K M) :=
  finiteWeightDual ((B.L 0).maxGenEigenspace)

/-- Functionals with finite support on the actual ordinary L(0) spaces. -/
def ordinaryRestrictedDual : Submodule K (Module.Dual K M) :=
  finiteWeightDual B.weightSpace

-- Name the inherited group instances so nested endomorphism inference can find them.
/-- The inherited additive group on the generalized restricted carrier. -/
instance instAddCommGroupGeneralizedRestrictedDual : AddCommGroup B.generalizedRestrictedDual :=
  inferInstance
/-- The inherited additive group on the ordinary restricted carrier. -/
instance instAddCommGroupOrdinaryRestrictedDual : AddCommGroup B.ordinaryRestrictedDual :=
  inferInstance

/-- The generalized carrier uses finite weight support, without a uniform depth bound. -/
theorem mem_generalizedRestrictedDual_iff (φ : Module.Dual K M) :
    φ ∈ B.generalizedRestrictedDual ↔
      {h | ∃ x : M, x ∈ (B.L 0).maxGenEigenspace h ∧ φ x ≠ 0}.Finite := Iff.rfl

/-- The ordinary carrier uses the actual L(0) eigenspaces. -/
theorem mem_ordinaryRestrictedDual_iff (φ : Module.Dual K M) :
    φ ∈ B.ordinaryRestrictedDual ↔
      {h | ∃ x : M, x ∈ B.weightSpace h ∧ φ x ≠ 0}.Finite := Iff.rfl

/-- The concrete transpose preserves finite generalized weight support. -/
theorem oppositeDualL_mem_generalizedRestrictedDual (m : ℤ) (φ : Module.Dual K M)
    (hφ : φ ∈ B.generalizedRestrictedDual) : B.oppositeDualL m φ ∈ B.generalizedRestrictedDual := by
  rw [B.oppositeDualL_eq]
  exact transpose_mem_finiteWeightDual ((B.L 0).maxGenEigenspace) (B.L (-m)) (m : K)
    (fun h ↦ B.mapsTo_genEigenspace_L_neg m h ⊤) φ hφ

/-- The concrete transpose preserves finite ordinary weight support. -/
theorem oppositeDualL_mem_ordinaryRestrictedDual (m : ℤ) (φ : Module.Dual K M)
    (hφ : φ ∈ B.ordinaryRestrictedDual) : B.oppositeDualL m φ ∈ B.ordinaryRestrictedDual := by
  rw [B.oppositeDualL_eq]
  exact transpose_mem_finiteWeightDual B.weightSpace (B.L (-m)) (m : K)
    (fun h ↦ B.mapsTo_weightSpace_L_neg m h) φ hφ

/-- Restrict the checked concrete operator to finite generalized support. -/
def generalizedRestrictedL (m : ℤ) : Module.End K B.generalizedRestrictedDual :=
  (B.oppositeDualL m).restrict (B.oppositeDualL_mem_generalizedRestrictedDual m)

/-- Restrict the checked concrete operator to finite ordinary support. -/
def ordinaryRestrictedL (m : ℤ) : Module.End K B.ordinaryRestrictedDual :=
  (B.oppositeDualL m).restrict (B.oppositeDualL_mem_ordinaryRestrictedDual m)

/-- The restricted generalized operator has exactly the full-dual pairing. -/
theorem generalizedRestrictedL_apply (m : ℤ) (φ : B.generalizedRestrictedDual) (x : M) :
    (B.generalizedRestrictedL m φ : Module.Dual K M) x = (φ : Module.Dual K M) (B.L (-m) x) := by
  change B.oppositeDualL m φ x = _
  exact B.oppositeDualL_apply m φ x

/-- The restricted ordinary operator has exactly the full-dual pairing. -/
theorem ordinaryRestrictedL_apply (m : ℤ) (φ : B.ordinaryRestrictedDual) (x : M) :
    (B.ordinaryRestrictedL m φ : Module.Dual K M) x = (φ : Module.Dual K M) (B.L (-m) x) := by
  change B.oppositeDualL m φ x = _
  exact B.oppositeDualL_apply m φ x

/-- All Virasoro laws descend to the generalized restricted carrier. -/
theorem lie_generalizedRestrictedL (m n : ℤ) :
    ⁅B.generalizedRestrictedL m, B.generalizedRestrictedL n⁆ =
      ((m : K) - n) • B.generalizedRestrictedL (m + n) +
        (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * A.centralCharge) •
          (1 : Module.End K B.generalizedRestrictedDual) else 0) := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  have h := LinearMap.congr_fun (B.lie_oppositeDualL m n) (φ : Module.Dual K M)
  split_ifs at h ⊢ <;> simpa [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    one_apply_eq_self, generalizedRestrictedL, LinearMap.restrict_apply] using h

/-- All Virasoro laws descend to the ordinary restricted carrier. -/
theorem lie_ordinaryRestrictedL (m n : ℤ) :
    ⁅B.ordinaryRestrictedL m, B.ordinaryRestrictedL n⁆ =
      ((m : K) - n) • B.ordinaryRestrictedL (m + n) +
        (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * A.centralCharge) •
          (1 : Module.End K B.ordinaryRestrictedDual) else 0) := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  have h := LinearMap.congr_fun (B.lie_oppositeDualL m n) (φ : Module.Dual K M)
  split_ifs at h ⊢ <;> simpa [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    one_apply_eq_self, ordinaryRestrictedL, LinearMap.restrict_apply] using h

/-- A functional supported at generalized weight h is sent to weight h−m. -/
theorem oppositeDualL_generalized_support_shift (m : ℤ) (h : K) (φ : Module.Dual K M)
    (hφ : {a | ∃ x : M, x ∈ (B.L 0).maxGenEigenspace a ∧ φ x ≠ 0} ⊆ {h}) :
    {a | ∃ x : M, x ∈ (B.L 0).maxGenEigenspace a ∧ B.oppositeDualL m φ x ≠ 0} ⊆
      {h - (m : K)} := by
  rw [B.oppositeDualL_eq]
  exact transpose_shift_finiteWeightSupport ((B.L 0).maxGenEigenspace) (B.L (-m))
    (m : K) h (fun a ↦ B.mapsTo_genEigenspace_L_neg m a ⊤) φ hφ

/-- A functional supported at ordinary weight h is sent to weight h−m. -/
theorem oppositeDualL_ordinary_support_shift (m : ℤ) (h : K) (φ : Module.Dual K M)
    (hφ : {a | ∃ x : M, x ∈ B.weightSpace a ∧ φ x ≠ 0} ⊆ {h}) :
    {a | ∃ x : M, x ∈ B.weightSpace a ∧ B.oppositeDualL m φ x ≠ 0} ⊆ {h - (m : K)} := by
  rw [B.oppositeDualL_eq]
  exact transpose_shift_finiteWeightSupport B.weightSpace (B.L (-m)) (m : K) h
    (fun a ↦ B.mapsTo_weightSpace_L_neg m a) φ hφ

/-- With exhaustive ordinary spaces, the concrete zero mode has eigenvalue h on its h-dual. -/
theorem oppositeDualL_zero_eq_smul (hex : ⨆ a, B.weightSpace a = ⊤) (h : K)
    (φ : Module.Dual K M)
    (hφ : {a | ∃ x : M, x ∈ B.weightSpace a ∧ φ x ≠ 0} ⊆ {h}) :
    B.oppositeDualL 0 φ = h • φ := by
  have hk : (⨆ a, B.weightSpace a) ≤ LinearMap.ker (B.oppositeDualL 0 φ - h • φ) := by
    apply iSup_le
    intro a x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, B.oppositeDualL_apply,
      neg_zero, B.mem_weightSpace_iff.mp hx, map_smul, LinearMap.smul_apply]
    by_cases ha : a = h
    · rw [ha, sub_self]
    · have hz : φ x = 0 := by
        by_contra hn
        exact ha (hφ ⟨x, hx, hn⟩)
      rw [hz, smul_zero, smul_zero, sub_self]
  rw [hex] at hk
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (eq_top_iff.mpr hk))

end TauCeti.FormalVertexAxioms.WeakModule

