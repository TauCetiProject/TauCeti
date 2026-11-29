/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Parahoric
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Root.Lemma
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Halfway lattices of a Frobenius cycle

Scale each coefficient of a form by `w` to the depth of its exponent. A form belongs to all
halfway lattices if undoing this scaling and then applying any twisted translate and rescaling
still gives integral coefficients. The root lemma forces extra divisibility at coefficients
of large defect across the two blocks, even after translating by the Levi subgroup.

The scaling, lattice and estimate follow `New.FrobeniusCycle.depthScaling`, `allEdgesForms`
and `pow_dvd_letterRep_mulVec_of_mem_allEdgesForms` in
`grh/src/New/UpperBound/ElementaryDivisors/Edges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open Matrix MvPolynomial Finsupp TauCeti.GeneralLinear

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k n : ℕ}
  (T : FrobeniusCycle W R N)

/-- The diagonal matrix that scales the coefficient at `β` by `w ^ depth r β`. -/
noncomputable def depthScaling (k n r : ℕ) : Matrix (Exponent N k n) (Exponent N k n) R := by
  classical
  exact diagonal fun β ↦ T.w ^ T.depth r β.val

/-- The depth scaling matrix has diagonal entries `w ^ depth r β` and zero off the diagonal. -/
theorem depthScaling_eq_diagonal (r : ℕ) [DecidableEq (Exponent N k n)] :
    T.depthScaling k n r = diagonal (fun β ↦ T.w ^ T.depth r β.val) := by
  ext α β
  by_cases h : α = β <;> simp [depthScaling, h]

/-- The depth scaling multiplies each coefficient by the corresponding power of `w`. -/
@[simp] theorem depthScaling_mulVec (r : ℕ) (F : Exponent N k n → R) (β : Exponent N k n) :
    (T.depthScaling k n r *ᵥ F) β = T.w ^ T.depth r β.val * F β := by
  classical
  rw [depthScaling_eq_diagonal, mulVec_diagonal]

private theorem weight_eq_depth (r : ℕ) (β : Fin k × ZMod N →₀ ℕ) :
    weight (fun x ↦ if T.IsDeep r x then (1 : ℕ) else 0) β = T.depth r β := by
  simp only [depth_apply, Finsupp.weight_apply, nsmul_eq_mul, Nat.cast_id,
    mul_ite, mul_one, mul_zero]

/-- Translating a polynomial by the two-block Levi preserves homogeneity for the depth weight. -/
theorem isWeightedHomogeneous_twistedAction_of_mem_leviSubgroup {r m : ℕ}
    {g : GL (Fin k) W} (hg : g ∈ leviSubgroup (twoBlockLabel r) W)
    {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : IsWeightedHomogeneous (fun x ↦ if T.IsDeep r x then (1 : ℕ) else 0) f m) :
    IsWeightedHomogeneous (fun x ↦ if T.IsDeep r x then (1 : ℕ) else 0)
      (T.twistedAction g f) m := by
  let ω : Fin k × ZMod N → ℕ := fun x ↦ if T.IsDeep r x then 1 else 0
  rw [aeval_unique (T.twistedAction g)]
  apply hf.aeval
  rintro ⟨c, s⟩
  rw [Function.comp_apply, T.twistedAction_X]
  refine IsWeightedHomogeneous.sum _ _ _ fun b _ ↦ ?_
  by_cases hb : twoBlockLabel r b = twoBlockLabel r c
  · have hw : ω (b, s) = ω (c, s) :=
      if_congr ((T.twoBlockLabel_eq_iff_isDeep_iff r b c s).mp hb) rfl rfl
    rw [smul_eq_C_mul]
    have hterm : IsWeightedHomogeneous ω (C (T.letterMatrix s g b c) * X (b, s)) (ω (c, s)) := by
      rw [← hw]
      exact (isWeightedHomogeneous_X R ω (b, s)).C_mul _
    exact hterm
  · rw [T.letterMatrix_apply_eq_zero_of_mem_leviSubgroup hg s hb, zero_smul]
    exact isWeightedHomogeneous_zero R _ _

/-- The diagonal depth scaling commutes with the action of the two-block Levi subgroup. -/
theorem commute_depthScaling_letterRep {r : ℕ} {g : GL (Fin k) W}
    (hg : g ∈ leviSubgroup (twoBlockLabel r) W) :
    Commute (T.depthScaling k n r) (T.letterRep n g) := by
  classical
  rw [depthScaling_eq_diagonal]
  refine commute_diagonal_of_apply_eq_zero fun α β h ↦ ?_
  rw [T.letterRep_apply]
  have hmono := isWeightedHomogeneous_monomial _ β.val (1 : R) (T.weight_eq_depth r β.val)
  exact (T.isWeightedHomogeneous_twistedAction_of_mem_leviSubgroup hg hmono).coeff_eq_zero
    α.val (fun he ↦ h (congrArg (T.w ^ ·) ((T.weight_eq_depth r α.val).symm.trans he)))

/-- The submodule of forms in every halfway lattice. The witness `H` is the form before depth
scaling, multiplied by a common power of `w` to clear denominators. -/
noncomputable def allEdgesForms (k n r : ℕ) : Submodule R (Exponent N k n → R) where
  carrier := {F | ∃ m : ℕ, ∃ H : Exponent N k n → R,
    T.w ^ m • F = T.depthScaling k n r *ᵥ H ∧
      ∀ g : GL (Fin k) W, ∀ β, T.w ^ m ∣ (T.depthScaling k n r *ᵥ (T.letterRep n g *ᵥ H)) β}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro F G ⟨m, H, hF, hH⟩ ⟨l, J, hG, hJ⟩
    refine ⟨m + l, T.w ^ l • H + T.w ^ m • J, ?_, fun g β ↦ ?_⟩
    · rw [mulVec_add, mulVec_smul, mulVec_smul, smul_add, ← hF, ← hG, smul_smul, smul_smul,
        ← pow_add, ← pow_add, Nat.add_comm l m]
    · simpa only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        ((by simpa only [← pow_add, Nat.add_comm l m] using mul_dvd_mul_left (T.w ^ l) (hH g β)) :
          T.w ^ (m + l) ∣ T.w ^ l * (T.depthScaling k n r *ᵥ (T.letterRep n g *ᵥ H)) β).add
        (by simpa only [← pow_add] using mul_dvd_mul_left (T.w ^ m) (hJ g β))
  smul_mem' := by
    rintro c F ⟨m, H, hF, hH⟩
    refine ⟨m, c • H, ?_, fun g β ↦ ?_⟩
    · rw [mulVec_smul, ← hF, smul_comm]
    · simpa only [mulVec_smul, Pi.smul_apply, smul_eq_mul] using (hH g β).mul_left c

/-- Membership in the halfway lattice submodule, expressed with a common denominator. -/
theorem mem_allEdgesForms_iff {r : ℕ} {F : Exponent N k n → R} :
    F ∈ T.allEdgesForms k n r ↔ ∃ m : ℕ, ∃ H : Exponent N k n → R,
      T.w ^ m • F = T.depthScaling k n r *ᵥ H ∧
        ∀ g : GL (Fin k) W, ∀ β, T.w ^ m ∣ (T.depthScaling k n r *ᵥ (T.letterRep n g *ᵥ H)) β :=
  Iff.rfl

/-- Depth-scaled forms belong to all halfway lattices without clearing denominators. -/
theorem depthScaling_mulVec_mem_allEdgesForms (r : ℕ) (H : Exponent N k n → R) :
    T.depthScaling k n r *ᵥ H ∈ T.allEdgesForms k n r :=
  T.mem_allEdgesForms_iff.mpr ⟨0, H, by simp, by simp⟩

/-- The submodule of forms in all halfway lattices is stable under the two-block Levi. -/
theorem letterRep_mulVec_mem_allEdgesForms {r : ℕ} {F : Exponent N k n → R}
    (hF : F ∈ T.allEdgesForms k n r) {g : GL (Fin k) W}
    (hg : g ∈ leviSubgroup (twoBlockLabel r) W) :
    T.letterRep n g *ᵥ F ∈ T.allEdgesForms k n r := by
  obtain ⟨m, H, he, hdiv⟩ := T.mem_allEdgesForms_iff.mp hF
  refine T.mem_allEdgesForms_iff.mpr ⟨m, T.letterRep n g *ᵥ H, ?_, fun u β ↦ ?_⟩
  · rw [← mulVec_smul, he, mulVec_mulVec, mulVec_mulVec,
      (T.commute_depthScaling_letterRep (n := n) hg).eq]
  · rw [mulVec_mulVec H, ← map_mul]
    exact hdiv (u * g) β

/-- The real-valued weight that is one on deep variables and zero on the others. -/
private noncomputable def realDepthWeight (r : ℕ) (x : Fin k × ZMod N) : ℝ :=
  if T.IsDeep r x then 1 else 0

private theorem weight_realDepthWeight (r : ℕ) (α : Fin k × ZMod N →₀ ℕ) :
    weight (T.realDepthWeight r) α = T.depth r α := by
  simp [realDepthWeight, Finsupp.weight_apply, depth_apply, Finsupp.sum, apply_ite]

private theorem depth_weight_step {a a' : Fin k} {r : ℕ} (ha : (a : ℕ) < r) (ha' : r ≤ a')
    (s : ZMod N) : T.realDepthWeight r (T.posIndex a a' s, s) -
      T.realDepthWeight r (T.negIndex a a' s, s) = 1 := by
  cases hs : T.isEven s <;> simp [realDepthWeight, hs, ha, ha', not_lt.mpr ha', not_le.mpr ha]

private theorem mem_gaussFiltration_of_depthScaling_dvd {r m : ℕ} {H : Exponent N k n → R}
    (hH : ∀ β, T.w ^ m ∣ (T.depthScaling k n r *ᵥ H) β) (hw : IsLeftRegular T.w) :
    formToMvPolynomial H ∈ gaussFiltration (adicFiltration T.w) (T.realDepthWeight r) m := by
  refine mem_gaussFiltration_iff.mpr fun α ↦ ?_
  rw [mem_adicFiltration_iff, T.weight_realDepthWeight]
  by_cases hdepth : T.depth r α ≤ m
  · rw [← Nat.cast_sub hdepth, Nat.ceil_natCast]
    by_cases hα : ∀ s, ∑ b, α (b, s) = n
    · let β : Exponent N k n := ⟨α, hα⟩
      have hh := hH β
      rw [T.depthScaling_mulVec, ← Nat.add_sub_of_le hdepth, pow_add] at hh
      have hcoeff : (formToMvPolynomial H).coeff α = H β := coeff_formToMvPolynomial H β
      rw [hcoeff]
      exact (hw.pow _).dvd_cancel_left.mp hh
    · simp [coeff_formToMvPolynomial_eq_zero H hα]
  · rw [Nat.ceil_eq_zero.mpr (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hdepth))), pow_zero]
    exact one_dvd _

/-- If `w` is regular, defect at least `3j` across the two blocks forces divisibility by
`w ^ j` for forms in all halfway lattices, even after translation by the two-block Levi. -/
theorem pow_dvd_letterRep_mulVec_of_mem_allEdgesForms (hw : IsLeftRegular T.w)
    {r j : ℕ} {a a' : Fin k} (ha : (a : ℕ) < r) (ha' : r ≤ a')
    {F : Exponent N k n → R} (hF : F ∈ T.allEdgesForms k n r) {g : GL (Fin k) W}
    (hg : g ∈ leviSubgroup (twoBlockLabel r) W) (β : Exponent N k n) (i : ZMod N)
    (hβ : 3 * (j : ℝ) ≤ T.defect a a' i β.val) : T.w ^ j ∣ (T.letterRep n g *ᵥ F) β := by
  obtain ⟨m, H, he, hdiv⟩ :=
    T.mem_allEdgesForms_iff.mp (T.letterRep_mulVec_mem_allEdgesForms hF hg)
  have hGauss := T.mem_gaussFiltration_sub_defect_div_three i (T.depth_weight_step ha ha')
    (f := formToMvPolynomial H) (v₀ := m) fun u _ ↦ by
      rw [T.twistedAction_formToMvPolynomial]
      exact T.mem_gaussFiltration_of_depthScaling_dvd (hdiv u) hw
  have hh := mem_adicFiltration_iff.mp (mem_gaussFiltration_iff.mp hGauss β.val)
  rw [T.weight_sub_defectWeight_div_three, T.weight_realDepthWeight, coeff_formToMvPolynomial] at hh
  let l := ⌈(m : ℝ) - ((T.depth r β.val : ℕ) - T.defect a a' i β.val / 3)⌉₊
  have hle : m + j ≤ T.depth r β.val + l := by
    have hl := Nat.le_ceil ((m : ℝ) - ((T.depth r β.val : ℕ) - T.defect a a' i β.val / 3))
    exact_mod_cast (show (m : ℝ) + j ≤ (T.depth r β.val : ℝ) + l by linarith)
  have hscaled : T.w ^ m * (T.letterRep n g *ᵥ F) β = T.w ^ T.depth r β.val * H β := by
    simpa only [Pi.smul_apply, smul_eq_mul, depthScaling_mulVec] using congrFun he β
  refine (hw.pow m).dvd_cancel_left.mp ?_
  rw [← pow_add, hscaled]
  exact (pow_dvd_pow _ hle).trans (by rw [pow_add]; exact mul_dvd_mul_left _ hh)

/-- Forms in all halfway lattices satisfy the defect conditions at the boundary between the
blocks: at each Levi translate, terms of defect greater than `3j` lie in `(w ^ j)`. -/
theorem allEdgesForms_le_defectConditions (hw : IsLeftRegular T.w)
    {a a' : Fin k} (ha : a < a') (j : ℕ) :
    T.allEdgesForms k n a' ≤ T.defectConditions k n a a' (Ideal.span {T.w ^ j}) (3 * j) := by
  intro F hF
  refine T.mem_defectConditions_iff.mpr fun g hg β ⟨i, hi⟩ ↦ Ideal.mem_span_singleton.mpr ?_
  exact T.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms hw ha le_rfl hF hg β i hi.le

end TauCeti.FrobeniusCycle
