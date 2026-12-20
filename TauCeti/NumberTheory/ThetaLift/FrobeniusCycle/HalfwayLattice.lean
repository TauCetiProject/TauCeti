/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Root.Lemma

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
  -- The body of `depth` is hidden; compare the two support sums instead.
  simp [depth_apply, Finsupp.weight_apply]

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

/-- A parahoric element preserves the halfway-lattice depth scaling: there is an integral matrix
`A` on forms such that `depthScaling * letterRep n u = A * depthScaling`.

Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
`grh/src/New/UpperBound/ElementaryDivisors/Edges.lean`
(`New.FrobeniusCycle.exists_depthScaling_mul_letterRep_eq`). -/
theorem exists_depthScaling_mul_letterRep_eq {r : ℕ} {u : GL (Fin k) W}
    (hu : u ∈ parahoricSubgroup (twoBlockLabel r) (IsLocalRing.maximalIdeal W)) :
    ∃ A : Matrix (Exponent N k n) (Exponent N k n) R,
      T.depthScaling k n r * T.letterRep n u = A * T.depthScaling k n r := by
  have := T.neZero
  classical
  let d : Fin k × ZMod N → R := fun x ↦ if T.IsDeep r x then T.w else 1
  -- Step 1: check `d(j, s) ∣ d(i, s) * (g_s)_{i j}` for the parahoric element `u`.
  have hdvd (s : ZMod N) (i j : Fin k) : d (j, s) ∣ d (i, s) * T.letterMatrix s u i j := by
    by_cases hj : T.IsDeep r (j, s)
    · by_cases hi : T.IsDeep r (i, s)
      · simp only [d, ite_eq_left hi, ite_eq_left hj, dvd_mul_right]
      · have hpar : T.isEven s = true ∧ twoBlockLabel r i < twoBlockLabel r j ∨
            T.isEven s = false ∧ twoBlockLabel r j < twoBlockLabel r i := by
          rw [isDeep_iff] at hi hj
          cases hs : T.isEven s <;> simp only [hs, true_and, false_and, or_false, false_or,
            Bool.false_eq_true, Bool.true_eq_false, not_lt, not_le] at hi hj
          · exact Or.inr ⟨rfl, (twoBlockLabel_lt_iff r j i).mpr ⟨hj, hi⟩⟩
          · exact Or.inl ⟨rfl, (twoBlockLabel_lt_iff r i j).mpr ⟨hi, hj⟩⟩
        have hp : T.w ^ 2 ∣ T.letterMatrix s u i j := by
          rw [T.w_sq]; exact T.p_dvd_letterMatrix_of_mem_parahoricSubgroup hu hpar
        simp only [d, ite_eq_right hi, ite_eq_left hj, one_mul]
        exact (dvd_pow_self T.w (by decide : 2 ≠ 0)).trans hp
    · simp only [d, ite_eq_right hj, one_dvd]
  choose a ha using fun s i j ↦ exists_eq_mul_left_of_dvd (hdvd s i j)
  let D : Matrix (Fin k × ZMod N) (Fin k × ZMod N) R :=
    blockDiagonal fun s ↦ diagonal fun b ↦ d (b, s)
  let M : Matrix (Fin k × ZMod N) (Fin k × ZMod N) R := blockDiagonal fun s ↦ of (a s)
  have hDM : D * blockDiagonal (fun s ↦ T.letterMatrix s u) = M * D := by
    rw [← blockDiagonal_mul, ← blockDiagonal_mul]
    congr 1; funext s; ext i j
    simp [diagonal_mul, mul_diagonal, ha s i j]
  -- Step 2: on monomials, `polynomialAction D` scales `x ^ β` by `w ^ depth r β`.
  have hD_mono (β : Fin k × ZMod N →₀ ℕ) :
      polynomialAction D (monomial β (1 : R)) = monomial β (T.w ^ T.depth r β) := by
    induction β using Finsupp.induction with
    | zero => simp [depth_apply]
    | single_add x m β _ _ ih =>
      have hX : polynomialAction D (X x) = C (d x) * X x := by
        rw [polynomialAction_X, Finset.sum_eq_single x]
        · simp [D]
        · intro y _ hy
          rcases x with ⟨bx, sx⟩; rcases y with ⟨by_, sy⟩
          by_cases hs : sy = sx
          · subst hs
            have hb : by_ ≠ bx := fun h ↦ hy (h ▸ rfl)
            simp [D, hb]
          · simp [D, hs]
        · intro h; exact absurd (Finset.mem_univ x) h
      have hdepth : T.depth r (Finsupp.single x m + β) =
          (if T.IsDeep r x then m else 0) + T.depth r β := by
        rw [depth_apply, depth_apply,
          Finsupp.sum_add_index' (by simp) (by intros; split_ifs <;> ring),
          Finsupp.sum_single_index (by simp)]
      have hdm : d x ^ m = T.w ^ (if T.IsDeep r x then m else 0) := by
        by_cases h : T.IsDeep r x
        · simp only [d, ite_eq_left h]
        · simp only [d, ite_eq_right h, one_pow, pow_zero]
      rw [monomial_single_add, map_mul, map_pow, hX, mul_pow, ← map_pow, hdm, ih, hdepth, pow_add,
        mul_assoc, ← monomial_single_add, C_mul_monomial]
  -- Step 3: pass from `D * B = M * D` to `depthScaling * letterRep = A * depthScaling`.
  refine ⟨of fun α β ↦ (polynomialAction M (monomial β.val 1)).coeff α.val, ?_⟩
  ext α β
  have hmul : polynomialAction D (T.twistedAction u (monomial β.val 1)) =
      polynomialAction M (polynomialAction D (monomial β.val 1)) := by
    rw [T.twistedAction_apply, ← AlgHom.comp_apply, ← polynomialAction_mul, hDM,
      polynomialAction_mul, AlgHom.comp_apply]
  have hD_mono_c (γ : Fin k × ZMod N →₀ ℕ) (c : R) :
      polynomialAction D (monomial γ c) = monomial γ (c * T.w ^ T.depth r γ) := by
    rw [← mul_one c, ← C_mul_monomial, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq,
      hD_mono, C_mul_monomial, mul_one]
  have hL : (T.depthScaling k n r * T.letterRep n u) α β =
      (polynomialAction D (T.twistedAction u (monomial β.val 1))).coeff α.val := by
    rw [T.depthScaling_eq_diagonal, diagonal_mul, T.letterRep_apply]
    conv_rhs => rw [(T.twistedAction u (monomial β.val 1)).as_sum]
    rw [map_sum, coeff_sum]
    simp only [hD_mono_c, coeff_monomial, Finset.sum_ite_eq]
    by_cases hmem : α.val ∈ (T.twistedAction u (monomial β.val 1)).support
    · simp only [ite_eq_left hmem, mul_comm]
    · simp only [ite_eq_right hmem, MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
  rw [hL, hmul, hD_mono, ← mul_one (T.w ^ _), ← C_mul_monomial, map_mul, ← algebraMap_eq,
    AlgHom.commutes, algebraMap_eq, coeff_C_mul, T.depthScaling_eq_diagonal, mul_diagonal,
    of_apply, mul_comm]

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
    · simp only [mulVec_add, mulVec_smul, smul_add, ← hF, ← hG, smul_smul, ← pow_add,
        Nat.add_comm l m]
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

private theorem depth_weight_step {a a' : Fin k} {r : ℕ} (ha : (a : ℕ) < r) (ha' : r ≤ a')
    (s : ZMod N) : T.realDepthWeight r (T.posIndex a a' s, s) -
      T.realDepthWeight r (T.negIndex a a' s, s) = 1 := by
  cases hs : T.isEven s <;> simp [hs, ha, ha', not_lt.mpr ha', not_le.mpr ha]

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
  have hceil : (m : ℝ) - ((T.depth r β.val : ℕ) - T.defect a a' i β.val / 3) ≤ (l : ℝ) :=
    Nat.le_ceil _
  have hleReal : (m : ℝ) + j ≤ (T.depth r β.val : ℝ) + l := by linarith
  have hle : m + j ≤ T.depth r β.val + l := by exact_mod_cast hleReal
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
