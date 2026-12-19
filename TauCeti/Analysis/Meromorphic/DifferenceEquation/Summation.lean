/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BlockEquation
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PoleBound
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Data.Int.Bounds
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.RaisesDegree

/-!
# Meromorphic summation gauges for integral-slope q-difference systems

Let `q : ℂˣ` satisfy `0 < ‖(q : ℂ)‖ < 1`, `μ : m → ℤ` be an integral slope labelling on a finite
index type `m`, and `C ∈ leviSubgroup μ ℂ` be an invertible block-diagonal constant matrix. The
pointwise graded model is `scaleRowsBySlopeEval μ C.val z`, with `(i, j)` entry `C i j * z^(-μ i)`.

For any admissible direction `c : ℂˣ` and holomorphic block upper-triangular system `A` on `ℂˣ`
whose diagonal blocks agree with `scaleRowsBySlopeEval μ C.val`, this file constructs a
pole-bounded block upper-unitriangular meromorphic gauge `F_c = summationGauge` satisfying
`F_c (q * z) * scaleRowsBySlopeEval μ C.val z = A z * F_c z` on `admissibleDomain q c`
(`exists_hasSlopePoleBound_rescale_mul_eq`, `eqOn_of_hasSlopePoleBound_of_rescale_mul_eq`), proves
independence of the representative `c` modulo `q^ℤ` (`summationGauge_eqOn_of_quotientGroup_mk_eq`),
and proves uniqueness on `admissibleDomain q c`, also for `F₂ * F₁⁻¹` between systems with the same
graded model (`summationGauge_mul_inv_rescale_mul`, `eqOn_summationGauge_mul_inv`). Specializations
to Birkhoff–Guenther normal forms conclude the file.

`birkhoffGuentherEval` evaluates the normal form on the punctured plane and recovers its germ.
For Levi matrices, `finite_forbiddenDirections_levi` proves finiteness of the excluded classes.

## References

* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, Ann. Fac. Sci. Toulouse **33** (2024), 647–679, Theorem 3.1 and Lemma 3.2.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), Chapters 5–6.
-/

public noncomputable section

open Complex Filter Matrix Set Topology TauCeti.BlockTriangularGroup

namespace TauCeti

/-! ### Pointwise graded models and Birkhoff–Guenther evaluation -/

section PointwiseModels

variable {K m : Type*} [Field K]

/-- The pointwise row-scaled graded model matrix with `(i, j)` entry `C i j * z^(-μ i)`. -/
def scaleRowsBySlopeEval (μ : m → ℤ) (C : Matrix m m K) (z : K) : Matrix m m K :=
  Matrix.of fun i j ↦ C i j * z ^ (-μ i)

/-- Entrywise formula for `scaleRowsBySlopeEval`. -/
@[simp] theorem scaleRowsBySlopeEval_apply (μ : m → ℤ) (C : Matrix m m K) (z : K) (i j : m) :
    scaleRowsBySlopeEval μ C z i j = C i j * z ^ (-μ i) := (rfl)

/-- Slope scaling is left multiplication by the diagonal of negative slope powers. -/
theorem scaleRowsBySlopeEval_eq_diagonal_mul [Fintype m] [DecidableEq m]
    (μ : m → ℤ) (C : Matrix m m K) (z : K) :
    scaleRowsBySlopeEval μ C z = diagonal (fun i ↦ z ^ (-μ i)) * C := by
  ext i j
  simp [mul_comm]

/-- If `C` is block upper triangular for `μ`, then so is `scaleRowsBySlopeEval μ C z`. -/
theorem blockTriangular_scaleRowsBySlopeEval (μ : m → ℤ) {C : Matrix m m K}
    (hC : C.BlockTriangular μ) (z : K) : (scaleRowsBySlopeEval μ C z).BlockTriangular μ :=
  fun i j hij ↦ by simp [hC hij]

/-- Pointwise evaluation of a Birkhoff–Guenther matrix with graded part `(μ, C)` and coordinates
`u : meromorphicGerms.BirkhoffGuentherParam μ K`. -/
def birkhoffGuentherEval (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) : Matrix m m K :=
  Matrix.of fun i j ↦
    if μ i < μ j then ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j)
    else if μ i = μ j then C i j * z ^ (-μ i) else 0

/-- Entry of `birkhoffGuentherEval` strictly above the slope diagonal. -/
@[simp] theorem birkhoffGuentherEval_apply_of_lt (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : m} (h : μ i < μ j) :
    birkhoffGuentherEval μ C u z i j =
      ∑ r : Fin (μ j - μ i).toNat, u i j r * z ^ ((r : ℤ) - μ j) := by
  simp [birkhoffGuentherEval, h]

/-- Entry of `birkhoffGuentherEval` on the slope diagonal. -/
@[simp] theorem birkhoffGuentherEval_apply_of_eq (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : m} (h : μ i = μ j) :
    birkhoffGuentherEval μ C u z i j = C i j * z ^ (-μ i) := by
  simp [birkhoffGuentherEval, h]

/-- Entry of `birkhoffGuentherEval` strictly below the slope diagonal. -/
@[simp] theorem birkhoffGuentherEval_apply_of_gt (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) {i j : m} (h : μ j < μ i) :
    birkhoffGuentherEval μ C u z i j = 0 := by
  simp [birkhoffGuentherEval, h.not_gt, h.ne.symm]

/-- Zero Birkhoff–Guenther coordinates evaluate to the row-scaled block-diagonal model. -/
@[simp] theorem birkhoffGuentherEval_zero (μ : m → ℤ) (C : Matrix m m K) (z : K) :
    birkhoffGuentherEval μ C 0 z = scaleRowsBySlopeEval μ (C.blockDiagonalPart μ) z := by
  ext i j
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp [h, Matrix.blockDiagonalPart_apply, h.ne]
  · simp [h]
  · simp [h, Matrix.blockDiagonalPart_apply, h.ne.symm]

/-- Every Birkhoff–Guenther evaluation is block upper triangular for `μ`. -/
theorem blockTriangular_birkhoffGuentherEval (μ : m → ℤ) (C : Matrix m m K)
    (u : meromorphicGerms.BirkhoffGuentherParam μ K) (z : K) :
    (birkhoffGuentherEval μ C u z).BlockTriangular μ :=
  fun _ _ h ↦ birkhoffGuentherEval_apply_of_gt μ C u z h

/-- Every entry of `birkhoffGuentherEval` is meromorphic at `0`. -/
theorem meromorphicAt_birkhoffGuentherEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (u : meromorphicGerms.BirkhoffGuentherParam μ 𝕜) (i j : m) :
    MeromorphicAt (fun z ↦ birkhoffGuentherEval μ C u z i j) 0 := by
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp_rw [birkhoffGuentherEval_apply_of_lt _ _ _ _ h]
    exact MeromorphicAt.fun_sum fun r _ ↦
      (MeromorphicAt.const (u i j r) 0).mul ((MeromorphicAt.id 0).zpow ((r : ℤ) - μ j))
  · simp_rw [birkhoffGuentherEval_apply_of_eq _ _ _ _ h]
    exact (MeromorphicAt.const (C i j) 0).mul ((MeromorphicAt.id 0).zpow (-μ i))
  · simp_rw [birkhoffGuentherEval_apply_of_gt _ _ _ _ h]
    exact MeromorphicAt.const 0 0

private theorem coe_meromorphicGerms_smul_coordinate_zpow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a : 𝕜) (n : ℤ) :
    ((a • meromorphicGerms.coordinate (0 : 𝕜) ^ n : meromorphicGerms 𝕜 0) :
        Filter.Germ (𝓝[≠] (0 : 𝕜)) 𝕜) = ↑(fun z : 𝕜 ↦ a * z ^ n) := by
  rw [Algebra.smul_def, Subring.coe_mul, meromorphicGerms.coe_zpow,
    meromorphicGerms.coordinate_eq_mk, meromorphicGerms.coe_mk]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Coercion of a finite Laurent sum to the germ of its pointwise evaluation. -/
theorem coe_sum_smul_coordinate_zpow {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    (u : ι → 𝕜) (n : ι → ℤ) (s : Finset ι) :
    ((∑ r ∈ s, u r • meromorphicGerms.coordinate (0 : 𝕜) ^ (n r) :
        meromorphicGerms 𝕜 0) : Filter.Germ (𝓝[≠] (0 : 𝕜)) 𝕜) =
      ↑(fun z : 𝕜 ↦ ∑ r ∈ s, u r * z ^ (n r)) := by
  rw [AddSubmonoidClass.coe_finsetSum]
  simp_rw [coe_meromorphicGerms_smul_coordinate_zpow]
  have h := map_sum (Filter.Germ.coeRingHom (R := 𝕜) (𝓝[≠] (0 : 𝕜)))
    (fun r ↦ fun z : 𝕜 ↦ u r * z ^ n r) s
  rw [Filter.Germ.coe_coeRingHom] at h
  refine h.symm.trans ?_
  exact congrArg (Filter.Germ.coeRingHom _) (funext fun z ↦ Finset.sum_apply _ _ _)

/-- The entries of the graded model are meromorphic at zero. -/
theorem meromorphicAt_scaleRowsBySlopeEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (i j : m) :
    MeromorphicAt (fun z ↦ scaleRowsBySlopeEval μ C z i j) 0 :=
  (MeromorphicAt.const (C i j) 0).mul ((MeromorphicAt.id 0).zpow (-μ i))

/-- The pointwise graded model represents the slope-scaled germ. -/
@[simp↓] theorem meromorphicGerms_mk_scaleRowsBySlopeEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (i j : m) :
    meromorphicGerms.mk (fun z ↦ scaleRowsBySlopeEval μ C z i j)
        (meromorphicAt_scaleRowsBySlopeEval μ C i j) =
      meromorphicGerms.scaleRowsBySlope μ C i j := by
  apply Subtype.ext
  rw [meromorphicGerms.coe_mk, meromorphicGerms.scaleRowsBySlope_apply]
  exact (coe_meromorphicGerms_smul_coordinate_zpow (C i j) (-μ i)).symm

/-- Graded model entries are holomorphic off zero. -/
theorem differentiableOn_scaleRowsBySlopeEval (μ : m → ℤ) (C : Matrix m m ℂ) (i j : m) :
    DifferentiableOn ℂ (fun z ↦ scaleRowsBySlopeEval μ C z i j) {0}ᶜ := by
  simp_rw [scaleRowsBySlopeEval_apply]
  exact (differentiableOn_id.zpow (Or.inl fun _ hz ↦ hz)).const_mul (C i j)

/-- The germ at `0` of `birkhoffGuentherEval` equals `meromorphicGerms.birkhoffGuentherMatrix`. -/
@[simp] theorem meromorphicGerms_mk_birkhoffGuentherEval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (μ : m → ℤ) (C : Matrix m m 𝕜) (u : meromorphicGerms.BirkhoffGuentherParam μ 𝕜) (i j : m) :
    meromorphicGerms.mk (fun z ↦ birkhoffGuentherEval μ C u z i j)
        (meromorphicAt_birkhoffGuentherEval μ C u i j) =
      meromorphicGerms.birkhoffGuentherMatrix μ C u i j := by
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_lt _ _ _ h]
    apply Subtype.ext; rw [meromorphicGerms.coe_mk]
    rw [coe_sum_smul_coordinate_zpow (u i j) (fun r ↦ (r : ℤ) - μ j) Finset.univ]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z ↦
      birkhoffGuentherEval_apply_of_lt μ C u z h)
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_eq _ _ _ h,
      meromorphicGerms.scaleRowsBySlope_apply]
    apply Subtype.ext; rw [meromorphicGerms.coe_mk, coe_meromorphicGerms_smul_coordinate_zpow]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z ↦
      birkhoffGuentherEval_apply_of_eq μ C u z h)
  · rw [meromorphicGerms.birkhoffGuentherMatrix_apply_of_gt _ _ _ h]
    apply Subtype.ext; rw [meromorphicGerms.coe_mk, ZeroMemClass.coe_zero, ← Filter.Germ.coe_zero]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z ↦
      birkhoffGuentherEval_apply_of_gt μ C u z h)

/-- Over `ℂ`, every entry of `birkhoffGuentherEval` is holomorphic on `ℂˣ`. -/
theorem differentiableOn_birkhoffGuentherEval (μ : m → ℤ) (C : Matrix m m ℂ)
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) (i j : m) :
    DifferentiableOn ℂ (fun z ↦ birkhoffGuentherEval μ C u z i j) {0}ᶜ := by
  have hzpow (k : ℤ) : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k) {0}ᶜ :=
    differentiableOn_id.zpow (Or.inl fun _ hz ↦ hz)
  rcases lt_trichotomy (μ i) (μ j) with h | h | h
  · simp_rw [birkhoffGuentherEval_apply_of_lt _ _ _ _ h]
    exact DifferentiableOn.fun_sum fun _ _ ↦ (hzpow _).const_mul _
  · simp_rw [birkhoffGuentherEval_apply_of_eq _ _ _ _ h]; exact (hzpow _).const_mul _
  · simp_rw [birkhoffGuentherEval_apply_of_gt _ _ _ _ h]; exact differentiableOn_const 0

end PointwiseModels

/-! ### Finiteness of forbidden directions for a Levi matrix -/

section LeviAdmissible

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- The forbidden directions of a finite-rank Levi matrix `C ∈ leviSubgroup μ K` form a finite
subset of `Kˣ ⧸ Subgroup.zpowers q`. -/
theorem finite_forbiddenDirections_levi (q : Kˣ) (μ : m → ℤ) {C : GL m K}
    (hC : C ∈ leviSubgroup μ K) :
    (forbiddenDirections q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val)).Finite := by
  classical
  let s := Finset.univ.image μ
  have hmem (i : ℤ) {α : K} (hα : α ∈ spectrum K (leviDiagBlock hC i).val) : i ∈ s := by
    by_contra hns
    have : IsEmpty {x : m // μ x = i} :=
      ⟨fun ⟨x, hx⟩ ↦ hns (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)⟩
    have : Subsingleton (Matrix {x : m // μ x = i} {x : m // μ x = i} K) := inferInstance
    exact hα (by
      rw [resolventSet, Set.mem_ofPred_eq, Subsingleton.elim
        (algebraMap K (Matrix {x : m // μ x = i} {x : m // μ x = i} K) α -
          (leviDiagBlock hC i).val) 1]
      exact isUnit_one)
  have hsub : forbiddenDirections q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) ⊆
      forbiddenDirections q (Subtype.val : s → ℤ) (fun a ↦ (leviDiagBlock hC a.val).val) := by
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H c =>
      rw [mk_mem_forbiddenDirections_iff] at hx ⊢
      exact fun h ↦ hx (isAdmissibleDirection_iff.mpr fun i j hij α hα β hβ k ↦
        isAdmissibleDirection_iff.mp h ⟨i, hmem i hα⟩ ⟨j, hmem j hβ⟩ hij α hα β hβ k)
  exact (finite_forbiddenDirections q (Subtype.val : s → ℤ)
    (fun a ↦ (leviDiagBlock hC a.val).isUnit)).subset hsub

end LeviAdmissible

/-! ### Theta-conjugated reduction and meromorphic summation -/

section ThetaConj

variable {m : Type*}

private def thetaConjSystem (q : ℂˣ) (μ : m → ℤ) (c : ℂˣ) (A : ℂ → Matrix m m ℂ)
    (z : ℂ) : Matrix m m ℂ :=
  Matrix.of fun i k ↦
    if μ i ≤ μ k then
      (c : ℂ) ^ (-μ i) * z ^ (μ i) * multTheta (q : ℂ) (z / c) ^ (μ k - μ i).toNat * A z i k
    else 0

private theorem differentiableOn_thetaConjSystem {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (μ : m → ℤ)
    (c : ℂˣ) {A : ℂ → Matrix m m ℂ} (hA : ∀ i k, DifferentiableOn ℂ (fun z ↦ A z i k) {0}ᶜ)
    (i k : m) : DifferentiableOn ℂ (fun z ↦ thetaConjSystem q μ c A z i k) {0}ᶜ := by
  by_cases h : μ i ≤ μ k
  · simp only [thetaConjSystem, Matrix.of_apply, h, ↓reduceIte]
    have hθ : DifferentiableOn ℂ (fun z ↦ multTheta (q : ℂ) (z / c)) {0}ᶜ := fun z hz ↦
      (analyticAt_multTheta_div hq (Units.ne_zero c) hz).differentiableAt.differentiableWithinAt
    exact (((differentiableOn_id.zpow (Or.inl fun _ hz ↦ hz)).const_mul _).mul (hθ.pow _)).mul
      (hA i k)
  · simp only [thetaConjSystem, Matrix.of_apply, h, ↓reduceIte]; exact differentiableOn_const 0

private theorem blockTriangular_thetaConjSystem (q : ℂˣ) (μ : m → ℤ) (c : ℂˣ)
    (A : ℂ → Matrix m m ℂ) (z : ℂ) : (thetaConjSystem q μ c A z).BlockTriangular μ :=
  fun _ _ hik ↦ by simp [thetaConjSystem, hik.not_ge]

variable [Fintype m] [DecidableEq m]

private theorem toSquareBlock_thetaConjSystem (q : ℂˣ) {μ : m → ℤ} (c : ℂˣ) {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ) {A : ℂ → Matrix m m ℂ} {z : ℂ} (hz : z ≠ 0)
    (hA_diag : ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) (a : ℤ) :
    (thetaConjSystem q μ c A z).toSquareBlock μ a = (c : ℂ) ^ (-a) • (leviDiagBlock hC a).val := by
  ext i j
  have hij : μ i.val = μ j.val := i.property.trans j.property.symm
  simp only [Matrix.toBlock_apply, thetaConjSystem, Matrix.of_apply,
    ite_eq_left le_rfl, hA_diag i.val j.val hij, scaleRowsBySlopeEval_apply, i.property, j.property,
    sub_self, Int.toNat_zero, pow_zero, mul_one, Matrix.smul_apply, smul_eq_mul,
    leviDiagBlock_val_apply]
  have hzz : z ^ a * z ^ (-a) = 1 := by
    rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
  linear_combination (c : ℂ) ^ (-a) * C.val i.val j.val * hzz

private theorem commute_diagonal_of_mem_leviSubgroup {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ) (f : ℤ → ℂ) :
    diagonal (fun i ↦ f (μ i)) * C.val = C.val * diagonal (fun i ↦ f (μ i)) :=
  (commute_diagonal_of_apply_eq_zero (t := fun i ↦ f (μ i)) fun i j hij ↦
    (mem_leviSubgroup μ).mp hC i j fun h ↦ hij (congrArg f h)).eq

private theorem multTheta_shift_zpow {q : ℂˣ} {c : ℂˣ} {z : ℂ} (hz0 : z ≠ 0) (k : ℤ) :
    multTheta (q : ℂ) ((q : ℂ) * z / c) ^ (-k) =
      (c : ℂ) ^ (-k) * z ^ k * multTheta (q : ℂ) (z / c) ^ (-k) := by
  rw [mul_div_assoc, multTheta_mul_left (Units.ne_zero q) (div_ne_zero hz0 (Units.ne_zero c)),
    inv_div]
  simp only [div_eq_mul_inv, mul_zpow, _root_.inv_zpow, _root_.zpow_neg, mul_inv, inv_inv]

private theorem diagonal_theta_inv_mul_A_mul_diagonal_theta {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ}
    {A : ℂ → Matrix m m ℂ} {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    (hA_tri : (A z).BlockTriangular μ) :
    diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ (-μ i)) * A z *
        diagonal (fun k ↦ multTheta (q : ℂ) (z / c) ^ μ k) = thetaConjSystem q μ c A z := by
  have hz0 := (ne_zero_of_mem_admissibleDomain hz)
  have hθ := multTheta_div_ne_zero_of_mem_admissibleDomain hz
  ext i k; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, thetaConjSystem, Matrix.of_apply]
  by_cases h : μ i ≤ μ k
  · rw [ite_eq_left h, multTheta_shift_zpow hz0 (μ i)]
    have hθ_eq : multTheta (q : ℂ) (z / c) ^ (-μ i) * multTheta (q : ℂ) (z / c) ^ μ k =
        multTheta (q : ℂ) (z / c) ^ (μ k - μ i).toNat := by
      rw [← zpow_add₀ hθ, ← zpow_natCast]; congr 1; omega
    linear_combination (c : ℂ) ^ (-μ i) * z ^ μ i * A z i k * hθ_eq
  · rw [ite_eq_right h, hA_tri (lt_of_not_ge h), mul_zero, zero_mul]

private theorem diagonal_theta_inv_rescale_mul_zpow {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {z : ℂ}
    (hz0 : z ≠ 0) :
    diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ (-μ i)) *
        diagonal (fun i ↦ z ^ (-μ i)) =
      diagonal (fun i ↦ (c : ℂ) ^ (-μ i)) *
        diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ (-μ i)) := by
  ext i j; by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, multTheta_shift_zpow hz0]
    have hzz : z ^ μ i * z ^ (-μ i) = 1 := by
      rw [← zpow_add₀ hz0, add_neg_cancel, zpow_zero]
    linear_combination (c : ℂ) ^ (-μ i) * multTheta (q : ℂ) (z / c) ^ (-μ i) * hzz
  · simp [h]

private theorem thetaConj_gauge_lhs {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ) {F H : ℂ → Matrix m m ℂ} {z : ℂ}
    (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ))
    (hHqz : diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ μ i) * H ((q : ℂ) * z) =
      F ((q : ℂ) * z) * diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ μ i)) :
    F ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z =
      diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ μ i) * (H ((q : ℂ) * z) * C.val) *
        diagonal (fun i ↦ (c : ℂ) ^ (-μ i)) *
        diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ (-μ i)) := by
  have hz0 := (ne_zero_of_mem_admissibleDomain hz)
  have hθq := multTheta_div_ne_zero_of_mem_admissibleDomain
    (mul_mem_admissibleDomain hz)
  have hF : F ((q : ℂ) * z) =
      diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ μ i) * H ((q : ℂ) * z) *
        diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ (-μ i)) := by
    rw [hHqz, Matrix.mul_assoc, diagonal_zpow_mul_diagonal_neg_zpow _ _ fun _ ↦ hθq, Matrix.mul_one]
  have hc1 := commute_diagonal_of_mem_leviSubgroup hC (fun a ↦ multTheta (q : ℂ) (z / c) ^ (-a))
  have hc2 := commute_diagonal_of_mem_leviSubgroup hC (fun a ↦ (c : ℂ) ^ (-a))
  rw [hF, scaleRowsBySlopeEval_eq_diagonal_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ (-μ i)),
    diagonal_theta_inv_rescale_mul_zpow hz0]
  simp only [Matrix.mul_assoc]
  rw [hc1, ← Matrix.mul_assoc (diagonal fun i ↦ (c : ℂ) ^ (-μ i)), hc2]
  simp only [Matrix.mul_assoc]

private theorem thetaConj_gauge_iff {q : ℂˣ} {μ : m → ℤ} {c : ℂˣ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ) {A F H : ℂ → Matrix m m ℂ} {z : ℂ}
    (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) (hA_tri : (A z).BlockTriangular μ)
    (hHz : diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i) * H z =
      F z * diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i))
    (hHqz : diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ μ i) * H ((q : ℂ) * z) =
      F ((q : ℂ) * z) * diagonal (fun i ↦ multTheta (q : ℂ) ((q : ℂ) * z / c) ^ μ i)) :
    F ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = A z * F z ↔
      H ((q : ℂ) * z) * C.val =
        thetaConjSystem q μ c A z * H z * diagonal (fun j ↦ (c : ℂ) ^ μ j) := by
  have hθ := multTheta_div_ne_zero_of_mem_admissibleDomain hz
  have hθq := multTheta_div_ne_zero_of_mem_admissibleDomain
    (mul_mem_admissibleDomain hz)
  let Dθ (w : ℂ) : Matrix m m ℂ := diagonal (fun i ↦ multTheta (q : ℂ) (w / c) ^ μ i)
  let Dθi (w : ℂ) : Matrix m m ℂ := diagonal (fun i ↦ multTheta (q : ℂ) (w / c) ^ (-μ i))
  let Dc : Matrix m m ℂ := diagonal (fun i ↦ (c : ℂ) ^ μ i)
  let Dci : Matrix m m ℂ := diagonal (fun i ↦ (c : ℂ) ^ (-μ i))
  have hDθi (w : ℂ) (hw : multTheta (q : ℂ) (w / c) ≠ 0) : Dθi w * Dθ w = 1 :=
    diagonal_neg_zpow_mul_diagonal_zpow _ _ fun _ ↦ hw
  have hDc : Dc * Dci = 1 := diagonal_zpow_mul_diagonal_neg_zpow _ _ fun _ ↦ Units.ne_zero c
  have hDci : Dci * Dc = 1 := diagonal_neg_zpow_mul_diagonal_zpow _ _ fun _ ↦ Units.ne_zero c
  have hLHS : F ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z =
      Dθ ((q : ℂ) * z) * (H ((q : ℂ) * z) * C.val) * Dci * Dθi z :=
    thetaConj_gauge_lhs hC hz hHqz
  have hRHS : A z * F z = Dθ ((q : ℂ) * z) * (thetaConjSystem q μ c A z * H z) * Dθi z := by
    have hFz : F z = Dθ z * H z * Dθi z := by
      rw [hHz, Matrix.mul_assoc, diagonal_zpow_mul_diagonal_neg_zpow _ _ fun _ ↦ hθ, Matrix.mul_one]
    calc
      A z * F z = (Dθ ((q : ℂ) * z) * Dθi ((q : ℂ) * z)) * A z * (Dθ z * H z * Dθi z) := by
        rw [diagonal_zpow_mul_diagonal_neg_zpow _ _ fun _ ↦ hθq, Matrix.one_mul, hFz]
      _ = Dθ ((q : ℂ) * z) * ((Dθi ((q : ℂ) * z) * A z * Dθ z) * H z) * Dθi z := by
            simp only [Matrix.mul_assoc]
      _ = Dθ ((q : ℂ) * z) * (thetaConjSystem q μ c A z * H z) * Dθi z := by
            rw [diagonal_theta_inv_mul_A_mul_diagonal_theta hz hA_tri]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [hLHS, hRHS] at heq
    have h1 := congrArg (fun M ↦ Dθi ((q : ℂ) * z) * (M * Dθ z) * Dc) heq
    simp only [Matrix.mul_assoc, hDθi z hθ, Matrix.mul_one, hDci] at h1
    have h2 : (Dθi ((q : ℂ) * z) * Dθ ((q : ℂ) * z)) * (H ((q : ℂ) * z) * C.val) =
        (Dθi ((q : ℂ) * z) * Dθ ((q : ℂ) * z)) * (thetaConjSystem q μ c A z * H z * Dc) := by
      simpa only [← Matrix.mul_assoc] using h1
    rwa [hDθi _ hθq, Matrix.one_mul, Matrix.one_mul] at h2
  · rw [hLHS, hRHS, heq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dc, hDc, Matrix.one_mul]

private theorem eqOn_compl_zero_of_eqOn_admissibleDomain {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {c : ℂˣ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (h0 : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), f z = 0) : ∀ z ≠ 0, f z = 0 := fun z hz ↦
  tendsto_nhds_unique
    ((hf.analyticOnNhd isOpen_compl_singleton z hz).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' <|
      Filter.mem_of_superset (admissibleDomain_mem_nhdsNE hq (Units.ne_zero c) hz)
        fun w hw ↦ (h0 w hw).symm)

private theorem toBlock_thetaConj_diff (q : ℂˣ) {μ : m → ℤ} {c : ℂˣ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ) {A : ℂ → Matrix m m ℂ} {D₁ D₂ : Matrix m m ℂ} {z : ℂ} (hz : z ≠ 0)
    (hA_diag : ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) (a b : ℤ)
    (hD₁ : ∀ p t, μ t - μ p < b - a → D₁ p t = 0)
    (hD₂ : ∀ p t, μ t - μ p < b - a → D₂ p t = 0) :
    (D₁ * C.val - thetaConjSystem q μ c A z * D₂ * diagonal (fun k ↦ (c : ℂ) ^ μ k)).toBlock
        (fun p ↦ μ p = a) (fun t ↦ μ t = b) =
      D₁.toBlock (fun p ↦ μ p = a) (fun t ↦ μ t = b) * (leviDiagBlock hC b).val -
        ((c : ℂ) ^ (b - a) • (leviDiagBlock hC a).val) *
          D₂.toBlock (fun p ↦ μ p = a) (fun t ↦ μ t = b) := by
  have hdiag_bt : (diagonal (fun k ↦ (c : ℂ) ^ μ k)).BlockTriangular μ :=
    Matrix.blockTriangular_diagonal _
  have hsuppt (p t : m) (hpt : μ t - μ p < b - a) : (thetaConjSystem q μ c A z * D₂) p t = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hpk : μ k < μ p
      · rw [blockTriangular_thetaConjSystem q μ c A z hpk, zero_mul]
      · rw [hD₂ k t (by omega), mul_zero]
  have hsq : (diagonal (fun k ↦ (c : ℂ) ^ μ k)).toSquareBlock μ b =
      (c : ℂ) ^ b • (1 : Matrix {t // μ t = b} {t // μ t = b} ℂ) := by
    ext p t; by_cases h : p = t
    · subst h; simp [p.property]
    · simp [h, Subtype.coe_ne_coe.mpr h]
  have hC_bt := mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)
  rw [Matrix.toBlock_sub, hC_bt.toBlock_mul_of_left_support a b hD₁,
    hdiag_bt.toBlock_mul_of_left_support a b hsuppt,
    (blockTriangular_thetaConjSystem q μ c A z).toBlock_mul_of_right_support a b hD₂,
    hsq, toSquareBlock_thetaConjSystem q c hC hz hA_diag a]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul,
    ← zpow_add₀ (Units.ne_zero c), sub_eq_add_neg, coe_leviDiagBlock hC b]

private theorem isUnit_zpow_smul_leviDiagBlock (c : ℂˣ) {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ) (d a : ℤ) : IsUnit ((c : ℂ) ^ d • (leviDiagBlock hC a).val) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr (zpow_ne_zero d (Units.ne_zero c))).pow _).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp (leviDiagBlock hC a).isUnit)

private theorem eq_of_thetaConj_gauge_eq {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {c : ℂˣ} {μ : m → ℤ}
    {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)
    {A H₁ H₂ : ℂ → Matrix m m ℂ}
    (hA_diag : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j)
    (hH₁_bu : ∀ z, (H₁ z).BlockUnitriangular μ) (hH₂_bu : ∀ z, (H₂ z).BlockUnitriangular μ)
    (hH₁_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H₁ z i j) {0}ᶜ)
    (hH₂_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H₂ z i j) {0}ᶜ)
    (hD_eq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      (H₁ ((q : ℂ) * z) - H₂ ((q : ℂ) * z)) * C.val =
        thetaConjSystem q μ c A z * (H₁ z - H₂ z) * diagonal (fun j ↦ (c : ℂ) ^ μ j)) :
    ∀ N : ℕ, ∀ z ≠ 0, ∀ i j, μ j - μ i ≤ N → H₁ z i j = H₂ z i j := by
  intro N; induction N with
  | zero =>
    intro z _ i j hij
    rw [blockUnitriangular_iff_forall_le.mp (hH₁_bu z) i j (by omega),
      blockUnitriangular_iff_forall_le.mp (hH₂_bu z) i j (by omega)]
  | succ N ih =>
    intro z hz i j hij
    by_cases hle : μ j - μ i ≤ N
    · exact ih z hz i j hle
    · have : μ j - μ i = (N + 1 : ℤ) := by omega
      let a := μ i; let b := a + (N + 1 : ℤ)
      let X (w : ℂ) := (H₁ w - H₂ w).toBlock (fun r ↦ μ r = a) (fun s ↦ μ s = b)
      have hX_diff (r : {r // μ r = a}) (s : {s // μ s = b}) :
          DifferentiableOn ℂ (fun w ↦ X w r s) {0}ᶜ :=
        (hH₁_diff r.val s.val).sub (hH₂_diff r.val s.val)
      have hX_eq (w : ℂ) (hw : w ≠ 0) :
          X ((q : ℂ) * w) * (leviDiagBlock hC b).val -
            ((c : ℂ) ^ (b - a) • (leviDiagBlock hC a).val) * X w = 0 := by
        ext r s; rw [Matrix.zero_apply]
        refine eqOn_compl_zero_of_eqOn_admissibleDomain hq (c := c)
          (f := fun u ↦
            (X ((q : ℂ) * u) * (leviDiagBlock hC b).val -
              ((c : ℂ) ^ (b - a) • (leviDiagBlock hC a).val) * X u) r s) ?_ ?_ w hw
        · exact (DifferentiableOn.fun_sum fun t _ ↦ ((hX_diff r t).comp
            (differentiableOn_id.const_mul _) (fun _ hu ↦ mul_ne_zero (Units.ne_zero q) hu)).mul
            (differentiableOn_const _)).sub
            (DifferentiableOn.fun_sum fun t _ ↦ (differentiableOn_const _).mul (hX_diff t s))
        · intro u hu
          have hu0 := (ne_zero_of_mem_admissibleDomain hu)
          have hblk := toBlock_thetaConj_diff q (c := c) hC hu0 (hA_diag u hu)
            (D₁ := H₁ ((q : ℂ) * u) - H₂ ((q : ℂ) * u)) (D₂ := H₁ u - H₂ u) a b
            (fun p t hpt ↦
              sub_eq_zero.mpr (ih _ (mul_ne_zero (Units.ne_zero q) hu0) p t (by omega)))
            (fun p t hpt ↦ sub_eq_zero.mpr (ih u hu0 p t (by omega)))
          rw [sub_eq_zero.mpr (hD_eq u hu)] at hblk
          exact (congrArg (fun M ↦ M r s) hblk).symm
      have hX0 := eqOn_of_differentiableOn_rescale_mul_sub_mul_eq q
        ((c : ℂ) ^ (b - a) • (leviDiagBlock hC a).val) (leviDiagBlock hC b).val
        (hc.nonresonant (by dsimp; omega)) hX_diff
        (X₂ := fun _ ↦ (0 : Matrix _ _ ℂ)) (fun _ _ ↦ differentiableOn_const 0)
        hX_eq (fun _ _ ↦ by rw [Matrix.zero_mul, Matrix.mul_zero, sub_self])
      exact sub_eq_zero.mp (congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, by omega⟩) (hX0 hz))

/-- Uniqueness of pole-bounded block upper-unitriangular gauges from `scaleRowsBySlopeEval μ C.val`
to `A` along an admissible direction `c`, unique on `admissibleDomain q c`. -/
theorem eqOn_of_hasSlopePoleBound_of_rescale_mul_eq (q c : ℂˣ) {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)
    {A F₁ F₂ : ℂ → Matrix m m ℂ}
    (hA_tri : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), (A z).BlockTriangular μ)
    (hA_diag : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j)
    (hF₁ : HasSlopePoleBound q μ c F₁) (hF₂ : HasSlopePoleBound q μ c F₂)
    (h₁ : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F₁ ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = A z * F₁ z)
    (h₂ : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F₂ ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = A z * F₂ z) :
    Set.EqOn F₁ F₂ (admissibleDomain (q : ℂ) (c : ℂ)) := by
  by_cases hq : ‖(q : ℂ)‖ < 1
  · obtain ⟨H₁, hH₁_bu, hH₁_diff, hH₁_eq⟩ := hF₁.exists_blockUnitriangular_differentiableOn
    obtain ⟨H₂, hH₂_bu, hH₂_diff, hH₂_eq⟩ := hF₂.exists_blockUnitriangular_differentiableOn
    have hD_eq (z : ℂ) (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
        (H₁ ((q : ℂ) * z) - H₂ ((q : ℂ) * z)) * C.val =
          thetaConjSystem q μ c A z * (H₁ z - H₂ z) * diagonal (fun j ↦ (c : ℂ) ^ μ j) := by
      have hqz := mul_mem_admissibleDomain hz
      rw [Matrix.sub_mul,
        (thetaConj_gauge_iff hC hz (hA_tri z hz) (hH₁_eq z hz) (hH₁_eq _ hqz)).mp (h₁ z hz),
        (thetaConj_gauge_iff hC hz (hA_tri z hz) (hH₂_eq z hz) (hH₂_eq _ hqz)).mp (h₂ z hz),
        Matrix.mul_sub, Matrix.sub_mul]
    obtain ⟨N, hN⟩ := exists_slope_gap_bound μ
    intro z hz
    have hHz : H₁ z = H₂ z := Matrix.ext fun i j ↦
      eq_of_thetaConj_gauge_eq hq hC hc hA_diag hH₁_bu hH₂_bu hH₁_diff hH₂_diff hD_eq
        N z (ne_zero_of_mem_admissibleDomain hz) i j
        (hN i j)
    ext i j
    have hij := congrArg (fun M : Matrix m m ℂ ↦ M i j)
      ((hH₁_eq z hz).symm.trans (hHz ▸ hH₂_eq z hz))
    simp only [Matrix.mul_diagonal] at hij
    exact mul_right_cancel₀ (zpow_ne_zero (μ j) (multTheta_div_ne_zero_of_mem_admissibleDomain hz))
      hij
  · intro z hz
    have hz' := (mem_admissibleDomain_iff _ _ _).mp hz
    exact absurd (multTheta_eq_zero_of_one_le_norm (not_lt.mp hq)
      (div_ne_zero hz'.1 (Units.ne_zero c))) hz'.2

private theorem add_gradeBlock_eq_of_le (q : ℂˣ) {c : ℂˣ} {μ : m → ℤ} {C : GL m ℂ}
    (hC : C ∈ leviSubgroup μ ℂ) {A H ΔH : ℂ → Matrix m m ℂ}
    (N : ℕ) (hΔ_zero : ∀ w p t, μ t - μ p < (N + 1 : ℤ) → ΔH w p t = 0)
    {z : ℂ} {i j : m} (hle : μ j - μ i ≤ N)
    (hH_eq : (H ((q : ℂ) * z) * C.val) i j =
      (thetaConjSystem q μ c A z * H z * diagonal (fun k ↦ (c : ℂ) ^ μ k)) i j) :
    ((H ((q : ℂ) * z) + ΔH ((q : ℂ) * z)) * C.val) i j =
      (thetaConjSystem q μ c A z * (H z + ΔH z) * diagonal (fun k ↦ (c : ℂ) ^ μ k)) i j := by
  have hC_tri := mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)
  have hΔr (w : ℂ) : RaisesDegree (fun p ↦ -μ p) (N + 1) (ΔH w) :=
    raisesDegree_neg_of_apply_eq_zero (hΔ_zero w)
  have hCr : RaisesDegree (fun p ↦ -μ p) 0 C.val :=
    raisesDegree_neg_of_apply_eq_zero fun _ _ h ↦ hC_tri (by omega)
  have hBr : RaisesDegree (fun p ↦ -μ p) 0 (thetaConjSystem q μ c A z) :=
    raisesDegree_neg_of_apply_eq_zero fun _ _ h ↦
      blockTriangular_thetaConjSystem q μ c A z (by omega)
  have hDr : RaisesDegree (fun p ↦ -μ p) 0 (diagonal (fun k ↦ (c : ℂ) ^ μ k)) :=
    raisesDegree_neg_of_apply_eq_zero fun _ _ h ↦
      Matrix.diagonal_apply_ne _ (fun e ↦ (by omega : μ _ ≠ μ _) (congrArg μ e.symm))
  have h1 := ((hΔr ((q : ℂ) * z)).mul hCr).apply_eq_zero (r := i) (s := j) (by omega)
  have h2 := ((hBr.mul (hΔr z)).mul hDr).apply_eq_zero (r := i) (s := j) (by omega)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, h1, h2, add_zero]
  exact hH_eq

private theorem step_holomorphic_thetaConj_upto {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {c : ℂˣ}
    {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)
    {A H : ℂ → Matrix m m ℂ}
    (hA_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j)
    (N : ℕ) (hH_bu : ∀ z, (H z).BlockUnitriangular μ)
    (hH_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ)
    (hH_eq : ∀ z ≠ 0, ∀ i j, μ j - μ i ≤ N →
      (H ((q : ℂ) * z) * C.val) i j =
        (thetaConjSystem q μ c A z * H z * diagonal (fun k ↦ (c : ℂ) ^ μ k)) i j) :
    ∃ H' : ℂ → Matrix m m ℂ, (∀ z, (H' z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H' z i j) {0}ᶜ) ∧
      ∀ z ≠ 0, ∀ i j, μ j - μ i ≤ (N + 1 : ℕ) →
        (H' ((q : ℂ) * z) * C.val) i j =
          (thetaConjSystem q μ c A z * H' z * diagonal (fun k ↦ (c : ℂ) ^ μ k)) i j := by
  let R (z : ℂ) := thetaConjSystem q μ c A z * H z * diagonal (fun k ↦ (c : ℂ) ^ μ k) -
    H ((q : ℂ) * z) * C.val
  have hB_diff := differentiableOn_thetaConjSystem hq μ c hA_diff
  have hR_diff (i j : m) : DifferentiableOn ℂ (fun z ↦ R z i j) {0}ᶜ :=
    (DifferentiableOn.fun_sum fun k _ ↦ (DifferentiableOn.fun_sum fun l _ ↦
      (hB_diff i l).mul (hH_diff l k)).mul (differentiableOn_const _)).sub
    (DifferentiableOn.fun_sum fun k _ ↦ ((hH_diff i k).comp (differentiableOn_id.const_mul _)
      (fun _ hw ↦ mul_ne_zero (Units.ne_zero q) hw)).mul (differentiableOn_const _))
  choose X hX_diff hX_eq using fun a : ℤ ↦
    exists_differentiableOn_rescale_mul_sub_mul_eq hq
      (isUnit_zpow_smul_leviDiagBlock c hC (a + (N + 1 : ℤ) - a) a)
      (leviDiagBlock hC (a + (N + 1 : ℤ))).isUnit (hc.nonresonant (by dsimp; omega))
      (Y := fun z ↦ (R z).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = a + (N + 1 : ℤ)))
      (fun r s ↦ hR_diff r.val s.val)
  let ΔH (w : ℂ) := ofGradeBlocks μ μ (N + 1) (fun a ↦ X a w)
  have hΔ_zero (w : ℂ) (p t : m) (hpt : μ t - μ p < (N + 1 : ℤ)) : ΔH w p t = 0 :=
    ofGradeBlocks_apply_of_ne μ μ (N + 1) _ hpt.ne
  refine ⟨fun z ↦ H z + ΔH z,
    fun z ↦ blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j h ↦ by
      dsimp only
      rw [Matrix.add_apply, hΔ_zero z i j (by omega), add_zero]
      exact blockUnitriangular_iff_forall_le.mp (hH_bu z) i j (not_lt.mp h),
    fun i j ↦ (hH_diff i j).add (by
      by_cases hgap : μ j - μ i = (N + 1 : ℤ)
      · simpa only [ΔH, ofGradeBlocks_apply_of_eq μ μ (N + 1) _ hgap] using
          hX_diff (μ i) ⟨i, rfl⟩ ⟨j, by omega⟩
      · simpa only [ΔH, ofGradeBlocks_apply_of_ne μ μ (N + 1) _ hgap] using
          differentiableOn_const (0 : ℂ)),
    fun z hz i j hij ↦ ?_⟩
  by_cases hle : μ j - μ i ≤ N
  · exact add_gradeBlock_eq_of_le q hC N hΔ_zero hle (hH_eq z hz i j hle)
  · have : μ j - μ i = (N + 1 : ℤ) := by omega
    have hblk := toBlock_thetaConj_diff q (c := c) hC hz (hA_diag z hz) (μ i) (μ i + (N + 1 : ℤ))
      (by simpa only [add_sub_cancel_left] using hΔ_zero ((q : ℂ) * z))
      (by simpa only [add_sub_cancel_left] using hΔ_zero z)
    rw [ofGradeBlocks_toBlock, ofGradeBlocks_toBlock, hX_eq (μ i) z hz] at hblk
    have hentry := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, by omega⟩) hblk
    simp only [Matrix.toBlock_apply, Matrix.sub_apply, R] at hentry
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]; linear_combination hentry

private theorem exists_holomorphic_thetaConj_upto {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {c : ℂˣ}
    {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)
    {A : ℂ → Matrix m m ℂ} (hA_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) (N : ℕ) :
    ∃ H : ℂ → Matrix m m ℂ, (∀ z, (H z).BlockUnitriangular μ) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) {0}ᶜ) ∧
      ∀ z ≠ 0, ∀ i j, μ j - μ i ≤ N →
        (H ((q : ℂ) * z) * C.val) i j =
          (thetaConjSystem q μ c A z * H z * diagonal (fun k ↦ (c : ℂ) ^ μ k)) i j := by
  induction N with
  | zero =>
    have hC_tri := mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)
    refine ⟨fun _ ↦ 1, fun _ ↦ blockUnitriangular_one, fun _ _ ↦ differentiableOn_const _,
      fun z hz i j hij ↦ ?_⟩
    rw [Matrix.one_mul, Matrix.mul_one]
    by_cases h : μ j < μ i
    · simp [hC_tri h, blockTriangular_thetaConjSystem q μ c A z h]
    · have h : μ i = μ j := by omega
      have hsq := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, h.symm⟩)
        (toSquareBlock_thetaConjSystem q c hC hz (hA_diag z hz) (μ i))
      rw [Matrix.toSquareBlock_def, Matrix.toBlock_apply, Matrix.smul_apply, smul_eq_mul,
        leviDiagBlock_val_apply] at hsq
      simp only [Matrix.mul_diagonal, hsq, ← h]
      rw [mul_right_comm, ← zpow_add₀ (Units.ne_zero c), neg_add_cancel, zpow_zero, one_mul]
  | succ N ih =>
    obtain ⟨H, hH_bu, hH_diff, hH_eq⟩ := ih
    exact step_holomorphic_thetaConj_upto hq hC hc hA_diff hA_diag N hH_bu hH_diff hH_eq

/-- Existence of a pole-bounded block upper-unitriangular meromorphic gauge from
`scaleRowsBySlopeEval μ C.val` to `A` along any admissible direction `c` (when `‖q‖ < 1`). -/
theorem exists_hasSlopePoleBound_rescale_mul_eq {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ)
    {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
    (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)
    {A : ℂ → Matrix m m ℂ} (hA_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
    (hA_tri : ∀ z ≠ 0, (A z).BlockTriangular μ)
    (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j) :
    ∃ F : ℂ → Matrix m m ℂ, HasSlopePoleBound q μ c F ∧
      ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
        F ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = A z * F z := by
  obtain ⟨N, hN⟩ := exists_slope_gap_bound μ
  obtain ⟨H, hH_bu, hH_diff, hH_eq⟩ := exists_holomorphic_thetaConj_upto hq hC hc hA_diff hA_diag N
  let F (z : ℂ) : Matrix m m ℂ := Matrix.of fun i j ↦
    if μ i < μ j then H z i j / multTheta (q : ℂ) (z / c) ^ (μ j - μ i).toNat
    else (1 : Matrix m m ℂ) i j
  have hF_bu (z : ℂ) : (F z).BlockUnitriangular μ :=
    blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j h ↦ by simp [F, h]
  have hF_int (z : ℂ) (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
      diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i) * H z =
        F z * diagonal (fun i ↦ multTheta (q : ℂ) (z / c) ^ μ i) := by
    have hθ := multTheta_div_ne_zero_of_mem_admissibleDomain hz
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, F, Matrix.of_apply]
    rcases lt_or_ge (μ i) (μ j) with h | h
    · rw [ite_eq_left h, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hθ)]
      linear_combination H z i j * zpow_mul_pow_toNat_sub hθ h.le
    · rw [ite_eq_right h.not_gt, blockUnitriangular_iff_forall_le.mp (hH_bu z) i j h]
      by_cases heq : i = j <;> simp [heq, mul_comm]
  refine ⟨F, hasSlopePoleBound_of_diagonal_mul_eq (fun z _ ↦ hF_bu z) hH_diff hF_int, fun z hz ↦ ?_⟩
  have hz0 := (ne_zero_of_mem_admissibleDomain hz)
  have hqz := mul_mem_admissibleDomain hz
  exact (thetaConj_gauge_iff hC hz (hA_tri z hz0) (hF_int z hz) (hF_int _ hqz)).mpr
    (Matrix.ext fun i j ↦ hH_eq z hz0 i j
      (hN i j))

end ThetaConj

/-! ### Canonical summation gauge and comparison between systems -/

section CanonicalGauge

variable {m : Type*} [Fintype m] [DecidableEq m]
variable {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ) {μ : m → ℤ} {C : GL m ℂ} (hC : C ∈ leviSubgroup μ ℂ)
variable (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)
variable {A A₁ A₂ : ℂ → Matrix m m ℂ}
variable (hA_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) {0}ᶜ)
variable (hA_tri : ∀ z ≠ 0, (A z).BlockTriangular μ)
variable (hA_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A z i j = scaleRowsBySlopeEval μ C.val z i j)

/-- The canonical meromorphic summation gauge `F_c` from `scaleRowsBySlopeEval μ C.val` to `A`
along an admissible direction `c`, unique on `admissibleDomain q c`. -/
def summationGauge : ℂ → Matrix m m ℂ :=
  fun z ↦ by
    classical
    exact if z ∈ admissibleDomain (q : ℂ) (c : ℂ) then
      (exists_hasSlopePoleBound_rescale_mul_eq hq c hC hc hA_diff hA_tri hA_diag).choose z
    else 1

/-- The canonical extension is the identity off the admissible domain. -/
@[simp] theorem summationGauge_of_notMem {z : ℂ}
    (hz : z ∉ admissibleDomain (q : ℂ) (c : ℂ)) :
    summationGauge hq c hC hc hA_diff hA_tri hA_diag z = 1 := by
  simp [summationGauge, hz]

/-- `summationGauge` satisfies the slope pole bound for `(q, μ, c)`. -/
theorem hasSlopePoleBound_summationGauge :
    HasSlopePoleBound q μ c (summationGauge hq c hC hc hA_diff hA_tri hA_diag) :=
  (exists_hasSlopePoleBound_rescale_mul_eq hq c hC hc hA_diff hA_tri hA_diag).choose_spec.1.congr
    fun _ hz ↦ by simp [summationGauge, hz]

/-- `summationGauge` satisfies `F_c(qz) * scaleRowsBySlopeEval μ C.val z = A(z) * F_c(z)`
on `admissibleDomain q c`. -/
theorem summationGauge_rescale_mul {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    summationGauge hq c hC hc hA_diff hA_tri hA_diag ((q : ℂ) * z) *
        scaleRowsBySlopeEval μ C.val z =
      A z * summationGauge hq c hC hc hA_diff hA_tri hA_diag z :=
  by
    simpa only [summationGauge, ite_eq_left hz, ite_eq_left (mul_mem_admissibleDomain hz)] using
      (exists_hasSlopePoleBound_rescale_mul_eq hq c hC hc hA_diff hA_tri hA_diag).choose_spec.2 z hz

/-- Uniqueness characterization of `summationGauge` on `admissibleDomain q c`. -/
theorem eqOn_summationGauge {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F)
    (hFeq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = A z * F z) :
    Set.EqOn F (summationGauge hq c hC hc hA_diff hA_tri hA_diag)
      (admissibleDomain (q : ℂ) (c : ℂ)) :=
  eqOn_of_hasSlopePoleBound_of_rescale_mul_eq q c hC hc
    (fun z hz ↦ hA_tri z (ne_zero_of_mem_admissibleDomain hz))
    (fun z hz ↦ hA_diag z (ne_zero_of_mem_admissibleDomain hz))
    hF (hasSlopePoleBound_summationGauge hq c hC hc hA_diff hA_tri hA_diag)
    hFeq (fun _ hz ↦ summationGauge_rescale_mul hq c hC hc hA_diff hA_tri hA_diag hz)

/-- The normalization outside the admissible domain makes the gauge globally unique. -/
theorem eq_summationGauge {F : ℂ → Matrix m m ℂ} (hF : HasSlopePoleBound q μ c F)
    (hFeq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      F ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = A z * F z)
    (hoff : ∀ z ∉ admissibleDomain (q : ℂ) (c : ℂ), F z = 1) :
    F = summationGauge hq c hC hc hA_diff hA_tri hA_diag := by
  funext z
  by_cases hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)
  · exact eqOn_summationGauge hq c hC hc hA_diff hA_tri hA_diag hF hFeq hz
  · rw [hoff z hz, summationGauge_of_notMem _ _ _ _ _ _ _ hz]

/-- The canonical summation gauge of the graded model is identically one. -/
@[simp] theorem summationGauge_scaleRowsBySlopeEval :
    (summationGauge (A := scaleRowsBySlopeEval μ C.val) hq c hC hc
        (differentiableOn_scaleRowsBySlopeEval μ C.val)
        (fun z _ ↦ blockTriangular_scaleRowsBySlopeEval μ
          (mem_blockTriangularGroup_iff.mp (leviSubgroup_le_blockTriangularGroup hC)) z)
        (fun _ _ _ _ _ ↦ rfl))
      = (fun _ ↦ 1) :=
  (eq_summationGauge hq c hC hc _ _ _ (hasSlopePoleBound_one q μ c)
    (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)).symm

/-- On `admissibleDomain q c₁`, `summationGauge` depends only on the class of `c` modulo `q^ℤ`. -/
theorem summationGauge_eqOn_of_quotientGroup_mk_eq {c₁ c₂ : ℂˣ}
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂)
    (hc₁ : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c₁) :
    Set.EqOn (summationGauge hq c₁ hC hc₁ hA_diff hA_tri hA_diag)
      (summationGauge hq c₂ hC
        ((isAdmissibleDirection_iff_of_quotientGroup_mk_eq hmk).mp hc₁) hA_diff hA_tri hA_diag)
      (admissibleDomain (q : ℂ) (c₁ : ℂ)) :=
  (eqOn_summationGauge hq c₁ hC hc₁ hA_diff hA_tri hA_diag
    ((hasSlopePoleBound_iff_of_quotientGroup_mk_eq μ hmk _).mpr
      (hasSlopePoleBound_summationGauge hq c₂ hC
        ((isAdmissibleDirection_iff_of_quotientGroup_mk_eq hmk).mp hc₁) hA_diff hA_tri hA_diag))
    (fun _ hz ↦ summationGauge_rescale_mul hq c₂ hC
        ((isAdmissibleDirection_iff_of_quotientGroup_mk_eq hmk).mp hc₁) hA_diff hA_tri hA_diag
      (admissibleDomain_eq_of_quotientGroup_mk_eq hmk ▸ hz))).symm

variable (hA₁_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ A₁ z i j) {0}ᶜ)
variable (hA₁_tri : ∀ z ≠ 0, (A₁ z).BlockTriangular μ)
variable (hA₁_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A₁ z i j = scaleRowsBySlopeEval μ C.val z i j)
variable (hA₂_diff : ∀ i j, DifferentiableOn ℂ (fun z ↦ A₂ z i j) {0}ᶜ)
variable (hA₂_tri : ∀ z ≠ 0, (A₂ z).BlockTriangular μ)
variable (hA₂_diag : ∀ z ≠ 0, ∀ i j, μ i = μ j → A₂ z i j = scaleRowsBySlopeEval μ C.val z i j)

/-- For two systems `A₁` and `A₂` sharing the same graded model, `F₂ * F₁⁻¹` satisfies the slope
pole bound. -/
theorem hasSlopePoleBound_summationGauge_mul_inv :
    HasSlopePoleBound q μ c (fun z ↦
      summationGauge hq c hC hc hA₂_diff hA₂_tri hA₂_diag z *
        (summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag z)⁻¹) :=
  (hasSlopePoleBound_summationGauge hq c hC hc hA₂_diff hA₂_tri hA₂_diag).mul
    (hasSlopePoleBound_summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag).inv

/-- For two systems `A₁` and `A₂` sharing the same graded model, `F₂ * F₁⁻¹` gauges `A₁` to `A₂`
on `admissibleDomain q c`. -/
theorem summationGauge_mul_inv_rescale_mul {z : ℂ} (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    (summationGauge hq c hC hc hA₂_diff hA₂_tri hA₂_diag ((q : ℂ) * z) *
      (summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag ((q : ℂ) * z))⁻¹) * A₁ z =
      A₂ z * (summationGauge hq c hC hc hA₂_diff hA₂_tri hA₂_diag z *
        (summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag z)⁻¹) := by
  let F₁ := summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag
  let F₂ := summationGauge hq c hC hc hA₂_diff hA₂_tri hA₂_diag
  have hqz := mul_mem_admissibleDomain hz
  have hF₁ : HasSlopePoleBound q μ c F₁ :=
    hasSlopePoleBound_summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag
  have h1 : F₁ ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = A₁ z * F₁ z :=
    summationGauge_rescale_mul hq c hC hc hA₁_diff hA₁_tri hA₁_diag hz
  have h2 : F₂ ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = A₂ z * F₂ z :=
    summationGauge_rescale_mul hq c hC hc hA₂_diff hA₂_tri hA₂_diag hz
  have hinv : (F₁ ((q : ℂ) * z))⁻¹ * A₁ z = scaleRowsBySlopeEval μ C.val z * (F₁ z)⁻¹ := by
    have hm := congrArg (fun M ↦ (F₁ ((q : ℂ) * z))⁻¹ * M * (F₁ z)⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF₁.blockUnitriangular hz).isUnit_det,
      Matrix.mul_one] at hm
    have hm' : ((F₁ ((q : ℂ) * z))⁻¹ * F₁ ((q : ℂ) * z)) *
        (scaleRowsBySlopeEval μ C.val z * (F₁ z)⁻¹) = (F₁ ((q : ℂ) * z))⁻¹ * A₁ z := by
      simpa only [Matrix.mul_assoc] using hm
    rwa [Matrix.nonsing_inv_mul _ (hF₁.blockUnitriangular hqz).isUnit_det, Matrix.one_mul,
      eq_comm] at hm'
  rw [Matrix.mul_assoc, hinv, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-- Any pole-bounded gauge from `A₁` to `A₂` (sharing the same graded model) agrees with
`F₂ * F₁⁻¹` on `admissibleDomain q c`. -/
theorem eqOn_summationGauge_mul_inv {G : ℂ → Matrix m m ℂ} (hG : HasSlopePoleBound q μ c G)
    (hGeq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ), G ((q : ℂ) * z) * A₁ z = A₂ z * G z) :
    Set.EqOn G (fun z ↦
      summationGauge hq c hC hc hA₂_diff hA₂_tri hA₂_diag z *
        (summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag z)⁻¹)
      (admissibleDomain (q : ℂ) (c : ℂ)) := by
  have hF₁ := hasSlopePoleBound_summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag
  have hGF := eqOn_summationGauge hq c hC hc hA₂_diff hA₂_tri hA₂_diag (hG.mul hF₁) fun z hz ↦ by
    rw [Matrix.mul_assoc, summationGauge_rescale_mul hq c hC hc hA₁_diff hA₁_tri hA₁_diag hz,
      ← Matrix.mul_assoc, hGeq z hz, Matrix.mul_assoc]
  intro z hz
  have h := congrArg (· * (summationGauge hq c hC hc hA₁_diff hA₁_tri hA₁_diag z)⁻¹) (hGF hz)
  simpa only [Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (hF₁.blockUnitriangular hz).isUnit_det, Matrix.mul_one] using h

end CanonicalGauge

/-! ### Birkhoff–Guenther specializations -/

section BirkhoffGuenther

variable {m : Type*} [Fintype m] [DecidableEq m]
variable {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) (c : ℂˣ) {μ : m → ℤ} {C : GL m ℂ}
variable (hC : C ∈ leviSubgroup μ ℂ)
variable (hc : IsAdmissibleDirection q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) c)

/-- The canonical meromorphic summation gauge for a Birkhoff–Guenther normal form with
coordinates `u` along an admissible direction `c`, unique on `admissibleDomain q c`. -/
def birkhoffGuentherSummationGauge (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) :
    ℂ → Matrix m m ℂ :=
  summationGauge hq c hC hc (differentiableOn_birkhoffGuentherEval μ C.val u)
    (fun z _ ↦ blockTriangular_birkhoffGuentherEval μ C.val u z)
    (fun z _ _ _ h ↦ birkhoffGuentherEval_apply_of_eq μ C.val u z h)

/-- The canonical Birkhoff–Guenther summation gauge satisfies `HasSlopePoleBound`. -/
theorem hasSlopePoleBound_birkhoffGuentherSummationGauge
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) :
    HasSlopePoleBound q μ c (birkhoffGuentherSummationGauge hq c hC hc u) :=
  hasSlopePoleBound_summationGauge hq c hC hc _ _ _

/-- The canonical Birkhoff–Guenther summation gauge conjugates the graded model to
`birkhoffGuentherEval μ C.val u` on `admissibleDomain q c`. -/
theorem birkhoffGuentherSummationGauge_rescale_mul
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) {z : ℂ}
    (hz : z ∈ admissibleDomain (q : ℂ) (c : ℂ)) :
    birkhoffGuentherSummationGauge hq c hC hc u ((q : ℂ) * z) *
        scaleRowsBySlopeEval μ C.val z =
      birkhoffGuentherEval μ C.val u z * birkhoffGuentherSummationGauge hq c hC hc u z :=
  summationGauge_rescale_mul hq c hC hc _ _ _ hz

/-- A pole-bounded gauge to a normal form agrees with its canonical summation gauge. -/
theorem eqOn_birkhoffGuentherSummationGauge
    (u : meromorphicGerms.BirkhoffGuentherParam μ ℂ) {G : ℂ → Matrix m m ℂ}
    (hG : HasSlopePoleBound q μ c G)
    (hGeq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      G ((q : ℂ) * z) * scaleRowsBySlopeEval μ C.val z = birkhoffGuentherEval μ C.val u z * G z) :
    Set.EqOn G (birkhoffGuentherSummationGauge hq c hC hc u) (admissibleDomain (q : ℂ) (c : ℂ)) :=
  eqOn_summationGauge hq c hC hc _ _ _ hG hGeq

/-- Between two Birkhoff–Guenther normal forms `u` and `v` with the same graded part `(μ, C)`,
any pole-bounded gauge agrees with `F_{v, c} * F_{u, c}⁻¹` on `admissibleDomain q c`. -/
theorem eqOn_birkhoffGuentherSummationGauge_mul_inv
    (u v : meromorphicGerms.BirkhoffGuentherParam μ ℂ) {G : ℂ → Matrix m m ℂ}
    (hG : HasSlopePoleBound q μ c G)
    (hGeq : ∀ z ∈ admissibleDomain (q : ℂ) (c : ℂ),
      G ((q : ℂ) * z) * birkhoffGuentherEval μ C.val u z =
        birkhoffGuentherEval μ C.val v z * G z) :
    Set.EqOn G (fun z ↦
      birkhoffGuentherSummationGauge hq c hC hc v z *
        (birkhoffGuentherSummationGauge hq c hC hc u z)⁻¹)
      (admissibleDomain (q : ℂ) (c : ℂ)) :=
  eqOn_summationGauge_mul_inv hq c hC hc _ _ _ _ _ _ hG hGeq

end BirkhoffGuenther

end TauCeti
