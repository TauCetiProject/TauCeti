/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Physics.YangMills.D3_PathGraph
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.SimpleRing.Principal
/-!
# D5 — The maximal-tension state and the observable `i[T_d, P_d]`

For symmetric `T`, `P` on a finite-dimensional space, `i[T, P]` is symmetric; its eigenvector
of largest `|eigenvalue|` maximizes the tension `⟪ψ, i[T, P] ψ⟫` over unit states. For the
path, the same state is written explicitly: the Fiedler mode
`maxCurrentState_j ∝ (−i)^j sin((j+1)π/(d+1))`,
with no vanishing coordinate. Finally `[T_d, P_d] ≠ 0` for `d ≥ 2`, seen on one entry.

## Main results

- `SpectralExtremal.extremalState_attains_specRadius` : the extremal state attains the
  spectral radius, and no unit state exceeds it (`expectation_le_specRadius`).
- `TransportPosition.fiedlerVec_apply_ne_zero` : the maximal current state has no zero coordinate.
- `TransportPosition.KdOp_ne_zero` : `i[T_d, P_d] ≠ 0` for `d ≥ 2`.
-/

@[expose] public section

@[expose] public noncomputable section

namespace SpectralExtremal

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [Nontrivial H]

/-- In positive dimension some eigenvalue has largest absolute value. -/
theorem exists_extremal_index (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) :
    ∃ i : Fin (Module.finrank ℂ H),
      ∀ j : Fin (Module.finrank ℂ H),
        |hK.eigenvalues rfl j| ≤ |hK.eigenvalues rfl i| := by
  have hne : (Finset.univ : Finset (Fin (Module.finrank ℂ H))).Nonempty := by
    exact ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image
      (Finset.univ : Finset (Fin (Module.finrank ℂ H)))
      (fun j => |hK.eigenvalues rfl j|) hne
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

def extremalIndex (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) :
    Fin (Module.finrank ℂ H) :=
  (exists_extremal_index K hK).choose

def extremalEigenvalue (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) : ℝ :=
  hK.eigenvalues rfl (extremalIndex K hK)

/-- The spectral radius, attained by the chosen state. -/
def specRadius (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) : ℝ :=
  |extremalEigenvalue K hK|

/-- The unit state of maximal tension. -/
def extremalState (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) : H :=
  hK.eigenvectorBasis rfl (extremalIndex K hK)

theorem abs_eigenvalue_le_specRadius
    (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric)
    (j : Fin (Module.finrank ℂ H)) :
    |hK.eigenvalues rfl j| ≤ specRadius K hK := by
  exact (exists_extremal_index K hK).choose_spec j

theorem specRadius_nonneg (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) :
    0 ≤ specRadius K hK :=
  abs_nonneg _

theorem norm_extremalState (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) :
    ‖extremalState K hK‖ = 1 := by
  exact (hK.eigenvectorBasis rfl).orthonormal.norm_eq_one (extremalIndex K hK)

theorem apply_extremalState (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) :
    K (extremalState K hK) =
      (extremalEigenvalue K hK : ℂ) • extremalState K hK := by
  exact hK.apply_eigenvectorBasis rfl (extremalIndex K hK)

/-- A symmetric operator is bounded by its spectral radius. -/
theorem norm_apply_le_specRadius_mul_norm
    (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) (v : H) :
    ‖K v‖ ≤ specRadius K hK * ‖v‖ := by
  let hn : Module.finrank ℂ H = Module.finrank ℂ H := rfl
  have hKv_sq :
      ‖K v‖ ^ 2 =
        ∑ i : Fin (Module.finrank ℂ H),
          ‖(hK.eigenvalues hn i : ℂ) *
            ((hK.eigenvectorBasis hn).repr v i)‖ ^ 2 := by
    calc
      ‖K v‖ ^ 2 = ‖(hK.eigenvectorBasis hn).repr (K v)‖ ^ 2 := by
        rw [(hK.eigenvectorBasis hn).repr.norm_map]
      _ = ∑ i : Fin (Module.finrank ℂ H),
          ‖(hK.eigenvectorBasis hn).repr (K v) i‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq _
      _ = ∑ i : Fin (Module.finrank ℂ H),
          ‖(hK.eigenvalues hn i : ℂ) *
            ((hK.eigenvectorBasis hn).repr v i)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
          (hK.eigenvectorBasis_apply_self_apply hn v i)
  have hsum_le :
      (∑ i : Fin (Module.finrank ℂ H),
          ‖(hK.eigenvalues hn i : ℂ) *
            ((hK.eigenvectorBasis hn).repr v i)‖ ^ 2) ≤
        ∑ i : Fin (Module.finrank ℂ H),
          specRadius K hK ^ 2 *
            ‖(hK.eigenvectorBasis hn).repr v i‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have hi := abs_eigenvalue_le_specRadius K hK i
    have hi' :
        |hK.eigenvalues hn i| ≤ specRadius K hK := by
      simpa only using hi
    have hi_nonneg : 0 ≤ |hK.eigenvalues hn i| := abs_nonneg _
    have hR_nonneg := specRadius_nonneg K hK
    have hi_sq :
        |hK.eigenvalues hn i| ^ 2 ≤ specRadius K hK ^ 2 := by
      nlinarith [hi']
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] using
      mul_le_mul_of_nonneg_right hi_sq
        (sq_nonneg ‖(hK.eigenvectorBasis hn).repr v i‖)
  have hv_sq :
      (∑ i : Fin (Module.finrank ℂ H),
          specRadius K hK ^ 2 *
            ‖(hK.eigenvectorBasis hn).repr v i‖ ^ 2) =
        specRadius K hK ^ 2 * ‖v‖ ^ 2 := by
    rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
    rw [(hK.eigenvectorBasis hn).repr.norm_map]
  have hsq :
      ‖K v‖ ^ 2 ≤ (specRadius K hK * ‖v‖) ^ 2 := by
    rw [hKv_sq, mul_pow]
    exact hsum_le.trans_eq hv_sq
  have hleft : 0 ≤ ‖K v‖ := norm_nonneg _
  have hright : 0 ≤ specRadius K hK * ‖v‖ :=
    mul_nonneg (specRadius_nonneg K hK) (norm_nonneg _)
  nlinarith

/-- The quadratic form is bounded by the spectral radius on the unit sphere. -/
theorem expectation_le_specRadius
    (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric)
    (v : H) (hv : ‖v‖ = 1) :
    ‖@inner ℂ H _ v (K v)‖ ≤ specRadius K hK := by
  calc
    ‖@inner ℂ H _ v (K v)‖ ≤ ‖v‖ * ‖K v‖ :=
      norm_inner_le_norm v (K v)
    _ ≤ ‖v‖ * (specRadius K hK * ‖v‖) :=
      mul_le_mul_of_nonneg_left
        (norm_apply_le_specRadius_mul_norm K hK v) (norm_nonneg _)
    _ = specRadius K hK := by rw [hv]; ring

/-- The extremal state attains the spectral radius. -/
theorem extremalState_attains_specRadius
    (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) :
    ‖@inner ℂ H _ (extremalState K hK) (K (extremalState K hK))‖ =
      specRadius K hK := by
  rw [apply_extremalState K hK, inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K, norm_extremalState K hK]
  simp [specRadius, extremalEigenvalue]

/-- The commutator `[T, P]`. -/
def opCommutator (T P : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  T.comp P - P.comp T

/-- The tension observable `i[T, P]`. -/
def observableTension (T P : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  Complex.I • opCommutator T P

/-- For symmetric `T`, `P`, `i[T, P]` is symmetric. -/
theorem observableTension_isSymmetric
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T P : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (hP : P.IsSymmetric) :
    (observableTension T P).IsSymmetric := by
  intro x y
  change
    @inner ℂ E _ (Complex.I • (T (P x) - P (T x))) y =
      @inner ℂ E _ x (Complex.I • (T (P y) - P (T y)))
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
  rw [hT (P x) y, hP x (T y), hP (T x) y, hT x (P y)]
  simp only [Complex.conj_I]
  ring

theorem specRadius_pos_of_ne_zero
    (K : H →ₗ[ℂ] H) (hK : K.IsSymmetric) (hK0 : K ≠ 0) :
    0 < specRadius K hK := by
  have hR0 : specRadius K hK ≠ 0 := by
    intro hR
    apply hK0
    ext v
    have hv := norm_apply_le_specRadius_mul_norm K hK v
    rw [hR, zero_mul] at hv
    exact norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))
  exact lt_of_le_of_ne (specRadius_nonneg K hK) (Ne.symm hR0)

theorem observableTension_ne_zero
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T P : E →ₗ[ℂ] E) (hC : opCommutator T P ≠ 0) :
    observableTension T P ≠ 0 := by
  intro hK
  apply hC
  ext v
  have hv := LinearMap.congr_fun hK v
  change Complex.I • opCommutator T P v = 0 at hv
  exact (smul_eq_zero.mp hv).resolve_left Complex.I_ne_zero

end SpectralExtremal

namespace TransportPosition

open SpectralExtremal

/-- `T_d` as a linear map. -/
noncomputable def TdOp (d : ℕ) : Hd d →ₗ[ℂ] Hd d :=
  Matrix.toEuclideanLin (Td d)

/-- `P_d` as a linear map. -/
noncomputable def PdOp (d : ℕ) : Hd d →ₗ[ℂ] Hd d :=
  Matrix.toEuclideanLin (Pd d)

theorem minStep_symm {d : ℕ} {i j : Fin d} :
    MinStep i j ↔ MinStep j i := by
  constructor <;> rintro (h | h)
  · exact Or.inr h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h

/-- `T_d` is Hermitian. -/
theorem Td_isHermitian (d : ℕ) : Matrix.IsHermitian (Td d) := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  have hrho : star (rho d : ℂ) = (rho d : ℂ) := by
    exact Complex.conj_ofReal _
  by_cases h : MinStep i j
  · have h' : MinStep j i := minStep_symm.mp h
    simp only [Td, Ad, h, h', ↓reduceIte]
    rw [one_div, star_inv₀, hrho]
  · have h' : ¬MinStep j i := by
      intro hji
      exact h (minStep_symm.mpr hji)
    simp [Td, Ad, h, h']

/-- `P_d` is Hermitian. -/
theorem Pd_isHermitian (d : ℕ) : Matrix.IsHermitian (Pd d) := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  by_cases hij : i = j
  · subst j
    simp [Pd, posCoord]
  · have hji : j ≠ i := Ne.symm hij
    simp [Pd, hij, hji]

theorem TdOp_isSymmetric (d : ℕ) : (TdOp d).IsSymmetric := by
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (Td_isHermitian d)

theorem PdOp_isSymmetric (d : ℕ) : (PdOp d).IsSymmetric := by
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (Pd_isHermitian d)

/-- The tension observable `K_d = i[T_d, P_d]`. -/
noncomputable def KdOp (d : ℕ) : Hd d →ₗ[ℂ] Hd d :=
  observableTension (TdOp d) (PdOp d)

theorem KdOp_isSymmetric (d : ℕ) : (KdOp d).IsSymmetric :=
  observableTension_isSymmetric (TdOp d) (PdOp d)
    (TdOp_isSymmetric d) (PdOp_isSymmetric d)

/-- A unit eigenvector of `K_d` of largest `|eigenvalue|`. -/
noncomputable def psiD (d : ℕ) (hd : 1 ≤ d) : Hd d := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact extremalState (KdOp d) (KdOp_isSymmetric d)

theorem norm_psiD (d : ℕ) (hd : 1 ≤ d) :
    ‖psiD d hd‖ = 1 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact norm_extremalState (KdOp d) (KdOp_isSymmetric d)

/-! ## The explicit Fiedler vector

Coordinates of the maximal-tension state: the sine mode with phases. Positivity of `sin` on
`(0, π)` shows that no coordinate vanishes. -/

/-- The fundamental angle `π/(d+1)`. -/
noncomputable def fiedlerAngle (d : ℕ) : ℝ :=
  Real.pi / ((d : ℝ) + 1)

/-- The sine mode with the phases of `i[T_d, P_d]`, unnormalized. -/
noncomputable def fiedlerVecRaw (d : ℕ) : Hd d :=
  WithLp.toLp 2 fun j : Fin d =>
    (-Complex.I) ^ j.val *
      (Real.sin (((j.val : ℝ) + 1) * fiedlerAngle d) : ℂ)

/-- The sine amplitudes of the fundamental mode are positive. -/
theorem sin_fiedler_pos
    (d : ℕ) (hd : 1 ≤ d) (j : Fin d) :
    0 < Real.sin (((j.val : ℝ) + 1) * fiedlerAngle d) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold fiedlerAngle
    positivity
  · unfold fiedlerAngle
    have hj : (j.val : ℝ) + 1 < (d : ℝ) + 1 := by
      exact_mod_cast Nat.add_lt_add_right j.isLt 1
    have hden : 0 < (d : ℝ) + 1 := by positivity
    calc
      ((j.val : ℝ) + 1) * (Real.pi / ((d : ℝ) + 1)) =
          (((j.val : ℝ) + 1) / ((d : ℝ) + 1)) * Real.pi := by ring
      _ < 1 * Real.pi :=
        mul_lt_mul_of_pos_right ((div_lt_one hden).2 hj) Real.pi_pos
      _ = Real.pi := one_mul _

theorem fiedlerVecRaw_apply_ne_zero
    (d : ℕ) (hd : 1 ≤ d) (j : Fin d) :
    fiedlerVecRaw d j ≠ 0 := by
  unfold fiedlerVecRaw
  apply mul_ne_zero
  · exact pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  · exact Complex.ofReal_ne_zero.mpr
      (ne_of_gt (sin_fiedler_pos d hd j))

theorem fiedlerVecRaw_ne_zero
    (d : ℕ) (hd : 1 ≤ d) :
    fiedlerVecRaw d ≠ 0 := by
  let j : Fin d := ⟨0, hd⟩
  intro h
  have hj := congrArg (fun v : Hd d => v j) h
  exact fiedlerVecRaw_apply_ne_zero d hd j hj

/-- The normalized Fiedler vector, the maximal current state. -/
noncomputable def fiedlerVec (d : ℕ) : Hd d :=
  ((‖fiedlerVecRaw d‖ : ℂ)⁻¹) • fiedlerVecRaw d

theorem norm_fiedlerVec
    (d : ℕ) (hd : 1 ≤ d) :
    ‖fiedlerVec d‖ = 1 := by
  rw [fiedlerVec, norm_smul]
  have hn : ‖fiedlerVecRaw d‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (fiedlerVecRaw_ne_zero d hd)
  simp [hn]

theorem fiedlerVec_apply_ne_zero
    (d : ℕ) (hd : 1 ≤ d) (j : Fin d) :
    fiedlerVec d j ≠ 0 := by
  rw [fiedlerVec]
  change (↑‖fiedlerVecRaw d‖ : ℂ)⁻¹ * fiedlerVecRaw d j ≠ 0
  apply mul_ne_zero
  · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (fiedlerVecRaw_ne_zero d hd)))
  · exact fiedlerVecRaw_apply_ne_zero d hd j

theorem Td_mul_Pd_apply (d : ℕ) (i j : Fin d) :
    (Td d * Pd d) i j = Td d i j * (posCoord d j : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Pd]
  · intro k _ hkj
    simp [Pd, hkj]
  · simp

theorem Pd_mul_Td_apply (d : ℕ) (i j : Fin d) :
    (Pd d * Td d) i j = (posCoord d i : ℂ) * Td d i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Pd]
  · intro k _ hki
    simp [Pd, Ne.symm hki]
  · simp

theorem rho_pos (d : ℕ) (hd : 2 ≤ d) : 0 < rho d := by
  have hden : 0 < (d : ℝ) + 1 := by positivity
  have hden3 : (3 : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast (show 3 ≤ d + 1 by omega)
  have hfrac : 1 / ((d : ℝ) + 1) < (1 : ℝ) / 2 := by
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hangle_pos : 0 < Real.pi / ((d : ℝ) + 1) :=
    div_pos Real.pi_pos hden
  have hangle_lt :
      Real.pi / ((d : ℝ) + 1) < Real.pi / 2 := by
    have hmul := mul_lt_mul_of_pos_left hfrac Real.pi_pos
    simpa [div_eq_mul_inv] using hmul
  have hcos :
      0 < Real.cos (Real.pi / ((d : ℝ) + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hangle_lt⟩
  unfold rho
  positivity

theorem posCoord_succ_sub
    (d : ℕ) (hd : 2 ≤ d)
    (i j : Fin d) (hij : i.val + 1 = j.val) :
    posCoord d j - posCoord d i = 2 / ((d : ℝ) - 1) := by
  unfold posCoord
  have hdsub : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    linarith
  have hijr : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij.symm
  rw [hijr]
  field_simp
  ring

/-- One nonzero entry of `[T_d, P_d]`, between neighbours. -/
theorem commutator_matrix_apply_succ_ne_zero
    (d : ℕ) (hd : 2 ≤ d) :
    let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, by omega⟩
    ((Td d * Pd d) - (Pd d * Td d)) i j ≠ 0 := by
  dsimp only
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i.val + 1 = j.val := rfl
  have hpaso : MinStep i j := Or.inl hij
  have hrho : (rho d : ℂ) ≠ 0 := by
    exact_mod_cast (rho_pos d hd).ne'
  have hdelta :
      (posCoord d j : ℂ) - (posCoord d i : ℂ) ≠ 0 := by
    have hdpos : 0 < (2 : ℝ) / ((d : ℝ) - 1) := by
      have : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
      positivity
    exact_mod_cast
      ((posCoord_succ_sub d hd i j hij).trans_ne hdpos.ne')
  rw [Matrix.sub_apply, Td_mul_Pd_apply, Pd_mul_Td_apply]
  have hTd : Td d i j = 1 / (rho d : ℂ) := by
    simp [Td, Ad, hpaso]
  rw [hTd]
  intro hz
  have hz0 :
      (rho d : ℂ)⁻¹ * (posCoord d j : ℂ) -
        (posCoord d i : ℂ) * (rho d : ℂ)⁻¹ = 0 := by
    simpa [i, j, one_div] using hz
  have hz' :
      (rho d : ℂ)⁻¹ *
        ((posCoord d j : ℂ) - (posCoord d i : ℂ)) = 0 := by
    calc
      (rho d : ℂ)⁻¹ *
          ((posCoord d j : ℂ) - (posCoord d i : ℂ)) =
        (rho d : ℂ)⁻¹ * (posCoord d j : ℂ) -
          (posCoord d i : ℂ) * (rho d : ℂ)⁻¹ := by ring
      _ = 0 := hz0
  exact hdelta ((mul_eq_zero.mp hz').resolve_left (inv_ne_zero hrho))

theorem commutator_matrix_ne_zero (d : ℕ) (hd : 2 ≤ d) :
    (Td d * Pd d) - (Pd d * Td d) ≠ 0 := by
  intro hz
  have hentry := congrFun (congrFun hz ⟨0, by omega⟩) ⟨1, by omega⟩
  exact commutator_matrix_apply_succ_ne_zero d hd hentry

theorem commutator_TdOp_PdOp_eq_matrix (d : ℕ) :
    opCommutator (TdOp d) (PdOp d) =
      Matrix.toEuclideanLin ((Td d * Pd d) - (Pd d * Td d)) := by
  simp [opCommutator, TdOp, PdOp, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- `[T_d, P_d] ≠ 0` for `d ≥ 2`. -/
theorem commutator_TdOp_PdOp_ne_zero (d : ℕ) (hd : 2 ≤ d) :
    opCommutator (TdOp d) (PdOp d) ≠ 0 := by
  rw [commutator_TdOp_PdOp_eq_matrix]
  intro hz
  apply commutator_matrix_ne_zero d hd
  apply Matrix.toEuclideanLin.injective
  simpa using hz

theorem KdOp_ne_zero (d : ℕ) (hd : 2 ≤ d) : KdOp d ≠ 0 :=
  observableTension_ne_zero (TdOp d) (PdOp d)
    (commutator_TdOp_PdOp_ne_zero d hd)

end TransportPosition
