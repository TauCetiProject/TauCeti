/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.InnerProductSpace.SingularValues.Clarkson
import TauCeti.Analysis.InnerProductSpace.SingularValues.SchurHorn
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten.Eigenvalues
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Basic.Real.ConjExponents

/-!
# Smoothness of the Schatten seminorms

Let `E` and `F` be finite-dimensional real or complex inner product spaces. We prove two
inequalities that express the smoothness of the Schatten seminorm `‖·‖_p` on `E →ₗ[𝕜] F`.

* For `p ≤ 2`, Clarkson's inequality `‖A + B‖_p ^ p + ‖A - B‖_p ^ p ≤ 2 (‖A‖_p ^ p + ‖B‖_p ^ p)`
  (`TauCeti.UnitarilyInvariantSeminorm.schatten_add_rpow_add_schatten_sub_rpow_le`). It holds for
  all exponents `0 ≤ p ≤ 2` as an inequality between sums of powers of singular values
  (`LinearMap.sum_singularValues_add_rpow_add_sum_singularValues_sub_rpow_le`).
* For `2 ≤ p < ∞`, there are additive functionals `Λ A` with `Λ A A = ‖A‖_p ^ p` and the
  one-sided directional estimate
  `Λ A (A - B) - Λ B (A - B) ≤ (p - 1) ‖A - B‖_p ^ 2 (‖A‖_p ^ (p - 2) + ‖B‖_p ^ (p - 2))`
  (`TauCeti.UnitarilyInvariantSeminorm.exists_schatten_directional_estimate`).

## Proofs

The first inequality follows by writing the Schatten powers as sums over singular values and
applying Clarkson's inequality for those sums.

For the second let first `T` and `S` be symmetric operators, with eigenbases `eᵢ`, `fⱼ` and
eigenvalues `λᵢ`, `μⱼ`, and put `Λ T D = ∑ᵢ h(λᵢ) re ⟪D eᵢ, eᵢ⟫` for `h(t) = |t| ^ (p - 2) t`. Then
`Λ T (T - S) - Λ S (T - S) = ∑ᵢⱼ |⟪fⱼ, eᵢ⟫| ^ 2 (h(λᵢ) - h(μⱼ)) (λᵢ - μⱼ)`, and the scalar bound
`(h(s) - h(t)) (s - t) ≤ (p - 1) (s - t) ^ 2 (|s| ^ (p - 2) + |t| ^ (p - 2))` leaves the sums
`∑ᵢ |λᵢ| ^ (p - 2) ‖(T - S) eᵢ‖ ^ 2`, to which Hölder's inequality and the Schur–Horn inequality
apply. General maps are reduced to symmetric operators by the Hermitian dilation
`[[0, A†], [A, 0]]`.

## References

* C. A. McCarthy, *cₚ*, Israel J. Math. **5** (1967), 249–271.
* K. Ball, E. A. Carlen and E. H. Lieb, *Sharp uniform convexity and smoothness inequalities for
  trace norms*, Invent. Math. **115** (1994), 463–482.
* L. Mackey, M. I. Jordan, R. Y. Chen, B. Farrell and J. A. Tropp, *Matrix concentration
  inequalities via the method of exchangeable pairs*, Ann. Probab. **42** (2014), 906–945
  (the mean value trace inequality).
-/

public section

open Module (finrank)
open scoped ENNReal InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- `t ^ (r - 2) * t ^ 2 = t ^ r` for `r ≠ 0` and every real `t`, including `t = 0`. -/
private theorem rpow_sub_two_mul_sq {r : ℝ} (hr : r ≠ 0) (t : ℝ) : t ^ (r - 2) * t ^ 2 = t ^ r :=
  mul_left_cancel₀ hr (Real.mul_rpow_sub_two_mul_sq r t)

namespace LinearMap.IsSymmetric

variable {T S : E →ₗ[𝕜] E} {n : ℕ} {p : ℝ}

/-- The additive functional `D ↦ ∑ᵢ |λᵢ| ^ (p - 2) λᵢ re ⟪D eᵢ, eᵢ⟫` attached to the eigenvalues
and an eigenbasis of a symmetric operator. -/
private noncomputable def dualityMap (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (p : ℝ) :
    (E →ₗ[𝕜] E) →+ ℝ :=
  AddMonoidHom.mk' (fun D ↦ ∑ i, |hT.eigenvalues hn i| ^ (p - 2) * hT.eigenvalues hn i *
    RCLike.re ⟪D (hT.eigenvectorBasis hn i), hT.eigenvectorBasis hn i⟫_𝕜) fun D₁ D₂ ↦ by
      simp only [LinearMap.add_apply, inner_add_left, map_add, mul_add, Finset.sum_add_distrib]

private theorem dualityMap_apply (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (p : ℝ)
    (D : E →ₗ[𝕜] E) :
    dualityMap hT hn p D = ∑ i, |hT.eigenvalues hn i| ^ (p - 2) * hT.eigenvalues hn i *
      RCLike.re ⟪D (hT.eigenvectorBasis hn i), hT.eigenvectorBasis hn i⟫_𝕜 := rfl

private theorem dualityMap_self (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (hp : 2 ≤ p) :
    dualityMap hT hn p T = ∑ i, |hT.eigenvalues hn i| ^ p := by
  rw [dualityMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT.re_inner_apply_eigenvectorBasis hn i, mul_assoc, ← sq, ← sq_abs,
    rpow_sub_two_mul_sq (by linarith)]

/-- The functional of `T` at a difference `T - S`, as a double sum over the two spectra. -/
private theorem dualityMap_sub (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hn : finrank 𝕜 E = n) :
    dualityMap hT hn p (T - S) = ∑ i, ∑ j,
      (hS.eigenvectorBasis hn).schurWeight (hT.eigenvectorBasis hn) j i *
        (|hT.eigenvalues hn i| ^ (p - 2) * hT.eigenvalues hn i *
          (hT.eigenvalues hn i - hS.eigenvalues hn j)) := by
  rw [dualityMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.sub_apply, inner_sub_left, map_sub, hT.re_inner_apply_eigenvectorBasis hn i,
    hS.re_inner_apply_self_eq_sum_schurWeight_mul_eigenvalues hn]
  have h := (hS.eigenvectorBasis hn).sum_schurWeight_col (hT.eigenvectorBasis hn) i
  calc _ = |hT.eigenvalues hn i| ^ (p - 2) * hT.eigenvalues hn i *
        ((∑ j, (hS.eigenvectorBasis hn).schurWeight (hT.eigenvectorBasis hn) j i) *
          hT.eigenvalues hn i - ∑ j, (hS.eigenvectorBasis hn).schurWeight
            (hT.eigenvectorBasis hn) j i * hS.eigenvalues hn j) := by rw [h, one_mul]
    _ = _ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The square norm of `(T - S) eᵢ`, for an eigenvector `eᵢ` of `T`, in an eigenbasis of `S`. -/
private theorem sum_schurWeight_mul_sq_sub (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) (i : Fin n) :
    ∑ j, (hS.eigenvectorBasis hn).schurWeight (hT.eigenvectorBasis hn) j i *
        (hT.eigenvalues hn i - hS.eigenvalues hn j) ^ 2 =
      ‖(T - S) (hT.eigenvectorBasis hn i)‖ ^ 2 := by
  rw [TauCeti.norm_sub_apply_sq_eq_sum_schurWeight_mul i (hT.apply_eigenvectorBasis hn i)
    (hS.apply_eigenvectorBasis hn), ← (hS.eigenvectorBasis hn).transpose_schurWeight]
  simp only [Matrix.transpose_apply, ← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs]

/-- An upper bound on the difference of the functionals of symmetric operators `T` and `S`
evaluated at `T - S`, before applying Hölder's inequality. -/
private theorem dualityMap_sub_dualityMap_le (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) (hp : 2 ≤ p) :
    dualityMap hT hn p (T - S) - dualityMap hS hn p (T - S) ≤ (p - 1) *
      (∑ i, |hT.eigenvalues hn i| ^ (p - 2) * ‖(T - S) (hT.eigenvectorBasis hn i)‖ ^ 2 +
        ∑ j, |hS.eigenvalues hn j| ^ (p - 2) * ‖(T - S) (hS.eigenvectorBasis hn j)‖ ^ 2) := by
  set v := hT.eigenvectorBasis hn
  set w := hS.eigenvectorBasis hn
  set a := hT.eigenvalues hn
  set b := hS.eigenvalues hn
  have hsymm (i j : Fin n) : v.schurWeight w i j = w.schurWeight v j i := by
    rw [← w.transpose_schurWeight v, Matrix.transpose_apply]
  -- The one-dimensional case of the estimate for the radial field `x ↦ ‖x‖ ^ (p - 2) • x`.
  have hscalar (s t : ℝ) : (|s| ^ (p - 2) * s - |t| ^ (p - 2) * t) * (s - t) ≤
      (p - 1) * ((s - t) ^ 2 * (|s| ^ (p - 2) + |t| ^ (p - 2))) := by
    have h := TauCeti.norm_norm_rpow_smul_self_sub_le (sub_nonneg.2 hp) s t
    simp only [Real.norm_eq_abs, smul_eq_mul] at h
    have hmax : max |s| |t| ^ (p - 2) ≤ |s| ^ (p - 2) + |t| ^ (p - 2) := by
      rcases max_choice |s| |t| with h | h <;> simp [h, Real.rpow_nonneg]
    calc _ ≤ |(|s| ^ (p - 2) * s - |t| ^ (p - 2) * t)| * |s - t| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ (1 + (p - 2)) * max |s| |t| ^ (p - 2) * |s - t| * |s - t| := by gcongr
      _ = (p - 1) * ((s - t) ^ 2 * max |s| |t| ^ (p - 2)) := by rw [← sq_abs (s - t)]; ring
      _ ≤ _ := by gcongr; linarith
  -- Write the left side as one double sum with nonnegative weights.
  have hS' : dualityMap hS hn p (T - S) = ∑ i, ∑ j, w.schurWeight v j i *
      (|b j| ^ (p - 2) * b j * (a i - b j)) := by
    rw [← neg_sub S T, map_neg, dualityMap_sub hS hT hn, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]; ring
  have h₁ (i : Fin n) : ∑ j, w.schurWeight v j i * (a i - b j) ^ 2 = ‖(T - S) (v i)‖ ^ 2 :=
    sum_schurWeight_mul_sq_sub hT hS hn i
  have h₂ (j : Fin n) : ∑ i, w.schurWeight v j i * (a i - b j) ^ 2 = ‖(T - S) (w j)‖ ^ 2 := by
    rw [← neg_sub S T, LinearMap.neg_apply, norm_neg, ← sum_schurWeight_mul_sq_sub hS hT hn j]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsymm]; ring
  calc _ = ∑ i, ∑ j, w.schurWeight v j i *
        ((|a i| ^ (p - 2) * a i - |b j| ^ (p - 2) * b j) * (a i - b j)) := by
        rw [dualityMap_sub hT hS hn, hS', ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i, ∑ j, w.schurWeight v j i *
        ((p - 1) * ((a i - b j) ^ 2 * (|a i| ^ (p - 2) + |b j| ^ (p - 2)))) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hscalar _ _) (w.schurWeight_nonneg v j i)
    _ = (p - 1) * (∑ i, |a i| ^ (p - 2) * ∑ j, w.schurWeight v j i * (a i - b j) ^ 2 +
        ∑ j, |b j| ^ (p - 2) * ∑ i, w.schurWeight v j i * (a i - b j) ^ 2) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (f := fun j i ↦ |b j| ^ (p - 2) *
          (w.schurWeight v j i * (a i - b j) ^ 2)), ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by simp only [h₁, h₂]

end LinearMap.IsSymmetric

namespace TauCeti.UnitarilyInvariantSeminorm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Clarkson's inequality for the Schatten seminorms with `p ≤ 2`**:
`‖A + B‖_p ^ p + ‖A - B‖_p ^ p ≤ 2 (‖A‖_p ^ p + ‖B‖_p ^ p)`. -/
theorem schatten_add_rpow_add_schatten_sub_rpow_le (hp : p ≤ 2) (A B : E →ₗ[𝕜] F) :
    schatten 𝕜 E F p (A + B) ^ p.toReal + schatten 𝕜 E F p (A - B) ^ p.toReal ≤
      2 * (schatten 𝕜 E F p A ^ p.toReal + schatten 𝕜 E F p B ^ p.toReal) := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp
  simp only [schatten_apply_rpow hp' _ rfl]
  exact A.sum_singularValues_add_rpow_add_sum_singularValues_sub_rpow_le B rfl
    ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp)

/-- Hölder's inequality for the weights `|aᵢ| ^ (p - 2)` and the values of a linear map on an
orthonormal basis. -/
private theorem sum_abs_rpow_mul_sq_norm_apply_le (hp : 2 ≤ p) (hp' : p ≠ ∞) (D : E →ₗ[𝕜] F)
    {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 E) (a : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∑ i, |a i| ^ p.toReal = M ^ p.toReal) :
    ∑ i, |a i| ^ (p.toReal - 2) * ‖D (e i)‖ ^ 2 ≤
      M ^ (p.toReal - 2) * schatten 𝕜 E F p D ^ 2 := by
  have hn : finrank 𝕜 E = n := by simpa using Module.finrank_eq_card_basis e.toBasis
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  set r := p.toReal
  have hD : ∑ i, ‖D (e i)‖ ^ r ≤ schatten 𝕜 E F p D ^ r := by
    rw [schatten_apply_rpow hp' D hn]
    exact D.sum_norm_apply_rpow_le_sum_singularValues_rpow e hn hr
  have hD0 : 0 ≤ schatten 𝕜 E F p D := apply_nonneg _ _
  rcases hr.eq_or_lt with h2 | hr2
  · rw [← h2] at hD ⊢
    simpa using hD
  have hconj := (Real.HolderConjugate.div_two_div_sub_two hr2).symm
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj (fun i _ ↦ by positivity)
    fun i _ ↦ by positivity).trans ?_
  have h₁ (i : Fin n) : (|a i| ^ (r - 2)) ^ (r / (r - 2)) = |a i| ^ r := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (by linarith)]
  have h₂ (i : Fin n) : (‖D (e i)‖ ^ 2) ^ (r / 2) = ‖D (e i)‖ ^ r :=
    Real.sq_rpow_div_two (norm_nonneg _) r
  simp only [h₁, h₂, ha, one_div_div]
  rw [← Real.rpow_mul hM, mul_div_cancel₀ _ (by linarith)]
  gcongr
  calc (∑ i, ‖D (e i)‖ ^ r) ^ (2 / r) ≤ (schatten 𝕜 E F p D ^ r) ^ (2 / r) := by gcongr
    _ = _ := by rw [← Real.rpow_mul hD0, mul_div_cancel₀ _ (by linarith), Real.rpow_ofNat]

/-- **A one-sided directional estimate for the Schatten seminorm when `2 ≤ p < ∞`.**
There are additive functionals `Λ A` on `E →ₗ[𝕜] F` with `Λ A A = ‖A‖_p ^ p` and
`Λ A (A - B) - Λ B (A - B) ≤ (p - 1) ‖A - B‖_p ^ 2 (‖A‖_p ^ (p - 2) + ‖B‖_p ^ (p - 2))`. -/
theorem exists_schatten_directional_estimate (hp : 2 ≤ p) (hp' : p ≠ ∞) :
    ∃ Λ : (E →ₗ[𝕜] F) → (E →ₗ[𝕜] F) →+ ℝ,
      (∀ A, Λ A A = schatten 𝕜 E F p A ^ p.toReal) ∧
      ∀ A B, Λ A (A - B) - Λ B (A - B) ≤ (p.toReal - 1) * schatten 𝕜 E F p (A - B) ^ 2 *
        (schatten 𝕜 E F p A ^ (p.toReal - 2) + schatten 𝕜 E F p B ^ (p.toReal - 2)) := by
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  set r := p.toReal
  let V := WithLp 2 (E × F)
  let J : (E →ₗ[𝕜] F) →+ (V →ₗ[𝕜] V) :=
    AddMonoidHom.mk' LinearMap.hermitianDilation LinearMap.hermitianDilation_add
  let N : (E →ₗ[𝕜] F) → ℝ := fun A ↦ schatten 𝕜 V V p A.hermitianDilation
  have hs (A : E →ₗ[𝕜] F) : A.hermitianDilation.IsSymmetric := A.isSymmetric_hermitianDilation
  -- The dilation scales the seminorm by `c = 2 ^ (1 / p)`.
  have hc : ((2 : ℝ) ^ (1 / r)) ^ r = 2 := by
    rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hN (A : E →ₗ[𝕜] F) : N A = 2 ^ (1 / r) * schatten 𝕜 E F p A := by
    refine (Real.rpow_left_inj (apply_nonneg _ _)
      (mul_nonneg (by positivity) (apply_nonneg _ _)) (by linarith : r ≠ 0)).1 ?_
    rw [Real.mul_rpow (by positivity) (apply_nonneg _ _), hc]
    exact A.schatten_hermitianDilation_rpow hp'
  have hscale (A B : E →ₗ[𝕜] F) : N A ^ (r - 2) * N B ^ 2 =
      2 * (schatten 𝕜 E F p A ^ (r - 2) * schatten 𝕜 E F p B ^ 2) := by
    rw [hN, hN, Real.mul_rpow (by positivity) (apply_nonneg _ _), mul_pow, mul_mul_mul_comm,
      rpow_sub_two_mul_sq (by linarith), hc]
  let Λ (A : E →ₗ[𝕜] F) : (E →ₗ[𝕜] F) →+ ℝ :=
    (AddMonoidHom.mulLeft (1 / 2 : ℝ)).comp (((hs A).dualityMap rfl r).comp J)
  have hΛ (A D : E →ₗ[𝕜] F) : Λ A D = 1 / 2 * (hs A).dualityMap rfl r D.hermitianDilation := by
    simp only [Λ, J, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.mk'_apply]
  refine ⟨Λ, fun A ↦ ?_, fun A B ↦ ?_⟩
  · have h := (hs A).dualityMap_self rfl hr
    rw [← (hs A).schatten_apply_rpow hp' rfl, A.schatten_hermitianDilation_rpow hp'] at h
    rw [hΛ, h]
    ring
  · have h := (hs A).dualityMap_sub_dualityMap_le (hs B) rfl hr
    have hhold (C : E →ₗ[𝕜] F) := sum_abs_rpow_mul_sq_norm_apply_le hp hp'
      (A.hermitianDilation - B.hermitianDilation) ((hs C).eigenvectorBasis rfl)
      ((hs C).eigenvalues rfl) (apply_nonneg _ _) ((hs C).schatten_apply_rpow hp' rfl).symm
    simp only [← LinearMap.hermitianDilation_sub] at h hhold
    have hA := (hhold A).trans_eq (hscale A (A - B))
    have hB := (hhold B).trans_eq (hscale B (A - B))
    have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add hA hB) (by linarith))
    rw [hΛ, hΛ]
    linarith

end TauCeti.UnitarilyInvariantSeminorm
