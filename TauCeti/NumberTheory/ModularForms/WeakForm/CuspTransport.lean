/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine
import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem

/-!
# Laurent expansions of weak forms under a change of cusp representative and period

Let `f` be a weak form of weight `k` on `Γ ≤ SL(2, ℤ)`. A cusp of `Γ` is represented by
`g ∈ SL(2, ℤ)`, and a natural number `p` is a *legal period* at `g` when `Γ` contains
`g Tᵖ g⁻¹`. Then `f ∣[k] g` is `p`-periodic and its cusp function at period `p` is meromorphic at
`0`, with no finite-index hypothesis, so it has a Laurent expansion
`laurentQExpansion p (f ∣[k] g)` in `exp (2 π i τ / p)`. This file compares these expansions for
all choices.

* Legal periods are attached to the cusp: they do not change when `g` is replaced by `γ g M` with
  `γ ∈ Γ` and `M` fixing `∞`, that is `M = ±Tʲ`.
* **Representatives.** If `g` and `g'` represent the same cusp, that is `γ g' ∞ = g ∞` for some
  `γ ∈ Γ`, then for some sign `ε` and some `j ∈ ℤ` the expansion at `g'` is `εᵏ` times the
  rescaling of the expansion at `g` by the `p`-th root of unity `𝕢 p j`: its coefficients are
  `εᵏ e^{2πijn/p} aₙ`. The sign and the phase are read off from `M = g⁻¹ γ g'`, so no compatible
  choice of representatives is needed. In particular the order of the expansion, hence the order
  of the pole, and the vanishing pattern of the principal part do not depend on the representative.
* **Periods.** Refining the period from `p` to `d p` substitutes `q ↦ q ᵈ`
  (`LaurentSeries.expand`). The two transports combine: at the period `d p` the expansion at `g'`
  is `εᵏ` times a rescaling of the expanded expansion at `g`.
* **Scalings.** Every real scaling matrix of the cusp `g ∞` with positive determinant is `g u`
  with `u = [a, b; 0, d]` and `a / d > 0`. The expansion of `f ∣[k] (g u)` at the period `p d / a`
  is a constant times the rescaling of the expansion at `g` by `𝕢 p (b / d)`.
* **Reconstruction.** Two weak forms of the same weight with a common legal period `p` at `g`
  and the same expansion there are equal. This is the `q`-expansion principle at an arbitrary
  cusp and period, for arbitrary groups.

The order-invariance statements use `LaurentSeries.orderTop_rescale`; the sign `ε` comes from
`TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero`.

## Main results

* `TauCeti.conj_T_pow_mem_mul_mul_iff`: legal periods depend only on the cusp.
* `TauCeti.IsWeakForm.periodic_slash_of_conj_T_pow_mem`,
  `TauCeti.IsWeakForm.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem`: periodicity and
  meromorphy at a legal period.
* `TauCeti.IsWeakForm.laurentQExpansion_slash_mul_of_c_eq_zero`: the transport along a right
  factor fixing `∞`.
* `TauCeti.IsWeakForm.exists_laurentQExpansion_slash_eq`: the transport between any two
  representatives of a cusp.
* `TauCeti.IsWeakForm.orderTop_laurentQExpansion_slash_eq`: the order at a cusp does not depend
  on the representative.
* `TauCeti.IsWeakForm.exists_laurentQExpansion_slash_eq_rescale_expand`: the combined transport
  for a change of representative and a refinement of the period.
* `TauCeti.IsWeakForm.laurentQExpansion_slash_mul_upperTriangular`: the transport to an arbitrary
  real scaling matrix `g u` of the cusp `g ∞`.
* `TauCeti.IsWeakForm.eq_of_laurentQExpansion_slash_eq`: the `q`-expansion principle at any cusp
  and legal period.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §1.2 (expansions in
  `q_h = e^{2πiτ/h}`) and §3.2, p. 74 (cusp widths and the stabilizer of `∞`).
-/

public noncomputable section

open Filter Function UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups Manifold

namespace TauCeti

open TauCeti.UpperHalfPlane

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} {g : SL(2, ℤ)} {p : ℕ}

/-! ### Legal periods -/

/-- An element fixing `∞` commutes with every power of `T`. -/
private theorem mul_T_pow_mul_inv_of_c_eq_zero {M : SL(2, ℤ)} (hM : M 1 0 = 0) (p : ℕ) :
    M * ModularGroup.T ^ p * M⁻¹ = ModularGroup.T ^ p := by
  have hT (j : ℤ) : ModularGroup.T ^ j * ModularGroup.T ^ p * (ModularGroup.T ^ j)⁻¹ =
      ModularGroup.T ^ p := by
    rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    ring
  rcases ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hM with h | h <;> rw [h]
  · exact hT _
  · have hinv : (-ModularGroup.T ^ (-M 0 1))⁻¹ = -(ModularGroup.T ^ (-M 0 1))⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
    simp only [hinv, neg_mul, mul_neg, neg_neg]
    exact hT _

/-- **Legal periods depend only on the cusp.** Replacing `g` by `γ g M`, with `γ ∈ Γ` and `M`
fixing `∞`, does not change whether `Γ` contains `g Tᵖ g⁻¹`. -/
theorem conj_T_pow_mem_mul_mul_iff {γ M : SL(2, ℤ)} (hγ : γ ∈ Γ) (hM : M 1 0 = 0) :
    γ * g * M * ModularGroup.T ^ p * (γ * g * M)⁻¹ ∈ Γ ↔
      g * ModularGroup.T ^ p * g⁻¹ ∈ Γ := by
  have he : γ * g * M * ModularGroup.T ^ p * (γ * g * M)⁻¹ =
      γ * (g * (M * ModularGroup.T ^ p * M⁻¹) * g⁻¹) * γ⁻¹ := by
    simp only [mul_inv_rev, mul_assoc]
  rw [he, mul_T_pow_mul_inv_of_c_eq_zero hM, Subgroup.mul_mem_cancel_right _ (inv_mem hγ),
    Subgroup.mul_mem_cancel_left _ hγ]

/-- A multiple of a legal period is a legal period. -/
theorem conj_T_pow_mul_mem {d : ℕ} (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) :
    g * ModularGroup.T ^ (d * p) * g⁻¹ ∈ Γ := by
  have h := Γ.pow_mem hΓ d
  rwa [conj_pow, ← pow_mul, mul_comm] at h

namespace IsWeakForm

/-- At a legal period `p`, the translate `f ∣[k] g` is `p`-periodic. -/
theorem periodic_slash_of_conj_T_pow_mem (hf : IsWeakForm Γ k f)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) :
    Periodic ((f ∣[k] g) ∘ ofComplex) ((p : ℝ) : ℂ) := by
  rw [TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff]
  intro τ
  have hT := ModularForm.slash_T_zpow_apply k p (f ∣[k] g) τ
  rw [zpow_natCast, Int.cast_natCast] at hT
  rw [← hT, ← SlashAction.slash_mul, ← inv_mul_cancel_right (g * ModularGroup.T ^ p) g,
    SlashAction.slash_mul, hf.slash_eq _ hΓ]

/-- At a legal period `p`, the cusp function of `f ∣[k] g` is meromorphic at `0`. No finiteness of
the index is needed: the growth clause of a weak form suffices. -/
theorem meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem (hf : IsWeakForm Γ k f)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) :
    MeromorphicAt (cuspFunction (p : ℝ) (f ∣[k] g)) 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Nat.cast_zero]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_zero_period
  obtain ⟨C, hC⟩ := hf.exists_isBigO_exp g
  refine TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp
    (by exact_mod_cast hp) (hf.periodic_slash_of_conj_T_pow_mem hΓ) (.of_forall fun τ ↦ ?_) hC
  rw [SL_slash]
  exact hf.mdifferentiable.slash k _ τ

/-! ### Change of representative -/

/-- Replacing `g` by `g Tʲ` rescales the expansion at a legal period `p` by `𝕢 p j`. -/
theorem laurentQExpansion_slash_mul_T_zpow (hf : IsWeakForm Γ k f) (hp : 0 < p)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) (j : ℤ) :
    laurentQExpansion p (f ∣[k] (g * ModularGroup.T ^ j)) =
      TauCeti.LaurentSeries.rescale (Units.mk0 (Periodic.qParam p (j : ℝ))
        (Periodic.qParam_ne_zero _)) (laurentQExpansion p (f ∣[k] g)) := by
  have hfun : f ∣[k] (g * ModularGroup.T ^ j) = fun τ ↦ (f ∣[k] g) ((j : ℝ) +ᵥ τ) := by
    funext τ
    rw [SlashAction.slash_mul, ModularForm.slash_T_zpow_apply]
  rw [hfun]
  exact laurentQExpansion_vadd (by exact_mod_cast hp) (hf.periodic_slash_of_conj_T_pow_mem hΓ)
    (hf.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem hΓ) j

/-- Replacing `g` by `-g` multiplies the expansion at a legal period by `(-1)ᵏ`. -/
theorem laurentQExpansion_slash_neg (hf : IsWeakForm Γ k f)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) :
    laurentQExpansion p (f ∣[k] (-g)) = (-1 : ℂ) ^ k • laurentQExpansion p (f ∣[k] g) := by
  rw [ModularForm.SL_slash_neg,
    laurentQExpansion_smul (hf.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem hΓ)]

/-- **Transport along a right factor fixing `∞`.** If `M 1 0 = 0`, then `M = ±Tʲ` and the
expansion of `f ∣[k] (g M)` at a legal period `p` is `(M₀₀)ᵏ` times the rescaling of the expansion
of `f ∣[k] g` by `𝕢 p (M₀₀ M₀₁)`. -/
theorem laurentQExpansion_slash_mul_of_c_eq_zero (hf : IsWeakForm Γ k f) (hp : 0 < p)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) {M : SL(2, ℤ)} (hM : M 1 0 = 0) :
    laurentQExpansion p (f ∣[k] (g * M)) =
      ((M 0 0 : ℤ) : ℂ) ^ k • TauCeti.LaurentSeries.rescale
        (Units.mk0 (Periodic.qParam p ((M 0 0 * M 0 1 : ℤ) : ℝ)) (Periodic.qParam_ne_zero _))
        (laurentQExpansion p (f ∣[k] g)) := by
  rcases ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hM with h | h
  · have h00 : M 0 0 = 1 := by
      rw [h]
      simp [ModularGroup.coe_T_zpow]
    conv_lhs => rw [h]
    rw [hf.laurentQExpansion_slash_mul_T_zpow hp hΓ, h00, one_mul, Int.cast_one, one_zpow,
      one_smul]
  · have h00 : M 0 0 = -1 := by
      rw [h]
      simp [ModularGroup.coe_T_zpow]
    have hΓ' : g * ModularGroup.T ^ (-M 0 1) * ModularGroup.T ^ p *
        (g * ModularGroup.T ^ (-M 0 1))⁻¹ ∈ Γ := by
      simpa using (conj_T_pow_mem_mul_mul_iff (Γ := Γ) (g := g) (p := p) (one_mem _)
        (by simp [ModularGroup.coe_T_zpow] : (ModularGroup.T ^ (-M 0 1)) 1 0 = 0)).mpr hΓ
    conv_lhs => rw [h, mul_neg]
    rw [hf.laurentQExpansion_slash_neg hΓ', hf.laurentQExpansion_slash_mul_T_zpow hp hΓ, h00,
      neg_one_mul]
    norm_cast

/-- **Transport between representatives of a cusp.** Let `p` be a legal period at `g`, and let
`g'` represent the same cusp, in the form `γ g' ∞ = g ∞` with `γ ∈ Γ`, that is
`(g⁻¹ γ g') 1 0 = 0`. Then for a sign `ε = ±1` and some `j`, the expansion at `g'` is `εᵏ` times
the rescaling by `𝕢 p j` of the expansion at `g`. -/
theorem exists_laurentQExpansion_slash_eq (hf : IsWeakForm Γ k f) (hp : 0 < p)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) {g' : SL(2, ℤ)}
    (hc : ∃ γ ∈ Γ, (g⁻¹ * γ * g') 1 0 = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ j : ℤ,
      laurentQExpansion p (f ∣[k] g') =
        (ε : ℂ) ^ k • TauCeti.LaurentSeries.rescale
          (Units.mk0 (Periodic.qParam p (j : ℝ)) (Periodic.qParam_ne_zero _))
          (laurentQExpansion p (f ∣[k] g)) := by
  obtain ⟨γ, hγ, hM⟩ := hc
  set M := g⁻¹ * γ * g'
  have hg' : f ∣[k] g' = f ∣[k] (g * M) := by
    rw [show g * M = γ * g' by simp only [M, mul_assoc, mul_inv_cancel_left],
      SlashAction.slash_mul, hf.slash_eq γ hγ]
  have hdet : M 0 0 * M 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hM, mul_zero, sub_zero] using M.det_coe
  refine ⟨M 0 0, Int.eq_one_or_neg_one_of_mul_eq_one hdet, M 0 0 * M 0 1, ?_⟩
  rw [hg', hf.laurentQExpansion_slash_mul_of_c_eq_zero hp hΓ hM]

/-- **The order at a cusp does not depend on the representative.** -/
theorem orderTop_laurentQExpansion_slash_eq (hf : IsWeakForm Γ k f) (hp : 0 < p)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) {g' : SL(2, ℤ)}
    (hc : ∃ γ ∈ Γ, (g⁻¹ * γ * g') 1 0 = 0) :
    (laurentQExpansion p (f ∣[k] g')).orderTop = (laurentQExpansion p (f ∣[k] g)).orderTop := by
  obtain ⟨ε, hε, j, h⟩ := hf.exists_laurentQExpansion_slash_eq hp hΓ hc
  have hε0 : (ε : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (by rcases hε with rfl | rfl <;> norm_num)
  rw [h, ← TauCeti.LaurentSeries.orderTop_rescale (Units.mk0 (Periodic.qParam p (j : ℝ))
    (Periodic.qParam_ne_zero _)) (laurentQExpansion p (f ∣[k] g))]
  set X := TauCeti.LaurentSeries.rescale (Units.mk0 (Periodic.qParam p (j : ℝ))
    (Periodic.qParam_ne_zero _)) (laurentQExpansion p (f ∣[k] g))
  refine le_antisymm ?_ (not_lt.mp (HahnSeries.orderTop_smul_not_lt _ X))
  have h2 := HahnSeries.orderTop_smul_not_lt ((ε : ℂ) ^ k)⁻¹ ((ε : ℂ) ^ k • X)
  rw [smul_smul, inv_mul_cancel₀ hε0, one_smul] at h2
  exact not_lt.mp h2

/-! ### Real scaling matrices -/

/-- Slashing by a real upper-triangular matrix with positive diagonal is a translation after a
positive rescaling, times a constant. -/
private theorem slash_upperTriangular_eq (F : ℍ → ℂ) {u : GL (Fin 2) ℝ} (hu : u 1 0 = 0)
    (hc : 0 < u 0 0 / u 1 1) :
    F ∣[k] u = (((|u.det.val| : ℝ) : ℂ) ^ (k - 1) * ((u 1 1 : ℝ) : ℂ) ^ (-k)) •
      fun τ ↦ F ((u 0 1 / u 1 1 : ℝ) +ᵥ ((⟨u 0 0 / u 1 1, hc⟩ : {x : ℝ // 0 < x}) • τ)) := by
  have hd0 : u 1 1 ≠ 0 := by
    rintro h
    rw [h, div_zero] at hc
    exact lt_irrefl 0 hc
  have hdet : 0 < u.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hu, mul_zero, sub_zero]
    have := mul_pos hc (mul_self_pos.mpr hd0)
    rwa [show u 0 0 / u 1 1 * (u 1 1 * u 1 1) = u 0 0 * u 1 1 by field_simp] at this
  funext τ
  have hpt : u • τ = (u 0 1 / u 1 1 : ℝ) +ᵥ
      ((⟨u 0 0 / u 1 1, hc⟩ : {x : ℝ // 0 < x}) • τ) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.coe_vadd,
      UpperHalfPlane.coe_pos_real_smul, num, denom, hu]
    have hd' : ((u 1 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
    simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.real_smul, Complex.ofReal_div]
    field_simp
    ring
  have hσ : σ u = ContinuousAlgEquiv.refl ℝ ℂ := by
    simp only [σ, hdet, ↓reduceIte]
  rw [ModularForm.slash_apply, hσ, hpt, denom, hu]
  simp only [ContinuousAlgEquiv.refl_apply, Complex.ofReal_zero, zero_mul, zero_add,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Arbitrary real scalings.** Let `p > 0` be a legal period at `g` and let `u` be a real
upper-triangular matrix `[a, b; 0, d]` with `a / d > 0`, that is with positive determinant, so
that `g u` is another scaling matrix of the cusp `g ∞`. The expansion of `f ∣[k] (g u)` at the
period `p d / a` is the constant `|ad|ᵏ⁻¹ d⁻ᵏ` times the rescaling by `𝕢 p (b / d)` of the
expansion of `f ∣[k] g` at the period `p`. -/
theorem laurentQExpansion_slash_mul_upperTriangular (hf : IsWeakForm Γ k f) (hp : 0 < p)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) {u : GL (Fin 2) ℝ} (hu : u 1 0 = 0)
    (hc : 0 < u 0 0 / u 1 1) :
    laurentQExpansion ((p : ℝ) / (u 0 0 / u 1 1)) (f ∣[k] (mapGL ℝ g * u)) =
      (((|u.det.val| : ℝ) : ℂ) ^ (k - 1) * ((u 1 1 : ℝ) : ℂ) ^ (-k)) •
        TauCeti.LaurentSeries.rescale (Units.mk0 (Periodic.qParam p ((u 0 1 / u 1 1 : ℝ) : ℂ))
          (Periodic.qParam_ne_zero _)) (laurentQExpansion p (f ∣[k] g)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set c : {x : ℝ // 0 < x} := ⟨u 0 0 / u 1 1, hc⟩
  have hper := hf.periodic_slash_of_conj_T_pow_mem hΓ
  have hmer := hf.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem hΓ
  have hmer' := meromorphicAt_cuspFunction_vadd hp' hper hmer (u 0 1 / u 1 1)
  have hslash : f ∣[k] (mapGL ℝ g * u) = (f ∣[k] g) ∣[k] u := by
    rw [SlashAction.slash_mul, ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  rw [hslash, slash_upperTriangular_eq _ hu hc]
  rw [show (p : ℝ) / (u 0 0 / u 1 1) = (p : ℝ) / (c : ℝ) from rfl,
    laurentQExpansion_smul (meromorphicAt_cuspFunction_pos_real_smul hp' c hmer'),
    laurentQExpansion_pos_real_smul hp' c hmer', laurentQExpansion_vadd hp' hper hmer]

/-! ### Refining the period -/

/-- **Change of representative and refinement of the period.** Let `p` be a legal period at `g`,
let `g'` represent the same cusp, and let `d ≥ 1`. Then, for a sign `ε = ±1` and some `j`, the
expansion of `f ∣[k] g'` at the period `d p` is `εᵏ` times the rescaling by `𝕢 (d p) j` of the
expansion of `f ∣[k] g` at the period `p` with `q` replaced by `q ᵈ`. -/
theorem exists_laurentQExpansion_slash_eq_rescale_expand (hf : IsWeakForm Γ k f) (hp : 0 < p)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) (d : ℕ+) {g' : SL(2, ℤ)}
    (hc : ∃ γ ∈ Γ, (g⁻¹ * γ * g') 1 0 = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ j : ℤ,
      laurentQExpansion (((d : ℕ) * p : ℕ) : ℝ) (f ∣[k] g') =
        (ε : ℂ) ^ k • TauCeti.LaurentSeries.rescale
          (Units.mk0 (Periodic.qParam (((d : ℕ) * p : ℕ) : ℝ) (j : ℝ))
            (Periodic.qParam_ne_zero _))
          (_root_.LaurentSeries.expand ℂ d (laurentQExpansion p (f ∣[k] g))) := by
  have hdp : 0 < (d : ℕ) * p := Nat.mul_pos d.pos hp
  obtain ⟨ε, hε, j, h⟩ :=
    hf.exists_laurentQExpansion_slash_eq hdp (conj_T_pow_mul_mem hΓ) hc
  refine ⟨ε, hε, j, ?_⟩
  rw [h, Nat.cast_mul, laurentQExpansion_pnat_mul (hf.periodic_slash_of_conj_T_pow_mem hΓ)
    (hf.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem hΓ) d]

/-! ### Reconstruction -/

/-- **The `q`-expansion principle at any cusp.** Two weak forms of the same weight, on possibly
different groups, with a common legal period `p > 0` at `g` and the same expansion at `g` there,
are equal. -/
theorem eq_of_laurentQExpansion_slash_eq {Γ' : Subgroup SL(2, ℤ)} {f' : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (hf' : IsWeakForm Γ' k f') (hp : 0 < p)
    (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) (hΓ' : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ')
    (h : laurentQExpansion p (f ∣[k] g) = laurentQExpansion p (f' ∣[k] g)) : f = f' := by
  have hev := (laurentQExpansion_eq_laurentQExpansion_iff (by exact_mod_cast hp)
    (hf.periodic_slash_of_conj_T_pow_mem hΓ) (hf'.periodic_slash_of_conj_T_pow_mem hΓ')
    (hf.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem hΓ)
    (hf'.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem hΓ')).mp h
  have heq : f ∣[k] g = f' ∣[k] g :=
    TauCeti.UpperHalfPlane.eq_of_eventuallyEq_atImInfty
      ((UpperHalfPlane.mdifferentiable_iff.mp (hf.slash g).mdifferentiable).analyticOnNhd
        isOpen_upperHalfPlaneSet)
      ((UpperHalfPlane.mdifferentiable_iff.mp (hf'.slash g).mdifferentiable).analyticOnNhd
        isOpen_upperHalfPlaneSet) hev
  calc f = (f ∣[k] g) ∣[k] g⁻¹ := by
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    _ = (f' ∣[k] g) ∣[k] g⁻¹ := by rw [heq]
    _ = f' := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

end IsWeakForm

end TauCeti
