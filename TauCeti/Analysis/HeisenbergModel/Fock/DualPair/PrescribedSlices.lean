/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PrescribedSlices
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.Topology.Algebra.Matrix.Curry
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Topology.Algebra.Support

/-!
# Fock vectors with values in the orbits of the unitary pair action

Let `T` be a finite type of places and let `h` be a mixed model with values in the Fock space of
the signs `(w, r, c) ↦ ε r * ε' c`, on which the pairs `(u, v)` of families of `U(ε)` and `U(ε')`
act by `TauCeti.Fock.piPairWeil`. For `τ` smooth with compact support and `u`, `v` smooth families,
some Fock vector with finite moments has the values `τ(x) ω(u(x), v(x)) ξ`.

The *exchange section* is such a family of values on families `x = (x_w)_w` of frames, that is of
`R × Q` matrices. For a bump function `σ` and a unitary matrix `k(y)` for each frame `y`, its value
is `∏_w σ(y_w) σ(x'_w) φ_w(x'_w) · ω(k(y), 1) ξ`, with the moved frames `x'_w = k(y_w)⁻¹ x_w`. If
`y_w = z(x_w)` at each place, for a map `z` of frames, and `k` is continuous, it has compact support
in `x`, since `x_w = k(y_w) x'_w` with `y_w` and `x'_w` in the support of `σ`.

## Main definitions

* `TauCeti.Fock.exchangeSection`: the exchange section.

## Main results

* `TauCeti.Fock.MixedModel.exists_hasFiniteMoments_slice_eq_piPairWeil`: vectors with the values
  `τ(x) ω(u(x), v(x)) ξ`.
* `TauCeti.Fock.piPairWeil_exchangeSection`: a pair `(g, v)` with `g_w = k(y_w)⁻¹` sends the
  exchange section to a multiple of `ω(1, v) ξ`.
* `TauCeti.Fock.MixedModel.exists_hasFiniteMoments_slice_eq_exchangeSection`: vectors with the
  values of the exchange section at `y_w = z(x_w)`, for a smooth map `z` of frames.

## Provenance

Adapted from `New.Exchange.unitaryMovedFrame`,
`New.Exchange.exchangeSection`, `New.Exchange.realPairWeil_exchangeSection` and
`New.Exchange.exists_isSchwartzVector_exchangeSection` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source has a bump function on families of
frames `Matrix (b ⊕ n) b ℂ`, the function `φ_w(x) = conj (det x₁)^{2 M_w}` of the upper square
block `x₁` of `x`, and an external product for `ξ`; here `φ_w` is any smooth function, `ξ` any
vector with finite moments, and the bump function on families is a product over the places.
-/

public noncomputable section

open Function Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace TauCeti.Fock

variable {R C Q T : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [Fintype Q]
  [Fintype T] {ε : R → ℤˣ} {ε' : C → ℤˣ}

variable {ι' p : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype p] [DecidableEq p] [DecidableEq T]
  {ε₁ : ι' → ℤˣ}

/-- **Fock vectors with prescribed values in the orbits of the pair action.** Let `τ` be smooth with
compact support, `u` and `v` families of unitary matrices with smooth entries and `ξ` a Fock vector
with finite moments. In a mixed model with values in the Fock space of `ξ`, some Fock vector with
finite moments has the value `τ(x) ω(u(x), v(x)) ξ` at every `x`. -/
theorem MixedModel.exists_hasFiniteMoments_slice_eq_piPairWeil
    (h : MixedModel p ε₁ (blockSign T (pairSigns ε ε'))) (γ γ' : T → ℤ) {τ : (p → ℂ) → ℂ}
    (hτ : ContDiff ℝ ∞ τ) (hτ_supp : HasCompactSupport τ) {u : (p → ℂ) → T → unitaryGroup ε}
    {v : (p → ℂ) → T → unitaryGroup ε'}
    (hu : ∀ w i j, ContDiff ℝ ∞ fun x ↦ ((u x w : GL R ℂ) : Matrix R R ℂ) i j)
    (hv : ∀ w i j, ContDiff ℝ ∞ fun x ↦ ((v x w : GL C ℂ) : Matrix C C ℂ) i j)
    {ξ : FockSpace (blockSign T (pairSigns ε ε'))} (hξ : HasFiniteMoments ξ) :
    ∃ Φ : FockSpace ε₁, HasFiniteMoments Φ ∧
      ∀ x, h.slice x Φ = τ x • piPairWeil ε ε' T γ γ' (u x, v x) ξ := by
  obtain ⟨Φ, hΦ, h_eq⟩ := h.exists_hasFiniteMoments_slice_eq
    (hτ.mul (contDiff_piPairCharacter γ γ' hu hv)) hτ_supp.mul_right
    (u := fun x ↦ piPairHom ε ε' T (u x, v x)) (contDiff_piPairHom_apply hu hv) hξ
  refine ⟨Φ, hΦ, fun x ↦ ?_⟩
  rw [h_eq, piPairWeil_def, _root_.smul_apply, smul_smul]

/-! ### The exchange section -/

/-- The **exchange section** at the families `y`, `x` of frames: the vector
`∏_w σ(y_w) σ(x'_w) φ_w(x'_w) · ω(k(y), 1) ξ` with the moved frames `x'_w = k(y_w)⁻¹ x_w`, for the
pair action `ω` of weights `γ`, `γ'`. -/
def exchangeSection (γ γ' : T → ℤ) (σ : Matrix R Q ℂ → ℝ) (k : Matrix R Q ℂ → unitaryGroup ε)
    (φ : T → Matrix R Q ℂ → ℂ) (ξ : FockSpace (blockSign T (pairSigns ε ε')))
    (y x : T → Matrix R Q ℂ) : FockSpace (blockSign T (pairSigns ε ε')) :=
  (∏ w, (σ (y w) * σ (((((k (y w))⁻¹ : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) * x w) : ℝ) *
      φ w (((((k (y w))⁻¹ : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) * x w)) •
    piPairWeil ε ε' T γ γ' (fun w ↦ k (y w), 1) ξ

omit [Fintype Q] in
/-- The defining formula of the exchange section. -/
theorem exchangeSection_def (γ γ' : T → ℤ) (σ : Matrix R Q ℂ → ℝ)
    (k : Matrix R Q ℂ → unitaryGroup ε) (φ : T → Matrix R Q ℂ → ℂ)
    (ξ : FockSpace (blockSign T (pairSigns ε ε'))) (y x : T → Matrix R Q ℂ) :
    exchangeSection γ γ' σ k φ ξ y x =
      (∏ w, (σ (y w) * σ (((((k (y w))⁻¹ : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) * x w) : ℝ) *
          φ w (((((k (y w))⁻¹ : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) * x w)) •
        piPairWeil ε ε' T γ γ' (fun w ↦ k (y w), 1) ξ :=
  (rfl)

omit [Fintype Q] in
/-- **Moving the exchange section back.** If `g_w = k(y_w)⁻¹` at every place, whenever all `σ(y_w)`
are nonzero, then `ω(g, v)` sends the exchange section to
`∏_w σ(y_w) σ(g_w x_w) φ_w(g_w x_w) · ω(1, v) ξ`. For `v = 1` this is a multiple of `ξ`. -/
theorem piPairWeil_exchangeSection (γ γ' : T → ℤ) (σ : Matrix R Q ℂ → ℝ)
    (k : Matrix R Q ℂ → unitaryGroup ε) (φ : T → Matrix R Q ℂ → ℂ)
    (ξ : FockSpace (blockSign T (pairSigns ε ε'))) {y : T → Matrix R Q ℂ}
    (x : T → Matrix R Q ℂ) {g : T → unitaryGroup ε} (v : T → unitaryGroup ε')
    (hg : (∀ w, σ (y w) ≠ 0) → ∀ w, g w * k (y w) = 1) :
    piPairWeil ε ε' T γ γ' (g, v) (exchangeSection γ γ' σ k φ ξ y x) =
      (∏ w, (σ (y w) * σ (((g w : GL R ℂ) : Matrix R R ℂ) * x w) : ℝ) *
          φ w (((g w : GL R ℂ) : Matrix R R ℂ) * x w)) •
        piPairWeil ε ε' T γ γ' (1, v) ξ := by
  by_cases hy : ∀ w, σ (y w) ≠ 0
  · have hinv (w : T) : (k (y w))⁻¹ = g w := (eq_inv_of_mul_eq_one_left (hg hy w)).symm
    have hmul : (g, v) * (fun w ↦ k (y w), 1) = ((1, v) : (T → _) × (T → _)) :=
      Prod.ext (funext (hg hy)) (mul_one v)
    simp only [exchangeSection_def, hinv, map_smul]
    rw [← hmul, map_mul, mul_apply_eq_comp]
  · -- one factor `σ(y_w)` vanishes, so both sides are zero
    push Not at hy
    obtain ⟨w, hw⟩ := hy
    rw [exchangeSection_def, Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw]),
      Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw]), zero_smul, zero_smul, map_zero]

omit [Fintype Q] in
/-- For `σ` of compact support, `σ(z x) σ(k(z x)⁻¹ x)` has compact support in the frame `x`: on its
support `x = k(y) x'` with `y` and `x'` in the support of `σ`. -/
private theorem hasCompactSupport_mul_comp_inv_mul {σ : Matrix R Q ℂ → ℝ}
    (hσ : HasCompactSupport σ) {k : Matrix R Q ℂ → unitaryGroup ε}
    (hk : Continuous fun y ↦ ((k y : GL R ℂ) : Matrix R R ℂ)) (z : Matrix R Q ℂ → Matrix R Q ℂ) :
    HasCompactSupport fun x ↦
      σ (z x) * σ (((((k (z x))⁻¹ : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) * x) := by
  have h_cont : Continuous fun q : Matrix R Q ℂ × Matrix R Q ℂ ↦
      ((k q.1 : GL R ℂ) : Matrix R R ℂ) * q.2 :=
    (hk.comp continuous_fst).matrix_mul continuous_snd
  refine .of_support_subset_isCompact ((hσ.prod hσ).image h_cont) fun x hx ↦ ?_
  refine ⟨(z x, ((((k (z x))⁻¹ : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) * x),
    ⟨subset_tsupport _ (left_ne_zero_of_mul hx), subset_tsupport _ (right_ne_zero_of_mul hx)⟩, ?_⟩
  dsimp only
  simp [← Matrix.mul_assoc]

/-- **Fock vectors with the values of the exchange section.** Let `σ` be smooth with compact
support, let `k`, `z` and the functions `φ_w` be smooth, and let `ξ` have finite moments. In a mixed
model along the families of frames, some Fock vector with finite moments has the value
`exchangeSection γ γ' σ k φ ξ (z ∘ x) x` at every family `x` of frames. -/
theorem MixedModel.exists_hasFiniteMoments_slice_eq_exchangeSection [DecidableEq Q]
    (h : MixedModel (T × R × Q) ε₁ (blockSign T (pairSigns ε ε'))) (γ γ' : T → ℤ)
    {σ : Matrix R Q ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ_supp : HasCompactSupport σ)
    {k : Matrix R Q ℂ → unitaryGroup ε}
    (hk : ContDiff ℝ ∞ fun y ↦ ((k y : GL R ℂ) : Matrix R R ℂ))
    {z : Matrix R Q ℂ → Matrix R Q ℂ} (hz : ContDiff ℝ ∞ z) {φ : T → Matrix R Q ℂ → ℂ}
    (hφ : ∀ w, ContDiff ℝ ∞ (φ w)) {ξ : FockSpace (blockSign T (pairSigns ε ε'))}
    (hξ : HasFiniteMoments ξ) :
    ∃ Φ : FockSpace ε₁, HasFiniteMoments Φ ∧ ∀ x, h.slice x Φ =
      exchangeSection γ γ' σ k φ ξ (z ∘ curryCLE ℂ T R Q x) (curryCLE ℂ T R Q x) := by
  -- The moved frame, and the scalar factor of the section at one place.
  let m (x : Matrix R Q ℂ) : Matrix R Q ℂ :=
    ((((k (z x))⁻¹ : unitaryGroup ε) : GL R ℂ) : Matrix R R ℂ) * x
  let f (w : T) (x : Matrix R Q ℂ) : ℂ := (σ (z x) * σ (m x) : ℝ) * φ w (m x)
  have h_entry (i j : R) : ContDiff ℝ ∞ fun y ↦ ((k y : GL R ℂ) : Matrix R R ℂ) i j :=
    (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp hk
  have h_move : ContDiff ℝ ∞ m := by
    have h_star : ContDiff ℝ ∞ fun x ↦ ((k (z x) : GL R ℂ) : Matrix R R ℂ)ᴴ * signMatrix ε :=
      (contDiff_frobenius_conjTranspose_mul (signMatrix ε)).comp (hk.comp hz)
    have h_mul := contDiff_frobenius_mul.comp
      ((contDiff_const (c := signMatrix ε)).prodMk
        (contDiff_frobenius_mul.comp (h_star.prodMk contDiff_id)))
    simpa only [m, val_inv_unitaryGroup, Function.comp_def, id_eq, Matrix.mul_assoc] using h_mul
  have hf (w : T) : ContDiff ℝ ∞ (f w) :=
    (Complex.ofRealCLM.contDiff.comp ((hσ.comp hz).mul (hσ.comp h_move))).mul ((hφ w).comp h_move)
  have hf_supp (w : T) : HasCompactSupport (f w) :=
    ((hasCompactSupport_mul_comp_inv_mul hσ_supp hk.continuous z).comp_left
      Complex.ofReal_zero).mul_right
  have h_place (w : T) : ContDiff ℝ ∞ fun x ↦ curryCLE ℂ T R Q x w :=
    contDiff_pi.1 ((curryCLE ℂ T R Q).contDiff.restrict_scalars ℝ) w
  have hτ_supp : HasCompactSupport fun x ↦ ∏ w, f w (curryCLE ℂ T R Q x w) :=
    (HasCompactSupport.fintype_prod hf_supp).comp_homeomorph (curryCLE ℂ T R Q).toHomeomorph
  obtain ⟨Φ, hΦ, h_eq⟩ := h.exists_hasFiniteMoments_slice_eq_piPairWeil γ γ'
    (contDiff_prod fun w _ ↦ (hf w).comp (h_place w)) hτ_supp
    (u := fun x w ↦ k (z (curryCLE ℂ T R Q x w))) (v := 1)
    (fun w i j ↦ (h_entry i j).comp (hz.comp (h_place w))) (fun _ _ _ ↦ contDiff_const) hξ
  refine ⟨Φ, hΦ, fun x ↦ ?_⟩
  simp only [h_eq, exchangeSection_def, f, m, Function.comp_apply, Pi.one_def]

end TauCeti.Fock
