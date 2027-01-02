/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Dirichlet energy on planar tests and its dual norm

Let `D ⊆ ℂ` and write `Test D` for the smooth compactly supported real test functions on the
interior of `D`. The covariance of the planar Gaussian free field with zero boundary conditions is
governed by two quadratic forms. On tests it is the normalized Dirichlet energy
`E(f, g) = (2π)⁻¹ ∫ ⟪∇f, ∇g⟫`. On real linear forms `L` on the tests it is the squared dual norm
`q_D(L) = sup {L(f)² : E(f, f) ≤ 1}`, with the value `+∞` retained. The linear forms of finite
dual norm are the *charges*; for bounded `D` they include integration against test densities and
against uniform probabilities on interior circles. The Gaussian free field is indexed by the
charges, its value at a charge `L` having variance `q_D(L)`.

This file identifies the charges with the homogeneous Sobolev space `D^{1,2}_0` of the interior
of `D` (`TauCeti.D1p0`), the completion of the tests for the gradient norm. The rescaled gradient
`embed D f = ∇f / √(2π)` is a dense linear embedding of the tests preserving `E`, every charge `L`
has a unique Riesz representative `v_L` with `L(f) = ⟪v_L, embed D f⟫` and `‖v_L‖² = q_D(L)`, and
`L ↦ v_L` is a linear equivalence. Consequently the polarized dual norm `dualCov` is the inner
product of representatives, and the forms `J f = E(f, ·)` are dense among the charges for the
dual norm.

## Main declarations

* `TauCeti.GaussianFreeField.energy`: the normalized Dirichlet form `E` on tests, positive
  definite (`TauCeti.GaussianFreeField.energy_self_eq_zero_iff`).
* `TauCeti.GaussianFreeField.embed`: the rescaled gradient embedding into `D^{1,2}_0`, with
  `TauCeti.GaussianFreeField.inner_embed` and `TauCeti.GaussianFreeField.denseRange_embed`.
* `TauCeti.GaussianFreeField.dualSq`: the squared dual norm `q_D`, with
  `TauCeti.GaussianFreeField.dualSq_le_ofReal_iff`.
* `TauCeti.GaussianFreeField.chargeSubmodule` and `TauCeti.GaussianFreeField.Charge`: the linear
  forms of finite dual norm.
* `TauCeti.GaussianFreeField.representative`: the linear equivalence `L ↦ v_L` between charges and
  `D^{1,2}_0`, characterized by `TauCeti.GaussianFreeField.eq_representative_iff`, with
  `TauCeti.GaussianFreeField.norm_representative_sq` and
  `TauCeti.GaussianFreeField.exists_representative`.
* `TauCeti.GaussianFreeField.dualCov_eq_inner`: the polarized dual norm is the inner product of
  representatives.
* `TauCeti.GaussianFreeField.dualSq_energy` and
  `TauCeti.GaussianFreeField.exists_dualSq_sub_energy_lt`: the forms `J f` have dual norm `E(f, f)`
  and are dense among the charges.

## References

* N. Berestycki and E. Powell, *Gaussian free field and Liouville quantum gravity*, author
  manuscript (2025), Sections 1.5 and 1.8, for the Dirichlet inner product, the Sobolev space
  `H¹₀` and the Gaussian free field indexed by its dual.
-/

public section

noncomputable section

namespace TauCeti.GaussianFreeField

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal Gradient RealInnerProductSpace Topology

/-- The open carrier of the tests on `D ⊆ ℂ`: the interior of `D`, which is `D` itself when `D` is
open. -/
def domain (D : Set ℂ) : Opens ℂ := ⟨interior D, isOpen_interior⟩

@[simp]
theorem coe_domain (D : Set ℂ) : (domain D : Set ℂ) = interior D := by
  rw [domain, Opens.coe_mk]

/-- The real smooth compactly supported test functions on the interior of `D`. -/
abbrev Test (D : Set ℂ) := 𝓓(domain D, ℝ)

variable {D : Set ℂ}

/-! ### The gradient embedding and the Dirichlet energy -/

/-- The rescaled gradient embedding `f ↦ ∇f / √(2π)` of the tests on `D` into the homogeneous
Sobolev space `D^{1,2}_0` of the interior of `D`. The factor makes it preserve the normalized
Dirichlet energy `TauCeti.GaussianFreeField.energy`. -/
def embed (D : Set ℂ) : Test D →ₗ[ℝ] D1p0 volume (domain D) 2 :=
  (Real.sqrt (2 * Real.pi))⁻¹ • D1p0.ofTestFunctionₗ volume (domain D) 2

theorem embed_apply (f : Test D) :
    embed D f = (Real.sqrt (2 * Real.pi))⁻¹ • D1p0.ofTestFunctionₗ volume (domain D) 2 f := by
  rw [embed, LinearMap.smul_apply]

/-- The normalized Dirichlet integral of two tests is the inner product of their embeddings. -/
private theorem integral_inner_gradient_eq_inner_embed (f g : Test D) :
    (2 * Real.pi)⁻¹ * ∫ z : ℂ, ⟪∇ (f : ℂ → ℝ) z, ∇ (g : ℂ → ℝ) z⟫ = ⟪embed D f, embed D g⟫ := by
  rw [embed_apply, embed_apply, real_inner_smul_left, real_inner_smul_right,
    D1p0.inner_ofTestFunctionₗ, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (by positivity)]

/-- **The normalized Dirichlet energy** `E(f, g) = (2π)⁻¹ ∫ ⟪∇f, ∇g⟫` of two tests on `D`, as a
symmetric bilinear form. The partial application `energy D f` is the linear form `J f = E(f, ·)`. -/
def energy (D : Set ℂ) : LinearMap.BilinForm ℝ (Test D) :=
  LinearMap.mk₂ ℝ (fun f g => (2 * Real.pi)⁻¹ * ∫ z : ℂ, ⟪∇ (f : ℂ → ℝ) z, ∇ (g : ℂ → ℝ) z⟫)
    (fun f f' g => by simp only [integral_inner_gradient_eq_inner_embed, map_add, inner_add_left])
    (fun c f g => by
      simp only [integral_inner_gradient_eq_inner_embed, map_smul, real_inner_smul_left,
        smul_eq_mul])
    (fun f g g' => by
      simp only [integral_inner_gradient_eq_inner_embed, map_add, inner_add_right])
    (fun c f g => by
      simp only [integral_inner_gradient_eq_inner_embed, map_smul, real_inner_smul_right,
        smul_eq_mul])

theorem energy_apply (f g : Test D) :
    energy D f g = (2 * Real.pi)⁻¹ * ∫ z : ℂ, ⟪∇ (f : ℂ → ℝ) z, ∇ (g : ℂ → ℝ) z⟫ := by
  rw [energy, LinearMap.mk₂_apply]

/-- The embedding `TauCeti.GaussianFreeField.embed` carries the Dirichlet energy to the inner
product of `D^{1,2}_0`. -/
theorem inner_embed (f g : Test D) : ⟪embed D f, embed D g⟫ = energy D f g :=
  (integral_inner_gradient_eq_inner_embed f g).symm

theorem norm_embed_sq (f : Test D) : ‖embed D f‖ ^ 2 = energy D f f := by
  rw [← real_inner_self_eq_norm_sq, inner_embed]

theorem energy_comm (f g : Test D) : energy D f g = energy D g f := by
  rw [← inner_embed, real_inner_comm, inner_embed]

theorem energy_self_nonneg (f : Test D) : 0 ≤ energy D f f := by
  rw [← norm_embed_sq]
  positivity

/-- **Positive definiteness of the Dirichlet energy**: only the zero test has zero energy. -/
theorem energy_self_eq_zero_iff {f : Test D} : energy D f f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  -- A test of zero energy has vanishing gradient, so it is constant on the plane, and its
  -- compact support forces the constant to vanish.
  have hgrad (z : ℂ) : ∇ (f : ℂ → ℝ) z = 0 := by
    by_contra hz
    have hpos : 0 < ∫ w : ℂ, ⟪∇ (f : ℂ → ℝ) w, ∇ (f : ℂ → ℝ) w⟫ :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := z) (by fun_prop)
        (f.hasCompactSupport.gradient.comp_left (g := fun v : ℂ => ⟪v, v⟫) (inner_zero_left _))
        (fun w => real_inner_self_nonneg) (by simpa using hz)
    rw [energy_apply] at h
    have : 0 < (2 * Real.pi)⁻¹ * ∫ w : ℂ, ⟪∇ (f : ℂ → ℝ) w, ∇ (f : ℂ → ℝ) w⟫ :=
      mul_pos (by positivity) hpos
    exact this.ne' h
  have hconst : ∀ z w, f z = f w := is_const_of_fderiv_eq_zero
    (f.contDiff.differentiable (by simp)) fun z => by
      rw [← toDual_gradient, hgrad z, map_zero]
  obtain ⟨w, hw⟩ : ∃ w, w ∉ tsupport (f : ℂ → ℝ) := by
    by_contra! hw
    exact f.hasCompactSupport.isCompact.ne_univ (eq_univ_of_forall hw)
  exact TestFunction.ext fun z => by
    rw [hconst z w, image_eq_zero_of_notMem_tsupport hw]
    rfl

theorem energy_self_pos {f : Test D} (hf : f ≠ 0) : 0 < energy D f f :=
  (energy_self_nonneg f).lt_of_ne' (energy_self_eq_zero_iff.not.2 hf)

theorem embed_injective (D : Set ℂ) : Function.Injective (embed D) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => energy_self_eq_zero_iff.1 ?_
  rw [← norm_embed_sq, hf, norm_zero, sq, mul_zero]

/-- The tests are dense in `D^{1,2}_0` through the rescaled gradient embedding. -/
theorem denseRange_embed (D : Set ℂ) : DenseRange (embed D) := by
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  exact (Homeomorph.smulOfNeZero _ hc).surjective.denseRange.comp
    D1p0.denseRange_ofTestFunctionₗ (Homeomorph.smulOfNeZero _ hc).continuous

/-! ### The squared dual norm -/

/-- **The squared dual norm** `q_D(L) = sup {L(f)² : E(f, f) ≤ 1}` of a real function `L` on the
tests on `D`, with the value `+∞` retained. -/
def dualSq (D : Set ℂ) (L : Test D → ℝ) : ℝ≥0∞ :=
  ⨆ (f : Test D) (_ : energy D f f ≤ 1), ENNReal.ofReal (L f ^ 2)

theorem ofReal_sq_le_dualSq (L : Test D → ℝ) {f : Test D} (hf : energy D f f ≤ 1) :
    ENNReal.ofReal (L f ^ 2) ≤ dualSq D L :=
  le_iSup₂ (f := fun (f : Test D) (_ : energy D f f ≤ 1) => ENNReal.ofReal (L f ^ 2)) f hf

/-- A linear form of finite dual norm is bounded by its dual norm against the energy. -/
theorem sq_le_toReal_dualSq_mul_energy (L : Test D →ₗ[ℝ] ℝ) (hL : dualSq D L ≠ ⊤)
    (f : Test D) : L f ^ 2 ≤ (dualSq D L).toReal * energy D f f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have he := energy_self_pos hf
  set s := Real.sqrt (energy D f f)
  have hss : s ^ 2 = energy D f f := Real.sq_sqrt he.le
  have hg : energy D (s⁻¹ • f) (s⁻¹ • f) = 1 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, hss, inv_mul_cancel₀ he.ne']
  have hle := ENNReal.toReal_mono hL (ofReal_sq_le_dualSq L hg.le)
  rw [ENNReal.toReal_ofReal (sq_nonneg _), map_smul, smul_eq_mul, mul_pow, inv_pow, hss] at hle
  rwa [inv_mul_le_iff₀ he, mul_comm] at hle

/-- **Characterization of the dual norm** of a linear form by the energy bound. -/
theorem dualSq_le_ofReal_iff (L : Test D →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) :
    dualSq D L ≤ ENNReal.ofReal C ↔ ∀ f, L f ^ 2 ≤ C * energy D f f := by
  refine ⟨fun h f => ?_, fun h => iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_⟩
  · refine (sq_le_toReal_dualSq_mul_energy L (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
      f).trans (mul_le_mul_of_nonneg_right ?_ (energy_self_nonneg f))
    exact ENNReal.toReal_le_of_le_ofReal hC h
  · exact (h f).trans (mul_le_of_le_one_right hC hf)

/-- A linear form has finite dual norm exactly when it is bounded by a multiple of the energy. -/
theorem dualSq_lt_top_iff (L : Test D →ₗ[ℝ] ℝ) :
    dualSq D L < ⊤ ↔ ∃ C, ∀ f, L f ^ 2 ≤ C * energy D f f := by
  refine ⟨fun h => ⟨_, sq_le_toReal_dualSq_mul_energy L h.ne⟩, fun ⟨C, hC⟩ => ?_⟩
  refine ((dualSq_le_ofReal_iff L (le_max_right C 0)).2 fun f => (hC f).trans ?_).trans_lt
    ENNReal.ofReal_lt_top
  exact mul_le_mul_of_nonneg_right (le_max_left C 0) (energy_self_nonneg f)

/-- The dual norm of the pairing `f ↦ ⟪v, embed D f⟫` with a vector `v` of `D^{1,2}_0` is the
squared norm of `v`. -/
theorem dualSq_inner_embed (v : D1p0 volume (domain D) 2) :
    dualSq D (fun f => ⟪v, embed D f⟫) = ENNReal.ofReal (‖v‖ ^ 2) := by
  -- The bound `≤` is Cauchy–Schwarz; for `≥`, normalized tests approximating `v` nearly attain
  -- it, by density of the embedding.
  refine le_antisymm (iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [← norm_embed_sq] at hf
    have hf' : ‖embed D f‖ ≤ 1 := by nlinarith [norm_nonneg (embed D f)]
    calc ⟪v, embed D f⟫ ^ 2 ≤ (‖v‖ * ‖embed D f‖) ^ 2 :=
          sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
            (real_inner_le_norm _ _)
      _ ≤ ‖v‖ ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hf')
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_embed D v)
  choose f hf using hu
  -- Each `⟪v, embed f⟫² / ‖embed f‖²` is attained at the normalized test `f / ‖embed f‖`.
  have hbound (n : ℕ) :
      ENNReal.ofReal (⟪v, embed D (f n)⟫ ^ 2 / ‖embed D (f n)‖ ^ 2) ≤
        dualSq D (fun f => ⟪v, embed D f⟫) := by
    rcases eq_or_ne ‖embed D (f n)‖ 0 with h0 | h0
    · simp [h0]
    have hnorm : energy D (‖embed D (f n)‖⁻¹ • f n) (‖embed D (f n)‖⁻¹ • f n) = 1 := by
      rw [← norm_embed_sq, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0, one_pow]
    convert ofReal_sq_le_dualSq (fun f => ⟪v, embed D f⟫) hnorm.le using 2
    rw [map_smul, real_inner_smul_right, mul_pow, inv_pow, div_eq_inv_mul]
  have hconv : Tendsto (fun n => ⟪v, embed D (f n)⟫ ^ 2 / ‖embed D (f n)‖ ^ 2) atTop
      (𝓝 (⟪v, v⟫ ^ 2 / ‖v‖ ^ 2)) := by
    simp only [hf]
    exact (((continuous_const.inner continuous_id).tendsto v).comp hlim).pow 2 |>.div
      ((continuous_norm.tendsto v).comp hlim |>.pow 2) (by positivity)
  have hval : ⟪v, v⟫ ^ 2 / ‖v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, sq (‖v‖ ^ 2), mul_div_assoc,
      div_self (by positivity), mul_one]
  rw [← hval]
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hconv) hbound

/-! ### Charges and their Riesz representatives -/

/-- **The charges on `D`**: the real linear forms on the tests of finite dual norm. -/
def chargeSubmodule (D : Set ℂ) : Submodule ℝ (Test D →ₗ[ℝ] ℝ) where
  carrier := {L | dualSq D L < ⊤}
  zero_mem' := (dualSq_lt_top_iff 0).2 ⟨0, fun f => by simp⟩
  add_mem' {L M} hL hM := by
    obtain ⟨a, ha⟩ := (dualSq_lt_top_iff L).1 hL
    obtain ⟨b, hb⟩ := (dualSq_lt_top_iff M).1 hM
    refine (dualSq_lt_top_iff (L + M)).2 ⟨2 * (a + b), fun f => ?_⟩
    have := ha f
    have := hb f
    simp only [LinearMap.add_apply]
    nlinarith [sq_nonneg (L f - M f)]
  smul_mem' c L hL := by
    obtain ⟨a, ha⟩ := (dualSq_lt_top_iff L).1 hL
    refine (dualSq_lt_top_iff (c • L)).2 ⟨c ^ 2 * a, fun f => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha f) (sq_nonneg c)

@[simp]
theorem mem_chargeSubmodule_iff {L : Test D →ₗ[ℝ] ℝ} : L ∈ chargeSubmodule D ↔ dualSq D L < ⊤ :=
  Iff.rfl

/-- The charges on `D`, the real linear forms on the tests of finite dual norm, as a type. -/
abbrev Charge (D : Set ℂ) : Type := chargeSubmodule D

/-- Pairing with vectors of `D^{1,2}_0` through the embedding, landing in the charges. -/
private def pairing (D : Set ℂ) : D1p0 volume (domain D) 2 →ₗ[ℝ] Charge D where
  toFun v := ⟨(innerₛₗ ℝ v).comp (embed D), by
    rw [mem_chargeSubmodule_iff, LinearMap.coe_comp]
    exact (dualSq_inner_embed v).trans_lt ENNReal.ofReal_lt_top⟩
  map_add' v w := Subtype.ext <| LinearMap.ext fun f => by simp
  map_smul' c v := Subtype.ext <| LinearMap.ext fun f => by simp

private theorem pairing_apply (v : D1p0 volume (domain D) 2) (f : Test D) :
    (pairing D v : Test D →ₗ[ℝ] ℝ) f = ⟪v, embed D f⟫ :=
  rfl

/-- Every charge is the pairing `f ↦ ⟪v, embed D f⟫` with some vector `v` of `D^{1,2}_0`; the
public form is `TauCeti.GaussianFreeField.exists_representative`. -/
private theorem exists_inner_embed_eq (L : Charge D) :
    ∃ v, ∀ f, ⟪v, embed D f⟫ = (L : Test D →ₗ[ℝ] ℝ) f := by
  -- The charge factors through the injective embedding, is bounded on its range by the dual norm,
  -- and a Hahn–Banach extension of the factored form is represented by a vector.
  set Q := (dualSq D L).toReal
  let e := LinearEquiv.ofInjective (embed D) (embed_injective D)
  have he (f : Test D) : e.symm ⟨embed D f, f, rfl⟩ = f :=
    e.symm_apply_eq.2 (Subtype.ext (LinearEquiv.ofInjective_apply _ _).symm)
  let ℓ : LinearMap.range (embed D) →ₗ[ℝ] ℝ := (L : Test D →ₗ[ℝ] ℝ) ∘ₗ e.symm.toLinearMap
  have hℓ (x : LinearMap.range (embed D)) : ‖ℓ x‖ ≤ Real.sqrt Q * ‖x‖ := by
    obtain ⟨_, f, rfl⟩ := x
    have hsq := sq_le_toReal_dualSq_mul_energy (L : Test D →ₗ[ℝ] ℝ) L.property.ne f
    rw [← norm_embed_sq] at hsq
    have key : |(L : Test D →ₗ[ℝ] ℝ) f| ≤ Real.sqrt Q * ‖embed D f‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (embed D f)),
        ← Real.sqrt_mul' _ (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    simpa [ℓ, he] using key
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq _ (ℓ.mkContinuous (Real.sqrt Q) hℓ)
  refine ⟨(InnerProductSpace.toDual ℝ _).symm g, fun f => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  simpa [ℓ, he] using hg ⟨embed D f, f, rfl⟩

private theorem pairing_bijective : Function.Bijective (pairing D) :=
  ⟨fun v w h => (denseRange_embed D).eq_of_inner_left ℝ fun f => by
      rw [← pairing_apply, ← pairing_apply, h],
    fun L => (exists_inner_embed_eq L).imp fun v hv =>
      Subtype.ext <| LinearMap.ext fun f => by rw [pairing_apply, hv]⟩

/-- **The Riesz representative of a charge**: the linear equivalence `L ↦ v_L` between the charges
on `D` and `D^{1,2}_0`, determined by `L(f) = ⟪v_L, embed D f⟫` for every test `f`
(`TauCeti.GaussianFreeField.eq_representative_iff`). It carries the dual norm to the norm
(`TauCeti.GaussianFreeField.norm_representative_sq`). -/
def representative (D : Set ℂ) : Charge D ≃ₗ[ℝ] D1p0 volume (domain D) 2 :=
  (LinearEquiv.ofBijective (pairing D) pairing_bijective).symm

/-- The charge represented by a vector `v` of `D^{1,2}_0` is the pairing `f ↦ ⟪v, embed D f⟫`. -/
@[simp]
theorem representative_symm_apply (v : D1p0 volume (domain D) 2) (f : Test D) :
    ((representative D).symm v : Test D →ₗ[ℝ] ℝ) f = ⟪v, embed D f⟫ := by
  rw [representative, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply, pairing_apply]

theorem inner_representative_embed (L : Charge D) (f : Test D) :
    ⟪representative D L, embed D f⟫ = (L : Test D →ₗ[ℝ] ℝ) f := by
  rw [← representative_symm_apply, LinearEquiv.symm_apply_apply]

/-- The Riesz representative of a charge `L` is the unique vector `v` with `⟪v, embed D f⟫ = L f`
for every test `f`. -/
theorem eq_representative_iff {L : Charge D} {v : D1p0 volume (domain D) 2} :
    v = representative D L ↔ ∀ f, ⟪v, embed D f⟫ = (L : Test D →ₗ[ℝ] ℝ) f := by
  refine ⟨fun h f => h ▸ inner_representative_embed L f, fun h => ?_⟩
  exact (denseRange_embed D).eq_of_inner_left ℝ fun f => by rw [h, inner_representative_embed]

/-- The dual norm of a charge is the squared norm of its representative. -/
theorem dualSq_eq_ofReal_norm_representative_sq (L : Charge D) :
    dualSq D L = ENNReal.ofReal (‖representative D L‖ ^ 2) := by
  rw [← dualSq_inner_embed]
  exact congrArg (dualSq D) (funext fun f => (inner_representative_embed L f).symm)

theorem norm_representative_sq (L : Charge D) :
    ‖representative D L‖ ^ 2 = (dualSq D L).toReal := by
  rw [dualSq_eq_ofReal_norm_representative_sq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- **Riesz representation with the dual norm.** Every charge has exactly one representative in
`D^{1,2}_0`, and its squared norm is the dual norm of the charge. -/
theorem exists_representative (L : Charge D) :
    ∃! v : D1p0 volume (domain D) 2,
      (∀ f, (L : Test D →ₗ[ℝ] ℝ) f = ⟪v, embed D f⟫) ∧ ‖v‖ ^ 2 = (dualSq D L).toReal :=
  ⟨representative D L, ⟨fun f => (inner_representative_embed L f).symm,
    norm_representative_sq L⟩, fun _ hv => eq_representative_iff.2 fun f => (hv.1 f).symm⟩

/-- The dual norm of a sum of charges is the squared norm of the sum of their representatives. -/
theorem dualSq_add (L M : Charge D) :
    dualSq D (⇑(L : Test D →ₗ[ℝ] ℝ) + ⇑(M : Test D →ₗ[ℝ] ℝ)) =
      ENNReal.ofReal (‖representative D L + representative D M‖ ^ 2) := by
  rw [← dualSq_inner_embed]
  exact congrArg (dualSq D) (funext fun f => by
    rw [Pi.add_apply, inner_add_left, inner_representative_embed, inner_representative_embed])

/-- The dual norm of a difference of charges is the squared distance of their representatives. -/
theorem dualSq_sub (L M : Charge D) :
    dualSq D (⇑(L : Test D →ₗ[ℝ] ℝ) - ⇑(M : Test D →ₗ[ℝ] ℝ)) =
      ENNReal.ofReal (‖representative D L - representative D M‖ ^ 2) := by
  rw [← dualSq_inner_embed]
  exact congrArg (dualSq D) (funext fun f => by
    rw [Pi.sub_apply, inner_sub_left, inner_representative_embed, inner_representative_embed])

/-! ### The polarized dual norm -/

/-- **The polarized dual norm** `(q_D(L + M) - q_D(L - M)) / 4` of two real functions on the
tests, with each dual norm converted to a real number only after the sum or difference is
formed. On charges it is the inner product of the representatives
(`TauCeti.GaussianFreeField.dualCov_eq_inner`). -/
def dualCov (D : Set ℂ) (L M : Test D → ℝ) : ℝ :=
  ((dualSq D (L + M)).toReal - (dualSq D (L - M)).toReal) / 4

/-- On charges the polarized dual norm is the inner product of the Riesz representatives. -/
theorem dualCov_eq_inner (L M : Charge D) :
    dualCov D L M = ⟪representative D L, representative D M⟫ := by
  rw [dualCov, dualSq_add, dualSq_sub, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _), norm_add_sq_real, norm_sub_sq_real]
  ring

theorem dualCov_self (L : Charge D) : dualCov D L L = (dualSq D L).toReal := by
  rw [dualCov_eq_inner, real_inner_self_eq_norm_sq, norm_representative_sq]

/-! ### The charges of tests -/

/-- The linear form `J f = E(f, ·)` has dual norm `E(f, f)`. -/
theorem dualSq_energy (f : Test D) : dualSq D (energy D f) = ENNReal.ofReal (energy D f f) := by
  rw [← norm_embed_sq, ← dualSq_inner_embed]
  exact congrArg (dualSq D) (funext fun g => (inner_embed f g).symm)

theorem energy_mem_chargeSubmodule (f : Test D) : energy D f ∈ chargeSubmodule D := by
  rw [mem_chargeSubmodule_iff, dualSq_energy]
  exact ENNReal.ofReal_lt_top

/-- The linear map `f ↦ J f = E(f, ·)` from tests to charges. -/
def energyCharge (D : Set ℂ) : Test D →ₗ[ℝ] Charge D :=
  (energy D).codRestrict _ energy_mem_chargeSubmodule

@[simp]
theorem coe_energyCharge (f : Test D) :
    (energyCharge D f : Test D →ₗ[ℝ] ℝ) = energy D f := by
  rw [energyCharge, LinearMap.codRestrict_apply]

/-- The representative of `J f` is the embedded test `embed D f`. -/
@[simp]
theorem representative_energyCharge (f : Test D) :
    representative D (energyCharge D f) = embed D f :=
  (eq_representative_iff.2 fun g => by rw [inner_embed, coe_energyCharge]).symm

/-- The dual norm of `L - J f` is the squared distance from the representative of `L` to the
embedded test `f`. -/
theorem dualSq_sub_energy (L : Charge D) (f : Test D) :
    dualSq D (⇑(L : Test D →ₗ[ℝ] ℝ) - ⇑(energy D f)) =
      ENNReal.ofReal (‖representative D L - embed D f‖ ^ 2) := by
  simpa using dualSq_sub L (energyCharge D f)

/-- **Density of the forms `J f` among the charges.** Every charge is approximated by the forms
`J f = E(f, ·)` of tests to any accuracy in the dual norm. -/
theorem exists_dualSq_sub_energy_lt (L : Charge D) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f, dualSq D (⇑(L : Test D →ₗ[ℝ] ℝ) - ⇑(energy D f)) < ε := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_embed D (representative D L))
  choose f hf using hu
  have hconv : Tendsto (fun n => ENNReal.ofReal (‖representative D L - embed D (f n)‖ ^ 2))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h := ((tendsto_const_nhds (x := representative D L)).sub hlim).norm.pow 2
    simpa [hf] using h
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hconv).2 ε hε).exists
  exact ⟨f n, (dualSq_sub_energy L (f n)).trans_lt hn⟩

end TauCeti.GaussianFreeField
