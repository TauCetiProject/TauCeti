/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.MeasureTheory.Function.L2Space.ExpWeight
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Weighted Sobolev estimates for the adjoints of the vortex right inverses

At a plane vortex `x` with `L∞` class `a`, let `Q` be the right inverse of the gauge-fixed
realization `L_a` with values `L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)`
with Hilbert space adjoint `Q†`, as in `TauCeti.Analysis.PDE.Vortex.ParameterDerivative`.

`Q†` vanishes on the values of the kernel, so `Q† g = Q† (g - y₀)` for the kernel element
`y₀` whose values are the `L²`-orthogonal projection of `g` onto them. The decay of the kernel
bounds `exp(c ρ) y₀` in every `H^s` by `‖exp(c ρ) g‖₂`, and `g - y₀` is orthogonal to the kernel,
where the weighted Sobolev estimate for `Q†` of `TauCeti.Analysis.PDE.Vortex.WindowEstimate`
holds. This gives `‖exp(c ρ) Q† g‖_(H^(k+1)) ≤ K ‖exp(c ρ) g‖_(H^k)` for every `g ∈ L²`
(`exists_forall_norm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le`).
The derivative of the adjoints is again given through `Q†`: with `Z = Z(b, ·)`,

`(Q†)' g = Q† (Q (Z y₀) - Z† (Q† g))`,

since `Q' f = -Q (Z (Q f))` up to its kernel component, whose pairing with `y₀` is
`⟪Q f, Q (Z y₀)⟫`, and `Z†` is multiplication by the transposed matrix of `Z(β, ·)`. The
weighted Sobolev estimates for `Q` and `Q†` and multiplication by `β` on `H^k` then give
`‖exp(c ρ) (Q†)' g‖_(H^(k+1)) ≤ K M ‖exp(c ρ) g‖_(H^k)` (the same name with `fderiv_adjoint` in
place of `adjoint`).

The steps of these arguments that do not depend on the weight are shared with the estimates
whose weights are centred on the zeros: the choice of `y₀`
(`exists_mem_ker_inner_sub_eq_zero_and_sq_norm_le_abs_inner`), the coordinates of the transpose of
the zeroth-order term `Z(b, ·)` (`exists_forall_exists_inclusionLp_ae_eq_adjoint_holderL`; those of
`Z(b, ·)` itself are `exists_forall_exists_inclusionLp_ae_eq_holderL`), the passage from the
orthogonal complement of the kernel to all of `L²` for `Q†`
(`exists_inclusionLp_ae_eq_adjoint_orthogonalRightInverse`) and the estimate for `(Q†)'` from
those for `Q`, `Q†` and `y₀` (`exists_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le`)
hold for any weight `exp(c φ)`.

The weighted `L²` and Sobolev estimates for the second parameter derivative `(Q†)''` are in
`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Second`, those for the derivatives of
every order `(Q†)ₙ` in `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.IteratedDeriv`,
and those for `Q†`, `(Q†)'` and `(Q†)ₙ` with weights centred on the zeros, uniform over the whole
moduli space, in `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.ZeroCentred`; that for
`(Q†)''` is in `TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred.Second`.

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap BesselPotentialSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff BesselPotentialSpace

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-! ### Weighted Sobolev estimates for the adjoints -/

/-- **The coordinates of the adjoint zeroth-order term.** For every order `k` there is a constant
`C` with the following property. Let `b` be the `L∞` class of a smooth field `β` whose coordinates
have derivatives bounded by `M` through order `k`, let `φ : ℂ → ℝ` be any weight, such as
`ρ(z) = √(1 + |z|²)`, and let `u : Fin 4 → H^(k+1)(ℂ)` be coordinates of `exp(c φ) h` for some
`h ∈ L²`. Then `exp(c φ) Z(b, ·)† h` has coordinates `W : Fin 4 → H^k(ℂ)` with
`‖W‖ ≤ C M ‖u‖`. -/
theorem exists_forall_exists_inclusionLp_ae_eq_adjoint_holderL (k : ℕ) :
    ∃ C ≥ 0, ∀ (b : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (β : ℂ → EuclideanSpace ℝ (Fin 4))
      (M c : ℝ) {φ : ℂ → ℝ}, b =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
      ∀ (h : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • h z) i : ℂ)) →
      ∃ W : Fin 4 → H^{(k : ℝ)}(ℂ),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (W i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) •
            ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b) h z) i : ℂ)) ∧
        ‖W‖ ≤ C * M * ‖u‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_add_mulVec (le_refl k)
  refine ⟨C, hC, fun b β M c φ hb hβ hβb h u hu ↦ ?_⟩
  have hZ (i j : Fin 4) :=
    contDiff_and_norm_iteratedFDeriv_gaugeFixedZerothOrderMatrix_le hβ hβb j i
  have hk : (k : ℝ) ≤ k + 1 := by linarith
  obtain ⟨hun, hu'⟩ := norm_inclusion_le_and_ae_eq hk (Nat.cast_nonneg k) hu
  -- `exp(c φ) Z(β, ·)† h` is `0 + A (exp(c φ) h)` for the transposed matrix
  -- `A = (gaugeFixedZerothOrderMatrix β)ᵀ`.
  obtain ⟨W, hW, hWn⟩ := hCb (fun i j z ↦ gaugeFixedZerothOrderMatrix (β z) j i)
    (fun i j ↦ (hZ i j).1) M (fun i j ↦ (hZ i j).2) _ 0
    (fun i ↦ inclusion hk (u i)) 0 hu'
    (fun i ↦ by simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 volume)
  refine ⟨W, fun i ↦ (hW i).trans ?_, hWn.trans ?_⟩
  · rw [adjoint_holderL_apply, holderL_apply_apply]
    filter_upwards [(coeFn_holder (r := 2) (adjointRealCLM ∘L gaugeFixedZerothOrder) b
      h).filter_mono (ae_mono (Measure.restrict_coe_opens_top _).ge),
      hb.filter_mono (ae_mono (Measure.restrict_coe_opens_top _).ge)] with z h₁ h₂
    rw [h₁, h₂, comp_apply, adjointRealCLM_apply, ← map_smul]
    simp [adjoint_gaugeFixedZerothOrder_apply, Finset.mul_sum, mul_left_comm]
  · rw [norm_zero, zero_add]
    have hM : 0 ≤ M := (norm_nonneg _).trans (hβb 0 0 (Nat.zero_le k) 0)
    gcongr

/-- Coordinates of `exp(c φ) F` and `exp(c φ) G` in `H^s(ℂ)` give coordinates of
`exp(c φ) (F - G)`, for `F, G ∈ L²` and any weight `φ`. -/
theorem coeFn_inclusionLp_sub_ae_eq_exp_mul_smul_sub {s c : ℝ} {hs : 0 ≤ s} {φ : ℂ → ℝ}
    {F G : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤} {v₁ v₂ : H^{s}(ℂ)} {i : Fin 4}
    (h₁ : ⇑(inclusionLp hs v₁) =ᵐ[volume] fun z ↦ ((Real.exp (c * φ z) • F z) i : ℂ))
    (h₂ : ⇑(inclusionLp hs v₂) =ᵐ[volume] fun z ↦ ((Real.exp (c * φ z) • G z) i : ℂ)) :
    ⇑(inclusionLp hs (v₁ - v₂)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • (F - G) z) i : ℂ) := by
  filter_upwards [coeFn_inclusionLp_sub_ae_eq _ h₁ h₂,
    (Lp.coeFn_sub F G).filter_mono (ae_mono (Measure.restrict_coe_opens_top _).ge)] with z hz hz'
  rw [hz, hz', Pi.sub_apply, smul_sub, PiLp.sub_apply, ofReal_sub]

/-- **The projection onto the values of the kernel.** If the kernel of the realization `L_a` is
finite-dimensional, as it is at a plane vortex, then every `g ∈ L²` has a kernel element `y₀` whose
values are the `L²`-orthogonal projection of `g` onto the values of the kernel, and
`‖y₀‖₂² ≤ |⟪y₀, g⟫|`. -/
theorem exists_mem_ker_inner_sub_eq_zero_and_sq_norm_le_abs_inner
    (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) [FiniteDimensional ℝ (sobolevGaugeFixedOperator a).ker]
    (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    ∃ y₀ ∈ (sobolevGaugeFixedOperator a).ker,
      (∀ y ∈ (sobolevGaugeFixedOperator a).ker,
        ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
      ‖sobolevFieldValues y₀‖ ^ 2 ≤ |⟪sobolevFieldValues y₀, g⟫| := by
  -- The values of `y₀` are the orthogonal projection of `g` onto the finite-dimensional space of
  -- the values of the kernel.
  set V := (sobolevGaugeFixedOperator a).ker.map
    (sobolevFieldValues : _ →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
  obtain ⟨y₀, hy₀, he⟩ := Submodule.mem_map.1 (V.starProjection_apply_mem g)
  have horth (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)
      (hy : y ∈ (sobolevGaugeFixedOperator a).ker) :
      ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0 := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := V) g
    rw [Submodule.mem_orthogonal'] at h
    simp only [coe_coe] at he
    rw [he]
    exact h _ (Submodule.mem_map_of_mem hy)
  -- `‖y₀‖₂² = ⟪y₀, g⟫`.
  refine ⟨y₀, hy₀, horth, ?_⟩
  have h := horth y₀ hy₀
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq, real_inner_comm] at h
  rw [h]
  exact le_abs_self _

/-- **The projection onto the values of the kernel, with weights.** For every degree `m`, radius
`R₀`, bound `B`, rate `|c| < 1/2` and order `k` there is a constant `K` with the following
property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end
framing whose zeros lie in the closed disc of radius `R₀` and whose coordinates have bounded
derivatives of every order, bounded by `B` through order `k`, and let `a` be its `L∞` class. If the
coordinates of `exp(c ρ) g` are given by `w : Fin 4 → H^k(ℂ)`, then the kernel element `y₀` of the
realization `L_a` whose values are the `L²`-orthogonal projection of `g` onto the values of the
kernel has `exp(c ρ) y₀` with coordinates `u₀ : Fin 4 → H^(k+1)(ℂ)`, `‖u₀‖ ≤ K ‖w‖`. -/
theorem exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq (m : ℕ)
    (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) i : ℂ)) →
      ∃ y₀ ∈ (sobolevGaugeFixedOperator a).ker,
        (∀ y ∈ (sobolevGaugeFixedOperator a).ker,
          ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
        ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues y₀ z) i : ℂ)) ∧
          ‖u₀‖ ≤ K * ‖w‖ := by
  obtain ⟨kc, kn, _, _, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_le m R₀ hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_smul k B c
  refine ⟨K₁ * (kc * kn * 4), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD hD₀ a hax g w hw
  obtain ⟨hkc, hkn, -, -⟩ := hest x D hx hbound hsol hframe hD hD₀ a hax
  have := (isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax).1.finite_ker
  -- `‖y₀‖₂² ≤ |⟪y₀, g⟫|`, so the decay of the kernel bounds `‖exp(c ρ) y₀‖₂` by `‖exp(c ρ) g‖₂`.
  obtain ⟨y₀, hy₀, horth, hinner⟩ := exists_mem_ker_inner_sub_eq_zero_and_sq_norm_le_abs_inner a g
  have hec := TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner (hkc y₀ hy₀) (hkn y₀ hy₀) hinner
  simp only [eLpNorm_restrict_coe_opens_top] at hec
  obtain ⟨hem, hen⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul (by positivity) hec
    (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw)
  -- `y₀` is a weak solution of `L_x Y = 0`, so the weighted elliptic estimate applies.
  obtain ⟨u₀, hu₀, hu₀n⟩ := hK₁b x hx hxb (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) _
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
      rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax y₀ hη hηc,
        ← ContinuousLinearMap.coe_coe (sobolevGaugeFixedOperator a), LinearMap.mem_ker.1 hy₀]) hem 0
    fun i ↦ .of_forall fun z ↦ by simp
  refine ⟨y₀, hy₀, horth, u₀, hu₀, hu₀n.trans ?_⟩
  rw [norm_zero, zero_add, mul_assoc]
  gcongr
  exact hen.trans_eq (by push_cast; ring)

/-- `exists_forall_norm_exp_mul_smul_adjoint_apply_le_mul_norm_of_forall_mem_norm_le` for a measure
equal to the volume, such as the volume restricted to the whole plane, in which the values of the
fields of `H¹(ℂ)⁴` are taken. -/
private theorem exists_forall_norm_exp_mul_smul_adjoint_apply_le_mul_norm_of_eq_volume (m : ℕ)
    (r B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ a ∈ D, ‖a‖ ≤ r) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      ∀ {μ : Measure ℂ}, μ = volume →
      ∀ Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
      (∀ f η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪Q f z, gaugeFixedAdjoint x η z⟫ ∂μ = ∫ z, ⟪f z, η z⟫ ∂μ) →
      (∀ f w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ = 0) →
        ∫ z, ⟪Q f z, w z⟫ ∂μ = 0) →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
      (∀ w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ = 0) →
        ∫ z, ⟪g z, w z⟫ ∂μ = 0) →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • ContinuousLinearMap.adjoint Q g z) a : ℂ)) ∧
        ‖u‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK, h⟩ :=
    exists_forall_norm_exp_mul_smul_adjoint_apply_le_mul_norm_of_forall_mem_norm_le m r B hc k
  refine ⟨K, hK, fun x D hx hsol hframe hD hDr hxb μ hμ ↦ ?_⟩
  subst hμ
  exact h x D hx hsol hframe hD hDr hxb

/-- **`Q†` vanishes on the values of the kernel.** Let `x` be a smooth plane vortex with the
degree-`m` end framing, `a` its `L∞` class, and `Q` the right inverse of the realization `L_a`
with values `L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values
of the fields. Then `Q† y₀ = 0` for the values of every kernel element `y₀` of `L_a`. -/
theorem adjoint_comp_orthogonalRightInverse_apply_sobolevFieldValues_eq_zero {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x)
    {y₀ : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} (hy₀ : y₀ ∈ (sobolevGaugeFixedOperator a).ker) :
    ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
      orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a))
        (sobolevFieldValues y₀) = 0 := by
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hQ := hT.isOrthogonalRightInverse_orthogonalRightInverse sobolevFieldValues_injective hsurj
  exact ext_inner_right ℝ fun f ↦ by
    rw [adjoint_inner_left, inner_zero_left, comp_apply, real_inner_comm,
      hQ.inner_eq_zero f y₀ hy₀]

/-- **The weighted Sobolev estimate for the adjoint of the orthogonal right inverse, from the
orthogonal complement of the kernel, for any weight.** Let `x` be a smooth plane vortex with the
degree-`m` end framing and `L∞` class `a`, let `Q` be the right inverse of the realization `L_a`
with values `L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of
the fields, and let `φ : ℂ → ℝ` be any weight. Suppose that `exp(c φ) Q† g'` has coordinates
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K₂ ‖v‖` whenever `g'` is orthogonal to the weak solutions of
`L_x w = 0` and `v : Fin 4 → H^k(ℂ)` are coordinates of `exp(c φ) g'`, for every operator with the
weak properties of `Q`. If `w` are coordinates of `exp(c φ) g`, and the kernel element `y₀` whose
values are the `L²`-orthogonal projection of `g` onto the values of the kernel has `exp(c φ) y₀`
with coordinates `u₀`, `‖u₀‖ ≤ K₀ ‖w‖`, then `exp(c φ) Q† g` has coordinates `u` with
`‖u‖ ≤ K₂ (1 + K₀) ‖w‖`: `Q†` vanishes on the values of the kernel, so `Q† g = Q† (g - y₀)`. -/
theorem exists_inclusionLp_ae_eq_adjoint_orthogonalRightInverse {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x) {φ : ℂ → ℝ} {c K₀ K₂ : ℝ}
    {k : ℕ} (hK₂ : 0 ≤ K₂)
    (hK₂b : ∀ Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
      (∀ f η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪Q f z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ = ∫ z, ⟪f z, η z⟫ ∂μ⊤) →
      (∀ f w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ = 0) →
        ∫ z, ⟪Q f z, w z⟫ ∂μ⊤ = 0) →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
      (∀ w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ = 0) →
        ∫ z, ⟪g z, w z⟫ ∂μ⊤ = 0) →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (v i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint Q g z) i : ℂ)) ∧
        ‖u‖ ≤ K₂ * ‖v‖)
    {g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤} {w : Fin 4 → H^{(k : ℝ)}(ℂ)}
    (hw : ∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
      fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ))
    (h₀ : ∃ y₀ ∈ (sobolevGaugeFixedOperator a).ker,
      (∀ y ∈ (sobolevGaugeFixedOperator a).ker,
        ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
      ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y₀ z) i : ℂ)) ∧
        ‖u₀‖ ≤ K₀ * ‖w‖) :
    ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
      (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint
          (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator a)) g z) i : ℂ)) ∧
      ‖u‖ ≤ K₂ * (1 + K₀) * ‖w‖ := by
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hQ := hT.isOrthogonalRightInverse_orthogonalRightInverse sobolevFieldValues_injective hsurj
  set Q := orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a)
  obtain ⟨y₀, hy₀, horth, u₀, hu₀, hu₀n⟩ := h₀
  -- `Q†` vanishes on the values of the kernel, so `Q† g = Q† (g - y₀)`.
  have hQe : ContinuousLinearMap.adjoint (sobolevFieldValues ∘L Q) (sobolevFieldValues y₀) = 0 :=
    adjoint_comp_orthogonalRightInverse_apply_sobolevFieldValues_eq_zero hx hsol hframe hax hy₀
  have hk1 : (k : ℝ) ≤ k + 1 := by linarith
  obtain ⟨hu₀n', hu₀'⟩ := norm_inclusion_le_and_ae_eq hk1 (Nat.cast_nonneg k) hu₀
  -- Weak solutions of `L_x w = 0` are values of the kernel, orthogonal to `g - y₀` and to `Q f`.
  obtain ⟨hweak, hQorth⟩ := integral_inner_gaugeFixedAdjoint_eq_and_integral_inner_eq_zero
    hx.continuous hax hQ
  obtain ⟨u, hu, hun⟩ := hK₂b (sobolevFieldValues ∘L Q) hweak hQorth (g - sobolevFieldValues y₀)
    (fun w' hw' ↦ by
      obtain ⟨y, hy, rfl⟩ := exists_mem_ker_sobolevFieldValues_eq hx.continuous hax hw'
      rw [← L2.inner_def]
      exact horth y hy)
    (fun i ↦ w i - inclusion hk1 (u₀ i)) fun i ↦ coeFn_inclusionLp_sub_ae_eq_exp_mul_smul_sub
      (hw i) (hu₀' i)
  refine ⟨u, fun i ↦ (hu i).trans (.of_forall fun z ↦ by rw [map_sub, hQe, sub_zero]),
    hun.trans ?_⟩
  calc K₂ * ‖fun i ↦ w i - inclusion hk1 (u₀ i)‖ ≤ K₂ * (‖w‖ + ‖u₀‖) := by
        gcongr
        exact (norm_sub_le w fun i ↦ inclusion hk1 (u₀ i)).trans (by gcongr)
    _ ≤ K₂ * (‖w‖ + K₀ * ‖w‖) := by gcongr
    _ = K₂ * (1 + K₀) * ‖w‖ := by ring

/-- **The weighted Sobolev estimate for the adjoint of the orthogonal right inverse, uniformly over
a window of divisors.** For every degree `m`, radius `R₀`, bound `B`, rate `|c| < 1/2` and order
`k` there is a constant `K` with the following property, where `ρ(z) = √(1 + |z|²)`. Let `x` be a
smooth plane vortex with the degree-`m` end framing whose zeros lie in the closed disc of radius
`R₀` and whose coordinates have bounded derivatives of every order, bounded by `B` through order
`k`, let `a` be its `L∞` class, and let `Q` be the right inverse of the realization
`L_a : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` with values `L²`-orthogonal to its kernel, read as an operator on
`L²(ℂ; ℝ⁴)` through the values of the fields. If the coordinates of `exp(c ρ) g` are given by
`w : Fin 4 → H^k(ℂ)`, then those of `exp(c ρ) Q† g` are given by some `u : Fin 4 → H^(k+1)(ℂ)`
with `‖u‖ ≤ K ‖w‖`. That is,

`‖exp(c ρ) Q† g‖_(H^(k+1)) ≤ K ‖exp(c ρ) g‖_(H^k)`

for every `g ∈ L²`, with `K` depending only on `m`, `R₀`, `B`, `c` and `k`. Unlike
`exists_forall_norm_exp_mul_smul_adjoint_apply_le_mul_norm_of_forall_mem_norm_le`, `g` need not be
orthogonal to the kernel. -/
theorem exists_forall_norm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • ContinuousLinearMap.adjoint
            (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator a)) g z) i : ℂ)) ∧
        ‖u‖ ≤ K * ‖w‖ := by
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq m R₀ B hc k
  obtain ⟨K₂, hK₂, hK₂b⟩ :=
    exists_forall_norm_exp_mul_smul_adjoint_apply_le_mul_norm_of_eq_volume m R₀ B hc k
  refine ⟨K₂ * (1 + K₀), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD hD₀ a hax g w hw
  exact exists_inclusionLp_ae_eq_adjoint_orthogonalRightInverse hx hsol hframe hax hK₂
    (hK₂b x D hx hsol hframe hD hD₀ hxb (Measure.restrict_coe_opens_top _)) hw
    (hK₀b x D hx hbound hxb hsol hframe hD hD₀ a hax g w hw)

/-- **The derivative of the adjoints of the orthogonal right inverses.** Let `x` be a smooth plane
vortex with the degree-`m` end framing, `a` a family of `L∞` coefficients, differentiable at `p₀`,
with `a p₀` the class of `x`, and `Q p` the right inverse of the realization `L_(a p)` with values
`L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the
fields. Let `Z = Z(b, ·)`, `b = Da(p₀) v`, be the derivative of the realizations along `v`, and
let `y₀` be a kernel element of `L_(a p₀)` whose values are the `L²`-orthogonal projection of `g`
onto the values of the kernel. Then the derivative of the adjoints along `v` is

`(Q†)' g = Q† (Q (Z y₀) - Z† (Q† g))`.

Indeed `Q' f = -Q (Z (Q f))` up to its kernel component, whose pairing with `y₀` is
`⟪Q f, Q (Z y₀)⟫`. -/
theorem fderiv_adjoint_orthogonalRightInverse_apply_eq {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : DifferentiableAt ℝ a p₀) (v : X) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)
    {y₀ : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} (hy₀ : y₀ ∈ (sobolevGaugeFixedOperator (a p₀)).ker)
    (horth : ∀ y ∈ (sobolevGaugeFixedOperator (a p₀)).ker,
      ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) :
    fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
      orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ v g =
      ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
        orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)))
        (sobolevFieldValues (orthogonalRightInverse sobolevFieldValues
          (sobolevGaugeFixedOperator (a p₀)) (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2
            (fderiv ℝ a p₀ v) (sobolevFieldValues y₀))) -
        ContinuousLinearMap.adjoint (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ v))
          (ContinuousLinearMap.adjoint (sobolevFieldValues ∘L orthogonalRightInverse
            sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))) g)) := by
  obtain ⟨hT, hsurj, hd, hπ⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  -- The derivative of `p ↦ (ι ∘ Q p)†` is `(ι ∘ Q')†`.
  rw [fderiv_adjoint_orthogonalRightInverse_apply hx hsol hframe hax ha]
  set Q' := fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
    (sobolevGaugeFixedOperator (a p))) p₀ v
  set Q := orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  set A := sobolevFieldValues ∘L Q
  set S := gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 (fderiv ℝ a p₀ v)
  set π := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  refine ext_inner_right ℝ fun f ↦ ?_
  have hsplit := hT.sub_orthogonalKerProjection_fderiv_orthogonalRightInverse_apply
    (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hd v f
  have hpair := hT.inner_fderiv_orthogonalRightInverse_apply
    (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hd v f hy₀
  simp only [fderiv_sobolevGaugeFixedOperator_comp_apply ha v] at hsplit hpair
  -- `ι (Q' f) = -Q (Z (Q f)) + ι (π (Q' f))`.
  have h1 : sobolevFieldValues (Q' f) = -A (S (A f)) + sobolevFieldValues (π (Q' f)) := by
    have h := congrArg sobolevFieldValues hsplit
    rw [map_sub, map_neg] at h
    exact sub_eq_iff_eq_add.1 h
  -- `g - y₀` is orthogonal to `ι (π (Q' f))`, and `ι (Q' f - π (Q' f))` to `y₀`.
  have h2 := horth _ (hπ.mem_ker (Q' f))
  have h3 := hπ.inner_sub_eq_zero (Q' f) y₀ hy₀
  rw [inner_sub_left] at h2
  rw [map_sub, inner_sub_left] at h3
  have h4 : ⟪g, A (S (A f))⟫ = ⟪ContinuousLinearMap.adjoint S
      (ContinuousLinearMap.adjoint A g), A f⟫ := by
    rw [adjoint_inner_left, adjoint_inner_left]
  have h5 : ⟪sobolevFieldValues (Q' f), sobolevFieldValues y₀⟫ =
      ⟪sobolevFieldValues (Q (S (sobolevFieldValues y₀))), A f⟫ :=
    hpair.trans (real_inner_comm _ _)
  have h6 : ⟪sobolevFieldValues y₀, sobolevFieldValues (π (Q' f))⟫ =
      ⟪sobolevFieldValues (π (Q' f)), sobolevFieldValues y₀⟫ := real_inner_comm _ _
  rw [adjoint_inner_left, adjoint_inner_left, ContinuousLinearMap.comp_apply, h1, inner_add_right,
    inner_neg_right, inner_sub_left, h4]
  linarith

/-- **The weighted Sobolev estimate for the parameter derivative of the adjoints of the orthogonal
right inverses, for every weight.** For every order `k` and all constants `KA, K₀, KQ ≥ 0` there
is a constant `K` with the following property. Let `x` be a smooth plane vortex with the degree-`m`
end framing, `exp(c φ)` a weight, `a` a family of `L∞` coefficients, differentiable at `p₀`, with
`a p₀` the class of `x`, and `Q p` the right inverse of `L_(a p)` with values `L²`-orthogonal to
its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through the values of the fields. Suppose that,
at `p₀`, `‖exp(c φ) Q† g‖_(H^(k+1)) ≤ KA ‖exp(c φ) g‖_(H^k)`,
`‖exp(c φ) Q f‖_(H^(k+1)) ≤ KQ ‖exp(c φ) f‖_(H^k)` and
`‖exp(c φ) y₀‖_(H^(k+1)) ≤ K₀ ‖exp(c φ) g‖_(H^k)`, where the values of the kernel element `y₀` are
the `L²`-orthogonal projection of `g` onto those of the kernel, in the sense that the coordinates of
the left sides are elements of `H^(k+1)(ℂ)` with these norms. If `Da(p₀) v` is the class of a
smooth field whose coordinates have derivatives bounded by `M` through order `k`, then the
derivative `(Q†)'` of the adjoints at `p₀` along `v` has
`‖exp(c φ) (Q†)' g‖_(H^(k+1)) ≤ K M ‖exp(c φ) g‖_(H^k)`, since `(Q†)' g = Q† (Q (Z y₀) - Z† (Q† g))`
with `Z = Z(Da(p₀) v, ·)` (`fderiv_adjoint_orthogonalRightInverse_apply_eq`). -/
theorem exists_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le (k : ℕ)
    {KA K₀ KQ : ℝ} (hKA : 0 ≤ KA) (hK₀ : 0 ≤ K₀) (hKQ : 0 ≤ KQ) :
    ∃ K ≥ 0, ∀ {φ : ℂ → ℝ} {c : ℝ} {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}, ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ →
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • ContinuousLinearMap.adjoint
              (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (a p₀))) g z) i : ℂ)) ∧
          ‖u‖ ≤ KA * ‖G‖) →
      (∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
        ∃ y₀ ∈ (sobolevGaugeFixedOperator (a p₀)).ker,
          (∀ y ∈ (sobolevGaugeFixedOperator (a p₀)).ker,
            ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
          ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
            (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
              fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues y₀ z) i : ℂ)) ∧
            ‖u₀‖ ≤ K₀ * ‖G‖) →
      (∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (F : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (F i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) • f z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * φ z) • sobolevFieldValues
              (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) f) z)
                i : ℂ)) ∧
          ‖u‖ ≤ KQ * ‖F‖) →
      ∀ (v : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      fderiv ℝ a p₀ v =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (G : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (G i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * φ z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * φ z) •
            fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ v
                g z) i : ℂ)) ∧
        ‖u‖ ≤ K * M * ‖G‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_inclusionLp_ae_eq_holderL k
  obtain ⟨Ct, hCt, hCtb⟩ := exists_forall_exists_inclusionLp_ae_eq_adjoint_holderL k
  refine ⟨KA * (KQ * C * K₀ + Ct * KA), by positivity, ?_⟩
  intro φ c m x hx hsol hframe X _ _ a p₀ hax ha hKAb hK₀b hKQb v β M hb hβ hβb g G hG
  have hM : 0 ≤ M := (norm_nonneg _).trans (hβb 0 0 (Nat.zero_le k) 0)
  have hk1 : (k : ℝ) ≤ k + 1 := by linarith
  -- The projection `y₀` of `g` onto the kernel values, `Z y₀`, `Q (Z y₀)`, `Q† g`, `Z† (Q† g)`.
  obtain ⟨y₀, hy₀, horth, u₀, hu₀, hu₀n⟩ := hK₀b g G hG
  obtain ⟨WZ, hWZ, hWZn⟩ := hCb _ β M c hb hβ hβb _ u₀ hu₀
  obtain ⟨uS, huS, huSn⟩ := hKQb _ WZ hWZ
  obtain ⟨ug, hug, hugn⟩ := hKAb g G hG
  obtain ⟨W, hW, hWn⟩ := hCtb _ β M c hb hβ hβb _ ug hug
  obtain ⟨huSn', huS'⟩ := norm_inclusion_le_and_ae_eq hk1 (Nat.cast_nonneg k) huS
  -- `(Q†)' g = Q† (Q (Z y₀) - Z† (Q† g))`, and the estimate for `Q†` applies.
  obtain ⟨u, hu, hun⟩ := hKAb _ (fun i ↦ inclusion hk1 (uS i) - W i) fun i ↦
    coeFn_inclusionLp_sub_ae_eq_exp_mul_smul_sub (huS' i) (hW i)
  refine ⟨u, fun i ↦ (hu i).trans (.of_forall fun z ↦ ?_), hun.trans ?_⟩
  · rw [fderiv_adjoint_orthogonalRightInverse_apply_eq hx hsol hframe hax ha v g hy₀ horth]
  calc KA * ‖fun i ↦ inclusion hk1 (uS i) - W i‖ ≤ KA * (‖uS‖ + ‖W‖) := by
        gcongr
        exact (norm_sub_le (fun i ↦ inclusion hk1 (uS i)) W).trans (by gcongr)
    _ ≤ KA * (KQ * (C * M * (K₀ * ‖G‖)) + Ct * M * (KA * ‖G‖)) := by
        gcongr
        · exact huSn.trans (by gcongr; exact hWZn.trans (by gcongr))
        · exact hWn.trans (by gcongr)
    _ = KA * (KQ * C * K₀ + Ct * KA) * M * ‖G‖ := by ring

/-- **The weighted Sobolev estimate for the parameter derivative of the adjoints of the orthogonal
right inverses, uniformly over a window of divisors.** For every degree `m`, radius `R₀`, bound
`B`, rate `|c| < 1/2` and order `k` there is a constant `K` with the following property, where
`ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose zeros
lie in the closed disc of radius `R₀` and whose coordinates have bounded derivatives of every
order, bounded by `B` through order `k`. Let `a` be a family of `L∞` coefficients, differentiable
at `p₀`, with `a p₀` the class of `x`, and let `Q p` be the right inverse of the realization
`L_(a p)` with values `L²`-orthogonal to its kernel, read as an operator on `L²(ℂ; ℝ⁴)` through
the values of the fields. Suppose the derivative `Da(p₀) v` of the coefficient is the class of a
smooth field `β` whose coordinates have derivatives bounded by `M` through order `k`. If the
coordinates of `exp(c ρ) g` are given by `w : Fin 4 → H^k(ℂ)`, then those of `exp(c ρ) (Q†)' g`,
for the derivative `(Q†)'` of the adjoints at `p₀` in the direction `v`, are given by some
`u : Fin 4 → H^(k+1)(ℂ)` with `‖u‖ ≤ K M ‖w‖`. That is,

`‖exp(c ρ) (Q†)' g‖_(H^(k+1)) ≤ K M ‖exp(c ρ) g‖_(H^k)`,

with `K` depending only on `m`, `R₀`, `B`, `c` and `k`. The weighted `L²` estimate is
`exists_forall_eLpNorm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le`.
-/
theorem
  exists_forall_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le
    (m : ℕ) (R₀ B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ v =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) •
              fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
                orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ v
                  g z) i : ℂ)) ∧
          ‖u‖ ≤ K * M * ‖w‖ := by
  obtain ⟨KA, hKA, hKAb⟩ :=
    exists_forall_norm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀ B
      hc k
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq m R₀ B hc k
  obtain ⟨KQ, hKQ, hKQb⟩ :=
    exists_forall_norm_exp_mul_smul_orthogonalRightInverse_le_of_forall_mem_norm_le m R₀ B hc k
  obtain ⟨K, hK, hKb⟩ :=
    exists_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le k hKA hK₀ hKQ
  refine ⟨K, hK, fun x D hx hbound hxb hsol hframe hD hD₀ X _ _ a p₀ hax ha ↦ ?_⟩
  exact hKb (φ := fun z ↦ √(1 + ‖z‖ ^ 2)) hx hsol hframe hax ha
    (hKAb x D hx hbound hxb hsol hframe hD hD₀ (a p₀) hax)
    (hK₀b x D hx hbound hxb hsol hframe hD hD₀ (a p₀) hax)
    (hKQb x D hx hxb hsol hframe hD hD₀ (a p₀) hax)

end TauCeti.Vortex
