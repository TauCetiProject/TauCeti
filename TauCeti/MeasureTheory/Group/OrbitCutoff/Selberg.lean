/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# The Selberg principle

Let `e` be an idempotent for convolution on a group `L`, `e ⋆ e = e`. The Selberg principle says
that the orbital integrals `∫ e (x⁻¹ γ x) dx` over `Z \ G`, with `Z` centralizing `γ`, vanish when
some height function is shifted by a nonzero constant under left translation by `γ`. For the
matrix coefficients of the discrete series this is the vanishing of the orbital integrals at the
elements that are not elliptic.

Here `L` maps to a second group `G` by a homomorphism `j`, and the integral is over `Z \ G` against
a second factor `ψ` that is right invariant under `j L`. For example `L` is the real factor of an
adelic group `G`, and `ψ` is the orbital integrand at the finite places. Integrals over `Z \ G`
are written with the cutoff measure `ν.cutoffMeasure m` of
`TauCeti.MeasureTheory.Group.OrbitCutoff.Basic`.

The kernel `e` need not have compact support. Its decay is measured by a submultiplicative size
`N ≥ 1` on `L` and an exponent `B`: `‖e‖ N ^ B` is bounded, `‖e‖ N ^ (B + 1)` is integrable, and the
orbit has to be large enough for `‖ψ x‖ N (x⁻¹ γ x) ^ (-B)` to be integrable over `Z \ G`. The
height `H` changes by at most `N y` under right translation by `y`.

## Main results

* `TauCeti.integral_comp_mul_cutoffMeasure_eq_zero`: the vanishing of `∫ e (c x) ψ x` over `Z \ G`,
  for a map `c : G → L` with `c (x y) = y⁻¹ (c x) y` for `y` in `L`.
* `TauCeti.integral_comp_conj_mul_cutoffMeasure_eq_zero`: the case `c x = ρ (x⁻¹ γ x)` of an orbital
  integral, for a homomorphism `ρ : G → L` that is a left inverse of `j`.

## References

* Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966).
* P. Blanc and J.-L. Brylinski, *Cyclic homology and the Selberg principle*, J. Funct. Anal. 109
  (1992).

## Provenance

Adapted from `New.Space.integral_mul_tripleKernel_tripleRotate`,
`New.Space.mul_orbitalIntegral_eq_zero` (file
`src/Lib/Adelic/TraceFormula/TraceComparison.lean`) and the lemmas on triple kernels in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which is descended from https://github.com/lsernau/grh-lean. The statements there are for the
rational points of an adelic unitary group; here the groups, the size and the height are abstract.
-/

public section

noncomputable section

open MeasureTheory Measure

namespace TauCeti

/-! ### The triple kernel -/

section Kernel

variable {X L : Type*} [Group L]

/-- The integrand of an orbital integral of `e`, with `e` written as a triple convolution. -/
private def tripleKernel (e : L → ℂ) (ψ : X → ℂ) (c : X → L) (p : X × L × L) : ℂ :=
  e p.2.1 * (e p.2.2 * e (p.2.2⁻¹ * (p.2.1⁻¹ * c p.1))) * ψ p.1

variable [MeasurableSpace X] [MeasurableSpace L] [MeasurableMul₂ L] [MeasurableInv L]

private theorem measurable_tripleKernel {e : L → ℂ} {ψ : X → ℂ} {c : X → L} (he : Measurable e)
    (hψ : Measurable ψ) (hc : Measurable c) : Measurable (tripleKernel e ψ c) := by
  unfold tripleKernel
  fun_prop

variable {μ : Measure L}

/-- A weight of size at most `N y * N u` is integrable against the triple kernel, if `‖e‖ N ^ B` is
bounded and `‖e‖ N ^ (B + 1)` and `‖ψ‖ N (c x) ^ (-B)` are integrable. -/
private theorem integrable_mul_tripleKernel {e : L → ℂ} (he_meas : Measurable e) {N : L → ℝ}
    (hN : ∀ y, 1 ≤ N y) (hN_mul : ∀ y z, N (y * z) ≤ N y * N z) {B : ℕ} {C : ℝ}
    (he_bound : ∀ y, ‖e y‖ * N y ^ B ≤ C) (he_int : Integrable (fun y ↦ ‖e y‖ * N y ^ (B + 1)) μ)
    {ψ : X → ℂ} (hψ_meas : Measurable ψ) {c : X → L} (hc_meas : Measurable c)
    {l : Measure X} (hψ_int : Integrable (fun x ↦ ‖ψ x‖ * (N (c x) ^ B)⁻¹) l)
    {a : X × L × L → ℝ} (ha_meas : Measurable a) (ha : ∀ p, |a p| ≤ N p.2.1 * N p.2.2) :
    Integrable (fun p ↦ (a p : ℂ) * tripleKernel e ψ c p) (l.prod (μ.prod μ)) := by
  refine ((hψ_int.mul_prod (he_int.mul_prod he_int)).const_mul C).mono'
    ((Complex.measurable_ofReal.comp ha_meas).mul
      (measurable_tripleKernel he_meas hψ_meas hc_meas)).aestronglyMeasurable
    (.of_forall fun ⟨x, y, u⟩ ↦ ?_)
  have hN0 (y : L) : 0 < N y := one_pos.trans_le (hN y)
  set w := u⁻¹ * (y⁻¹ * c x) with hw
  -- As `c x = y u w`, the decay of `e w` is bounded by that of `c x` and the growth of `y`, `u`.
  have hw_bound : ‖e w‖ ≤ C * ((N y * N u) ^ B * (N (c x) ^ B)⁻¹) := by
    have h_size : N (c x) ≤ N y * N u * N w := by
      calc N (c x) = N (y * u * w) := by simp [hw, mul_assoc]
        _ ≤ N (y * u) * N w := hN_mul _ _
        _ ≤ N y * N u * N w := by gcongr; exacts [(hN0 w).le, hN_mul y u]
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (hN0 _) B)]
    calc ‖e w‖ * N (c x) ^ B ≤ ‖e w‖ * (N y * N u * N w) ^ B := by
          gcongr; exact (hN0 _).le
      _ = ‖e w‖ * N w ^ B * (N y * N u) ^ B := by ring
      _ ≤ C * (N y * N u) ^ B := by
          gcongr
          · exact pow_nonneg (mul_pos (hN0 y) (hN0 u)).le B
          · exact he_bound w
  calc ‖(a (x, y, u) : ℂ) * tripleKernel e ψ c (x, y, u)‖
      = |a (x, y, u)| * (‖e y‖ * (‖e u‖ * ‖e w‖) * ‖ψ x‖) := by
        simp [tripleKernel, hw]
    _ ≤ N y * N u * (‖e y‖ * (‖e u‖ * (C * ((N y * N u) ^ B * (N (c x) ^ B)⁻¹))) * ‖ψ x‖) := by
        gcongr
        · exact (mul_pos (hN0 y) (hN0 u)).le
        · exact ha (x, y, u)
    _ = C * (‖ψ x‖ * (N (c x) ^ B)⁻¹ * (‖e y‖ * N y ^ (B + 1) * (‖e u‖ * N u ^ (B + 1)))) := by
        ring

variable [SFinite μ] [μ.IsMulLeftInvariant]

/-- As `e ⋆ e = e`, a weight in `x` and `y` may be read at `y u` or at `y` against the triple
kernel. -/
private theorem integral_mul_tripleKernel_mul {e : L → ℂ}
    (he : ∀ y, ∫ z, e z * e (z⁻¹ * y) ∂μ = e y) {ψ : X → ℂ} {c : X → L} {l : Measure X} [SFinite l]
    {b : X → L → ℂ}
    (h_mul : Integrable (fun p : X × L × L ↦ b p.1 (p.2.1 * p.2.2) * tripleKernel e ψ c p)
      (l.prod (μ.prod μ)))
    (h_fst : Integrable (fun p : X × L × L ↦ b p.1 p.2.1 * tripleKernel e ψ c p)
      (l.prod (μ.prod μ))) :
    ∫ p, b p.1 (p.2.1 * p.2.2) * tripleKernel e ψ c p ∂l.prod (μ.prod μ) =
      ∫ x, ∫ y, b x y * (e y * e (y⁻¹ * c x) * ψ x) ∂μ ∂l ∧
    ∫ p, b p.1 p.2.1 * tripleKernel e ψ c p ∂l.prod (μ.prod μ) =
      ∫ x, ∫ y, b x y * (e y * e (y⁻¹ * c x) * ψ x) ∂μ ∂l := by
  constructor
  · -- substitute `(y, u) ↦ (u, u⁻¹ y)`
    have hS := (MeasurePreserving.id l).prod (measurePreserving_prod_inv_mul_swap μ μ)
    have h := hS.integrable_comp_of_integrable h_mul
    rw [← hS.map_eq, integral_map hS.measurable.aemeasurable
      (hS.map_eq.symm ▸ h_mul.aestronglyMeasurable)]
    refine (integral_prod _ h).trans ?_
    refine integral_congr_ae (h.prod_right_ae.mono fun x hx ↦ ?_)
    refine (integral_prod _ hx).trans (integral_congr_ae (.of_forall fun y ↦ ?_))
    calc _ = ∫ u, b x y * (e u * e (u⁻¹ * y) * e (y⁻¹ * c x) * ψ x) ∂μ := by
          simp [tripleKernel, mul_assoc]
      _ = b x y * (e y * e (y⁻¹ * c x) * ψ x) := by
          simp only [integral_const_mul, integral_mul_const, he]
  · rw [integral_prod _ h_fst]
    refine integral_congr_ae (h_fst.prod_right_ae.mono fun x hx ↦ ?_)
    refine (integral_prod _ hx).trans (integral_congr_ae (.of_forall fun y ↦ ?_))
    simp only [tripleKernel, integral_const_mul, integral_mul_const, he]

end Kernel

section Selberg

variable {G L : Type*} [Group G] [Group L]

/-! ### The rotation of triples -/

/-- The map `(x, y, u) ↦ (x y, u, u⁻¹ y⁻¹ c(x))` of triples. -/
private def tripleRotate (j : L →* G) (c : G → L) (p : G × L × L) : G × L × L :=
  (p.1 * j p.2.1, p.2.2, p.2.2⁻¹ * (p.2.1⁻¹ * c p.1))

private theorem tripleKernel_tripleRotate {e : L → ℂ} {ψ : G → ℂ} {c : G → L} {j : L →* G}
    (hc : ∀ x y, c (x * j y) = y⁻¹ * c x * y) (hψ : ∀ x y, ψ (x * j y) = ψ x) (p : G × L × L) :
    tripleKernel e ψ c (tripleRotate j c p) = tripleKernel e ψ c p := by
  simp only [tripleKernel, tripleRotate, hc, hψ, _root_.mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel_left, inv_mul_cancel_left]
  ring

variable [MeasurableSpace G] [MeasurableSpace L] [MeasurableMul₂ L] [MeasurableInv L]
  [MeasurableMul₂ G] [MeasurableInv G] {Z : Subgroup G} {ν : Measure Z} [SFinite ν]
  [ν.IsInvInvariant] [HasOrbitCutoff ν G] {m : Measure G} [SFinite m] [SMulInvariantMeasure Z G m]
  [m.IsMulRightInvariant] {μ : Measure L} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

/-- The rotation of triples preserves the integrals of functions that are
left invariant under `Z` in the first variable. -/
private theorem integral_comp_tripleRotate {c : G → L} {j : L →* G}
    (hc_meas : Measurable c) (hc : ∀ x y, c (x * j y) = y⁻¹ * c x * y)
    (hcZ : ∀ z ∈ Z, ∀ x, c (z * x) = c x) {f : G × L × L → ℂ} (hf_meas : Measurable f)
    (hf : Integrable f ((ν.cutoffMeasure m).prod (μ.prod μ)))
    (hf_rot : Integrable (f ∘ tripleRotate j c) ((ν.cutoffMeasure m).prod (μ.prod μ)))
    (hfZ : ∀ z ∈ Z, ∀ x q, f (z * x, q) = f (x, q)) :
    ∫ p, f (tripleRotate j c p) ∂(ν.cutoffMeasure m).prod (μ.prod μ) =
      ∫ p, f p ∂(ν.cutoffMeasure m).prod (μ.prod μ) := by
  -- The rotation translates `x` by `y`, and at the translated point applies the substitution `T`.
  let T (x : G) (q : L × L) : L × L := (q.2, q.2⁻¹ * (c x / q.1))
  have hT (x : G) : MeasurePreserving (T x) (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_prod_inv_mul_swap μ μ).comp
      ((measurePreserving_div_left μ (c x)).prod (.id μ))
  have hT_meas : Measurable fun p : G × L × L ↦ (p.1, T p.1 p.2) := by
    simp only [T, div_eq_mul_inv]
    fun_prop
  have hS : MeasurePreserving (fun p : G × L × L ↦ (p.1, T p.1 p.2))
      ((ν.cutoffMeasure m).prod (μ.prod μ)) ((ν.cutoffMeasure m).prod (μ.prod μ)) :=
    (MeasurePreserving.id _).skew_product (g := T) hT_meas.snd (.of_forall fun x ↦ (hT x).map_eq)
  have h_rot (x : G) (q : L × L) :
      tripleRotate j c (x, q) = (x * j q.1, T (x * j q.1) q) := by
    simp [tripleRotate, T, hc, div_eq_mul_inv, mul_assoc]
  calc ∫ p, f (tripleRotate j c p) ∂(ν.cutoffMeasure m).prod (μ.prod μ)
      = ∫ q, ∫ x, f (x * j q.1, T (x * j q.1) q) ∂ν.cutoffMeasure m ∂μ.prod μ := by
        simpa only [h_rot, Function.comp_apply] using integral_prod_symm _ hf_rot
    _ = ∫ q, ∫ x, f (x, T x q) ∂ν.cutoffMeasure m ∂μ.prod μ := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        refine (identDistrib_cutoffMeasure_mul_right (F := fun x ↦ f (x, T x q)) (j q.1)
          (hf_meas.comp (hT_meas.comp (measurable_id.prodMk measurable_const)))
          fun z x ↦ ?_).integral_eq
        simp only [T, Subgroup.smul_def, smul_eq_mul, hcZ z z.property, hfZ z z.property]
    _ = ∫ p : G × L × L, f (p.1, T p.1 p.2) ∂(ν.cutoffMeasure m).prod (μ.prod μ) :=
        (integral_prod_symm _ (hS.integrable_comp_of_integrable hf)).symm
    _ = ∫ p, f p ∂(ν.cutoffMeasure m).prod (μ.prod μ) :=
        (integral_map hS.measurable.aemeasurable
          (hS.map_eq.symm ▸ hf.aestronglyMeasurable)).symm.trans (by rw [hS.map_eq])

/-- The rotation of triples preserves the triple kernel, so a weight and its rotation have the same
integral against it. -/
private theorem integral_mul_tripleKernel_of_tripleRotate {j : L →* G} {c : G → L}
    (hc_meas : Measurable c) (hc : ∀ x y, c (x * j y) = y⁻¹ * c x * y)
    (hcZ : ∀ z ∈ Z, ∀ x, c (z * x) = c x) {e : L → ℂ} (he_meas : Measurable e) {ψ : G → ℂ}
    (hψ_meas : Measurable ψ) (hψ : ∀ x y, ψ (x * j y) = ψ x) (hψZ : ∀ z ∈ Z, ∀ x, ψ (z * x) = ψ x)
    {a a' : G × L × L → ℂ} (ha_meas : Measurable a) (haZ : ∀ z ∈ Z, ∀ x q, a (z * x, q) = a (x, q))
    (ha' : ∀ p, a (tripleRotate j c p) = a' p)
    (h : Integrable (fun p ↦ a p * tripleKernel e ψ c p) ((ν.cutoffMeasure m).prod (μ.prod μ)))
    (h' : Integrable (fun p ↦ a' p * tripleKernel e ψ c p) ((ν.cutoffMeasure m).prod (μ.prod μ))) :
    ∫ p, a' p * tripleKernel e ψ c p ∂(ν.cutoffMeasure m).prod (μ.prod μ) =
      ∫ p, a p * tripleKernel e ψ c p ∂(ν.cutoffMeasure m).prod (μ.prod μ) := by
  have h_rot (p : G × L × L) : a' p * tripleKernel e ψ c p =
      a (tripleRotate j c p) * tripleKernel e ψ c (tripleRotate j c p) := by
    rw [ha', tripleKernel_tripleRotate hc hψ]
  simp only [h_rot] at h' ⊢
  exact integral_comp_tripleRotate (f := fun p ↦ a p * tripleKernel e ψ c p) hc_meas hc hcZ
    (ha_meas.mul (measurable_tripleKernel he_meas hψ_meas hc_meas)) h h'
    fun z hz x q ↦ by simp [tripleKernel, haZ z hz, hcZ z hz, hψZ z hz]

/-- If `b` is an additive cocycle, `b x (y u) = b x y + b (x y) u`, with the constant value `ℓ` at
`(x, c x)`, then `ℓ` times the integral of `e (c x) ψ x` vanishes. -/
private theorem mul_integral_comp_mul_eq_zero {j : L →* G} {c : G → L} (hc_meas : Measurable c)
    (hc : ∀ x y, c (x * j y) = y⁻¹ * c x * y) (hcZ : ∀ z ∈ Z, ∀ x, c (z * x) = c x)
    {e : L → ℂ} (he_meas : Measurable e) (he : ∀ y, ∫ z, e z * e (z⁻¹ * y) ∂μ = e y)
    {ψ : G → ℂ} (hψ_meas : Measurable ψ) (hψ : ∀ x y, ψ (x * j y) = ψ x)
    (hψZ : ∀ z ∈ Z, ∀ x, ψ (z * x) = ψ x) {b : G → L → ℂ}
    (hb_meas : Measurable fun p : G × L ↦ b p.1 p.2)
    (hb : ∀ x y u, b x (y * u) = b x y + b (x * j y) u)
    (hbZ : ∀ z ∈ Z, ∀ x y, b (z * x) y = b x y) {ℓ : ℂ} (hbc : ∀ x, b x (c x) = ℓ)
    (h₀ : Integrable (tripleKernel e ψ c) ((ν.cutoffMeasure m).prod (μ.prod μ)))
    (h₁ : Integrable (fun p : G × L × L ↦ b p.1 p.2.1 * tripleKernel e ψ c p)
      ((ν.cutoffMeasure m).prod (μ.prod μ)))
    (h₁₂ : Integrable (fun p : G × L × L ↦ b p.1 (p.2.1 * p.2.2) * tripleKernel e ψ c p)
      ((ν.cutoffMeasure m).prod (μ.prod μ))) :
    ℓ * ∫ x, e (c x) * ψ x ∂ν.cutoffMeasure m = 0 := by
  -- The increments of the cocycle from `x` to `x y`, to `x y u` and to `x (c x)`. The rotation
  -- carries each to the next.
  let a₁ (p : G × L × L) : ℂ := b p.1 p.2.1
  let a₂ (p : G × L × L) : ℂ := b p.1 (p.2.1 * p.2.2) - b p.1 p.2.1
  let a₃ (p : G × L × L) : ℂ := ℓ - b p.1 (p.2.1 * p.2.2)
  have hR₁ (p : G × L × L) : a₁ (tripleRotate j c p) = a₂ p := by simp [a₁, a₂, tripleRotate, hb]
  have hR₂ (p : G × L × L) : a₂ (tripleRotate j c p) = a₃ p := by
    have h := hb p.1 p.2.1 (p.2.2 * (p.2.2⁻¹ * (p.2.1⁻¹ * c p.1)))
    rw [mul_inv_cancel_left, mul_inv_cancel_left, hbc] at h
    simp only [a₂, a₃, tripleRotate, mul_inv_cancel_left, h, hb p.1 p.2.1 p.2.2]
    ring
  have h₂ := h₁₂.sub h₁
  have h₃ := (h₀.const_mul ℓ).sub h₁₂
  have h_sub₂ := integral_sub h₁₂ h₁
  have h_sub₃ := integral_sub (h₀.const_mul ℓ) h₁₂
  simp only [Pi.sub_def, ← sub_mul] at h₂ h₃ h_sub₂ h_sub₃
  have ha₁ : Measurable a₁ :=
    hb_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have ha₂ : Measurable a₂ := (hb_meas.comp
    (by fun_prop : Measurable fun p : G × L × L ↦ (p.1, p.2.1 * p.2.2))).sub ha₁
  have e₁₂ := integral_mul_tripleKernel_of_tripleRotate hc_meas hc hcZ he_meas hψ_meas hψ hψZ ha₁
    (fun z hz x q ↦ hbZ z hz x _) hR₁ h₁ h₂
  have e₂₃ := integral_mul_tripleKernel_of_tripleRotate hc_meas hc hcZ he_meas hψ_meas hψ hψZ ha₂
    (fun z hz x q ↦ by simp only [a₂, hbZ z hz]) hR₂ h₂ h₃
  -- As `e ⋆ e = e`, the first two increments together have the same integral as the first.
  obtain ⟨h_mul, h_fst⟩ := integral_mul_tripleKernel_mul he h₁₂ h₁
  have h_one := (integral_mul_tripleKernel_mul (b := fun _ _ ↦ 1) (ψ := ψ) (c := c) he
    (by simpa using h₀) (by simpa using h₀)).1
  simp only [one_mul, integral_mul_const, he] at h_one
  rw [← h_one, ← integral_const_mul]
  simp only [a₁, a₂, a₃] at e₁₂ e₂₃
  linear_combination e₂₃ + 2 * h_sub₂ - h_sub₃ - e₁₂ + 3 * h_mul - 3 * h_fst

/-! ### The Selberg principle -/

/-- **The Selberg principle.** Let `j : L → G` be a homomorphism, `Z` a subgroup of `G` with an
orbit cutoff, and `m` a measure on `G` that is right invariant and invariant under `Z`. Let
`c : G → L` and `ψ : G → ℂ` be left `Z`-invariant with `c (x * j y) = y⁻¹ * c x * y` and
`ψ (x * j y) = ψ x`, and let `e` satisfy `e ⋆ e = e` for a left and inversion invariant measure `μ`
on `L`. For a submultiplicative `N ≥ 1` on `L`, suppose that `‖e‖ N ^ B` is bounded and that
`‖e‖ N ^ (B + 1)` on `L` and `‖ψ x‖ N (c x) ^ (-B)` on `Z \ G` are integrable.

Suppose a height `H : G → ℝ` changes by at most `N y` from `x` to `x * j y`, by a constant under
left translation by each `z ∈ Z`, and by the same constant `ℓ ≠ 0` from `x` to `x * j (c x)` for
every `x`. Then the integral of `e (c x) * ψ x` over `Z \ G` vanishes. All functions are assumed
measurable. -/
theorem integral_comp_mul_cutoffMeasure_eq_zero {j : L →* G} (hj : Measurable j) {c : G → L}
    (hc_meas : Measurable c) (hc : ∀ x y, c (x * j y) = y⁻¹ * c x * y)
    (hcZ : ∀ z ∈ Z, ∀ x, c (z * x) = c x)
    {e : L → ℂ} (he_meas : Measurable e) (he : ∀ y, ∫ z, e z * e (z⁻¹ * y) ∂μ = e y)
    {N : L → ℝ} (hN : ∀ y, 1 ≤ N y) (hN_mul : ∀ y z, N (y * z) ≤ N y * N z)
    {B : ℕ} {C : ℝ} (he_bound : ∀ y, ‖e y‖ * N y ^ B ≤ C)
    (he_int : Integrable (fun y ↦ ‖e y‖ * N y ^ (B + 1)) μ)
    {ψ : G → ℂ} (hψ_meas : Measurable ψ) (hψ : ∀ x y, ψ (x * j y) = ψ x)
    (hψZ : ∀ z ∈ Z, ∀ x, ψ (z * x) = ψ x)
    (hψ_int : Integrable (fun x ↦ ‖ψ x‖ * (N (c x) ^ B)⁻¹) (ν.cutoffMeasure m))
    {H : G → ℝ} (hH_meas : Measurable H) (hH : ∀ x y, |H (x * j y) - H x| ≤ N y)
    (hHZ : ∀ z ∈ Z, ∃ s, ∀ x, H (z * x) = s + H x)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) (hHc : ∀ x, H (x * j (c x)) = ℓ + H x) :
    ∫ x, e (c x) * ψ x ∂ν.cutoffMeasure m = 0 := by
  have hN0 (y : L) : 0 ≤ N y := zero_le_one.trans (hN y)
  have h_int {a : G × L × L → ℝ} (ha : Measurable a) (h : ∀ p, |a p| ≤ N p.2.1 * N p.2.2) :=
    integrable_mul_tripleKernel he_meas hN hN_mul he_bound he_int hψ_meas hc_meas hψ_int ha h
  refine (mul_eq_zero.1 (mul_integral_comp_mul_eq_zero (ℓ := (ℓ : ℂ))
    (b := fun x y ↦ ((H (x * j y) - H x : ℝ) : ℂ)) hc_meas hc hcZ he_meas he hψ_meas hψ hψZ
    (by fun_prop) (fun x y u ↦ ?_) (fun z hz x y ↦ ?_) (fun x ↦ ?_) ?_ ?_ ?_)).resolve_left
    (Complex.ofReal_ne_zero.2 hℓ)
  · simp [mul_assoc]
  · obtain ⟨s, hs⟩ := hHZ z hz
    simp [mul_assoc, hs]
  · simp [hHc]
  · simpa using h_int (a := fun _ ↦ 1) measurable_const fun p ↦ by
      simpa using one_le_mul_of_one_le_of_one_le (hN p.2.1) (hN p.2.2)
  · exact h_int (a := fun p ↦ H (p.1 * j p.2.1) - H p.1) (by fun_prop) fun p ↦
      (hH _ _).trans (le_mul_of_one_le_right (hN0 _) (hN _))
  · exact h_int (a := fun p ↦ H (p.1 * j (p.2.1 * p.2.2)) - H p.1) (by fun_prop) fun p ↦
      (hH _ _).trans (hN_mul _ _)

/-- **The Selberg principle for orbital integrals.** Let `j : L → G` and `ρ : G → L` be
homomorphisms with `ρ ∘ j = id`, let `Z` be a subgroup of the centralizer of `γ ∈ G` with an orbit
cutoff, and `m` a measure on `G` that is right invariant and invariant under `Z`. Let `ψ : G → ℂ` be
left `Z`-invariant and right invariant under `j L`, and let `e` satisfy `e ⋆ e = e` for a left and
inversion invariant measure `μ` on `L`. For a submultiplicative `N ≥ 1` on `L`, suppose that
`‖e‖ N ^ B` is bounded and that `‖e‖ N ^ (B + 1)` on `L` and `‖ψ x‖ N (ρ (x⁻¹ * γ * x)) ^ (-B)` on
`Z \ G` are integrable.

Suppose a height `H : L → ℝ` changes by at most `N z` under right translation by `z`, by a constant
under left translation by `ρ z` for each `z ∈ Z`, and by `ℓ ≠ 0` under left translation by `ρ γ`.
Then the integral of `e (ρ (x⁻¹ * γ * x)) * ψ x` over `Z \ G` vanishes. All functions are assumed
measurable. -/
theorem integral_comp_conj_mul_cutoffMeasure_eq_zero {j : L →* G} (hj : Measurable j)
    {ρ : G →* L} (hρ : Measurable ρ) (hρj : ∀ y, ρ (j y) = y)
    {e : L → ℂ} (he_meas : Measurable e) (he : ∀ y, ∫ z, e z * e (z⁻¹ * y) ∂μ = e y)
    {N : L → ℝ} (hN : ∀ y, 1 ≤ N y) (hN_mul : ∀ y z, N (y * z) ≤ N y * N z)
    {B : ℕ} {C : ℝ} (he_bound : ∀ y, ‖e y‖ * N y ^ B ≤ C)
    (he_int : Integrable (fun y ↦ ‖e y‖ * N y ^ (B + 1)) μ)
    {γ : G} (hγ : ∀ z ∈ Z, Commute z γ) {ψ : G → ℂ} (hψ_meas : Measurable ψ)
    (hψ : ∀ x y, ψ (x * j y) = ψ x) (hψZ : ∀ z ∈ Z, ∀ x, ψ (z * x) = ψ x)
    (hψ_int : Integrable (fun x ↦ ‖ψ x‖ * (N (ρ (x⁻¹ * γ * x)) ^ B)⁻¹) (ν.cutoffMeasure m))
    {H : L → ℝ} (hH_meas : Measurable H) (hH : ∀ y z, |H (y * z) - H y| ≤ N z)
    (hHZ : ∀ z ∈ Z, ∃ s, ∀ y, H (ρ z * y) = s + H y)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) (hHγ : ∀ y, H (ρ γ * y) = ℓ + H y) :
    ∫ x, e (ρ (x⁻¹ * γ * x)) * ψ x ∂ν.cutoffMeasure m = 0 := by
  refine integral_comp_mul_cutoffMeasure_eq_zero hj (H := fun x ↦ H (ρ x)) (by fun_prop)
    (fun x y ↦ by simp [hρj, mul_assoc]) (fun z hz x ↦ ?_) he_meas he hN hN_mul he_bound he_int
    hψ_meas hψ hψZ hψ_int (by fun_prop) (fun x y ↦ by simpa [hρj] using hH (ρ x) y)
    (fun z hz ↦ ?_) hℓ fun x ↦ ?_
  · have h : z⁻¹ * (γ * (z * x)) = γ * x := by
      rw [← mul_assoc γ, ← (hγ z hz).eq, mul_assoc, inv_mul_cancel_left]
    simp only [_root_.mul_inv_rev, mul_assoc, h]
  · obtain ⟨s, hs⟩ := hHZ z hz
    exact ⟨s, fun x ↦ by simp [hs]⟩
  · simp [hρj, mul_assoc, hHγ]

end Selberg

end TauCeti
