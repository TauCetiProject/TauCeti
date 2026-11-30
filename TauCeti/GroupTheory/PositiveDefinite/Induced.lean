/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.GroupTheory.PositiveDefinite.Basic
public import TauCeti.GroupTheory.TransversalWord
import TauCeti.GroupTheory.PositiveDefinite.Bounds

/-!
# Positive-definite functions induced from finite-index subgroups

For a subgroup `H` of finite index in a discrete group `G` and a section `s` of `G → G ⧸ H`,
`TauCeti.inducedFun s φ` averages the zero extension `φ₀` of `φ : H → 𝕜` over the cosets of `H`:
```
inducedFun s φ g = [G : H]⁻¹ * ∑ x : G ⧸ H, φ₀ ((s (g • x))⁻¹ * g * s x).
```
Its arguments `(s (g • x))⁻¹ * g * s x` are the transversal words `lWord H s (g • x) g ∈ H`. The
induced function agrees with `φ` at `1`, preserves positive definiteness and vanishing at infinity,
is uniformly close to `1` on a finite set `F ⊆ G` once `φ` is close to `1` on the transversal-word
sample set `TauCeti.lWordSamples hs F`, and satisfies `[G : H] * (1 - re (inducedFun s φ h)) ≥
1 - re (φ h)` for every `h ∈ H` when `s` fixes the identity coset and `φ` is normalized positive
definite.

## Main declarations

* `TauCeti.inducedFun`: the function induced from a subgroup of finite index along a section.
* `TauCeti.inducedFun_apply`: its defining formula.
* `TauCeti.inducedFun_one`: agreement with `φ` at the identity.
* `TauCeti.posSemidef_inducedFun`: induction preserves positive definiteness.
* `TauCeti.tendsto_inducedFun_cofinite`: induction preserves vanishing at infinity.
* `TauCeti.norm_inducedFun_sub_one_lt` and `TauCeti.norm_inducedFun_sub_one_lt_of_mem_samples`:
  uniform closeness to `1` from closeness on `TauCeti.lWordSamples`.
* `TauCeti.card_mul_one_sub_re_inducedFun` and
  `TauCeti.one_sub_re_le_card_mul_one_sub_re_inducedFun`: coset-average real-part identity and
  lower bound for normalized positive-definite functions.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §16.1.
* P.-A. Cherix, M. Cowling, P. Jolissaint, P. Julg and A. Valette, *Groups with the Haagerup
  property*, Progress in Mathematics 197, Birkhäuser (2001), Proposition 6.1.5.
* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Appendix C.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped BigOperators ComplexOrder

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] {H : Subgroup G} [Fintype (G ⧸ H)]

/-- The function induced from a function `φ` on a subgroup `H` of finite index along a map
`s : G ⧸ H → G`, normally a section of the projection `G → G ⧸ H`: its value at `g` is the average
over the cosets `x` of the extension by zero of `φ` at `(s (g • x))⁻¹ * g * s x`. When `s` is a
section and `φ` is positive definite with `φ 1 = 1`, this is the coefficient of the induced unitary
representation at a unit vector spread evenly over the cosets. -/
def inducedFun (s : G ⧸ H → G) (φ : H → 𝕜) (g : G) : 𝕜 :=
  (Fintype.card (G ⧸ H) : 𝕜)⁻¹ * ∑ x, Function.extend Subtype.val φ 0 ((s (g • x))⁻¹ * g * s x)

/-- The defining formula of `TauCeti.inducedFun`. -/
theorem inducedFun_apply (s : G ⧸ H → G) (φ : H → 𝕜) (g : G) :
    inducedFun s φ g = (Fintype.card (G ⧸ H) : 𝕜)⁻¹ *
      ∑ x, Function.extend Subtype.val φ 0 ((s (g • x))⁻¹ * g * s x) :=
  (rfl)

/-- The induced function agrees with `φ` at the identity. -/
@[simp]
theorem inducedFun_one (s : G ⧸ H → G) (φ : H → 𝕜) : inducedFun s φ 1 = φ 1 := by
  have h1 : Function.extend Subtype.val φ 0 (1 : G) = φ 1 :=
    Subtype.val_injective.extend_apply φ 0 (1 : H)
  simp [inducedFun_apply, h1]

/-- **Induction.** The function induced from a positive-definite function on a subgroup of finite
index is positive definite, along any map `s : G ⧸ H → G`. -/
theorem posSemidef_inducedFun (s : G ⧸ H → G) {φ : H → 𝕜}
    (hφ : (of fun a b : H ↦ φ (a⁻¹ * b)).PosSemidef) :
    (of fun g h : G ↦ inducedFun s φ (g⁻¹ * h)).PosSemidef := by
  -- After the substitution `x = h⁻¹ • y`, the term of the coset `y` is the kernel of the
  -- extension by zero of `φ` evaluated at `g * s (g⁻¹ • y)` and `h * s (h⁻¹ • y)`.
  convert (posSemidef_sum Finset.univ fun y _ ↦
    hφ.extend_subtype.submatrix fun g ↦ g * s (g⁻¹ • y)).smul
      (by simp : (0 : 𝕜) ≤ (Fintype.card (G ⧸ H) : 𝕜)⁻¹) using 1
  refine Matrix.ext fun g h ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, of_apply, submatrix_apply, inducedFun_apply,
    smul_eq_mul]
  congr 1
  refine Fintype.sum_equiv (MulAction.toPerm h : Equiv.Perm (G ⧸ H)) _ _ fun x ↦ ?_
  simp [smul_smul, mul_assoc]

/-- The function induced from a function vanishing at infinity on a subgroup of finite index
vanishes at infinity. -/
theorem tendsto_inducedFun_cofinite (s : G ⧸ H → G) {φ : H → 𝕜}
    (hφ : Tendsto φ cofinite (𝓝 0)) : Tendsto (inducedFun s φ) cofinite (𝓝 0) := by
  -- Each `g ↦ (s (g • x))⁻¹ * g * s x` has finite fibres, since `g` is recovered from its value
  -- `k` as `s (g • x) * k * (s x)⁻¹` and `s` has finite range.
  have hfib (x : G ⧸ H) : Tendsto (fun g ↦ (s (g • x))⁻¹ * g * s x) cofinite cofinite := by
    refine Tendsto.cofinite_of_finite_preimage_singleton fun k ↦ Set.Finite.to_subtype <|
      ((Set.finite_range s).image fun r ↦ r * k * (s x)⁻¹).subset fun g hg ↦ ?_
    refine ⟨s (g • x), Set.mem_range_self _, ?_⟩
    rw [← Set.mem_singleton_iff.mp hg]
    group
  have hext : Tendsto (Function.extend Subtype.val φ 0) cofinite (𝓝 0) :=
    hφ.extend_cofinite Subtype.val (pure_le_nhds 0)
  have h := (tendsto_finsetSum Finset.univ fun x _ ↦ hext.comp (hfib x)).const_mul
    (Fintype.card (G ⧸ H) : 𝕜)⁻¹
  rw [Finset.sum_const_zero, mul_zero] at h
  exact h.congr fun g ↦ (inducedFun_apply s φ g).symm

/-- For a section `s` of `G → G ⧸ H`, `inducedFun s φ g` is the coset average of `φ` evaluated at
the transversal words `lWord H s (g • x) g`. -/
private theorem inducedFun_eq_expect {s : G ⧸ H → G} (hs : ∀ x, (s x : G ⧸ H) = x)
    (φ : H → 𝕜) (g : G) :
    inducedFun s φ g =
      𝔼 x : G ⧸ H, φ ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩ := by
  have hext (x : G ⧸ H) : Function.extend Subtype.val φ 0 ((s (g • x))⁻¹ * g * s x) =
      φ ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩ := by
    rw [← Subtype.val_injective.extend_apply φ 0 ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩]
    simp [lWord_def]
  simp only [inducedFun_apply, hext, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

/-- Centered coset-average formula: `inducedFun s φ g - 1` is the average of `φ (…) - 1` over
the cosets `x : G ⧸ H`. -/
private theorem inducedFun_sub_one {s : G ⧸ H → G} (hs : ∀ x, (s x : G ⧸ H) = x) (φ : H → 𝕜)
    (g : G) :
    inducedFun s φ g - 1 =
      𝔼 x : G ⧸ H, (φ ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩ - 1) := by
  rw [inducedFun_eq_expect hs, Finset.expect_sub_distrib, Fintype.expect_const]

/-- If `φ` is within `ε` of `1` at the finitely many transversal words `lWord H s (g • x) g` of
`H`, then the induced function is within `ε` of `1` at `g`. -/
theorem norm_inducedFun_sub_one_lt {s : G ⧸ H → G} (hs : ∀ x, (s x : G ⧸ H) = x) {φ : H → 𝕜}
    {g : G} {ε : ℝ}
    (hφ : ∀ x, ‖φ ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩ - 1‖ < ε) :
    ‖inducedFun s φ g - 1‖ < ε := by
  rw [inducedFun_sub_one hs φ g]
  exact (RCLike.norm_expect_le (K := 𝕜)).trans_lt <|
    Finset.expect_lt (fun x _ ↦ (hφ x).le) ⟨_, Finset.mem_univ ((1 : G) : G ⧸ H), hφ _⟩

/-- If `φ` is within `ε` of `1` on `lWordSamples hs F`, then `inducedFun s φ` is within `ε` of `1`
on `F`. -/
theorem norm_inducedFun_sub_one_lt_of_mem_samples [DecidableEq H] {s : G ⧸ H → G}
    (hs : ∀ x, (s x : G ⧸ H) = x) {φ : H → 𝕜} {F : Finset G} {ε : ℝ}
    (hφ : ∀ k ∈ lWordSamples hs F, ‖φ k - 1‖ < ε) :
    ∀ g ∈ F, ‖inducedFun s φ g - 1‖ < ε :=
  fun _ hg ↦ norm_inducedFun_sub_one_lt hs fun x ↦
    hφ _ ((mem_lWordSamples_iff hs).mpr ⟨_, hg, x, rfl⟩)

/-- For a section `s` of `G → G ⧸ H`, `[G : H] * (1 - re (inducedFun s φ g))` equals the sum of
`1 - re (φ (lWord H s (g • x) g))` over all cosets `x : G ⧸ H`. -/
theorem card_mul_one_sub_re_inducedFun {s : G ⧸ H → G} (hs : ∀ x, (s x : G ⧸ H) = x)
    (φ : H → 𝕜) (g : G) :
    (Fintype.card (G ⧸ H) : ℝ) * (1 - RCLike.re (inducedFun s φ g)) =
      ∑ x : G ⧸ H, (1 - RCLike.re (φ ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩)) := by
  have hre : 1 - RCLike.re (inducedFun s φ g) =
      𝔼 x : G ⧸ H, (1 - RCLike.re (φ ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩)) := by
    rw [inducedFun_eq_expect hs, Finset.expect_sub_distrib, Fintype.expect_const]
    congr 1
    simpa only [LinearMap.restrictScalars_apply, RCLike.reLm_coe] using
      map_expect ((RCLike.reLm : 𝕜 →ₗ[ℝ] ℝ).restrictScalars ℚ≥0)
        (fun x : G ⧸ H ↦ φ ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩) Finset.univ
  rw [hre, Fintype.card_mul_expect]

/-- For a normalized positive-definite function `φ` on a finite-index subgroup `H` and a section
`s` fixing the identity coset, `1 - re (φ h)` is bounded above by
`[G : H] * (1 - re (inducedFun s φ h))` for every `h : H`. -/
theorem one_sub_re_le_card_mul_one_sub_re_inducedFun {s : G ⧸ H → G}
    (hs : ∀ x, (s x : G ⧸ H) = x) (hs1 : s ((1 : G) : G ⧸ H) = 1) {φ : H → 𝕜}
    (hφ : (of fun a b : H ↦ φ (a⁻¹ * b)).PosSemidef) (h1 : φ 1 = 1) (h : H) :
    1 - RCLike.re (φ h) ≤ (Fintype.card (G ⧸ H) : ℝ) * (1 - RCLike.re (inducedFun s φ h)) := by
  have hsmul : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    MulAction.mem_stabilizer_iff.mp (by rw [MulAction.stabilizer_quotient H]; exact h.property)
  have hx₀ : (⟨lWord H s ((h : G) • ((1 : G) : G ⧸ H)) h,
      lWord_mem H s hs ((h : G) • ((1 : G) : G ⧸ H)) h⟩ : H) = h :=
    Subtype.ext <| by
      simpa only [hsmul, hs1, one_mul, mul_one] using
        transversal_smul_mul_lWord H s ((1 : G) : G ⧸ H) h
  rw [card_mul_one_sub_re_inducedFun hs φ h]
  simpa only [hx₀] using Finset.single_le_sum
    (f := fun x : G ⧸ H ↦
      1 - RCLike.re (φ ⟨lWord H s ((h : G) • x) h, lWord_mem H s hs ((h : G) • x) h⟩))
    (fun x _ ↦ hφ.one_sub_re_nonneg h1 _) (Finset.mem_univ ((1 : G) : G ⧸ H))

end TauCeti
