/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.GroupTheory.TransversalWord
public import TauCeti.Order.Filter.Cofinite.Basic
import TauCeti.GroupTheory.PositiveDefinite.Bounds

/-!
# Restriction, limits, zero extension and induction of positive-definite functions

A function `φ : G → 𝕜` on a group, valued in an `RCLike` field `𝕜`, is positive definite when
`∑ᵢ ∑ⱼ conj (cᵢ) cⱼ φ (gᵢ⁻¹ gⱼ) ≥ 0` for all finite families, that is, when the kernel
`(g, h) ↦ φ (g⁻¹ * h)` is positive semidefinite in the sense of Mathlib's `Matrix.PosSemidef`.
This file proves that positive-definite functions on discrete groups are stable under the
operations used to pass between a group and its subgroups:

* restriction along a group homomorphism, in particular to a subgroup;
* pointwise limits along any nontrivial filter;
* extension by zero from a subgroup `H` to `G`;
* induction from a subgroup `H` of finite index: for a section `s` of `G → G ⧸ H`, the function
  `g ↦ [G : H]⁻¹ ∑_{x ∈ G ⧸ H} φ₀ ((s (g • x))⁻¹ * g * s x)`, with `φ₀` the extension of `φ`
  by zero. Its arguments `(s (g • x))⁻¹ * g * s x` lie in `H`; it agrees with `φ` at `1`, vanishes
  at infinity when `φ` does, and is uniformly close to `1` on `g` when `φ` is close to `1` at
  the finitely many points `(s (g • x))⁻¹ * g * s x`. When `s` fixes the identity coset and `φ` is
  normalized positive definite, `[G : H] * (1 - re (inducedFun s φ h))` dominates `1 - re (φ h)`
  for every `h ∈ H`.

Pointwise products are covered by Mathlib's Schur product theorem
`Matrix.PosSemidef.hadamard`, since the kernel of `φ * ψ` is the Hadamard product of the kernels.

Extension by zero and induction are the two ways a positive-definite function on a subgroup
yields one on the whole group, and they carry vanishing at infinity along. They give the
permanence of the Haagerup property under increasing unions and finite-index overgroups.

## Main declarations

* `Matrix.PosSemidef.comp_monoidHom`: restriction along a group homomorphism.
* `TauCeti.posSemidef_inv_mul_of_tendsto`: pointwise limits.
* `Matrix.PosSemidef.extend_subtype`: extension by zero from a subgroup.
* `TauCeti.inducedFun`: the function induced from a subgroup of finite index along a section,
  with `TauCeti.posSemidef_inducedFun`, `TauCeti.inducedFun_one`,
  `TauCeti.tendsto_inducedFun_cofinite`, `TauCeti.inducedFunSamples`,
  `TauCeti.norm_inducedFun_sub_one_lt`, `TauCeti.norm_inducedFun_sub_one_lt_of_mem_samples`,
  `TauCeti.card_mul_one_sub_re_inducedFun`, and
  `TauCeti.one_sub_re_le_card_mul_one_sub_re_inducedFun`.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §16.1.
* P.-A. Cherix, M. Cowling, P. Jolissaint, P. Julg and A. Valette, *Groups with the Haagerup
  property*, Progress in Mathematics 197, Birkhäuser (2001).
* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Appendix C.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped BigOperators ComplexOrder

namespace Matrix.PosSemidef

variable {𝕜 G K : Type*} [RCLike 𝕜] [Group G] [Group K]

/-- The restriction of a positive-definite function on `G` along a group homomorphism `f : K →* G`
is positive definite. In particular, the restriction to a subgroup is positive definite. -/
theorem comp_monoidHom {φ : G → 𝕜} (hφ : (of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    (f : K →* G) : (of fun a b : K ↦ φ (f (a⁻¹ * b))).PosSemidef := by
  convert hφ.submatrix f using 1
  ext a b
  simp

/-- **Extension by zero.** The extension by zero of a positive-definite function on a subgroup
`H` is a positive-definite function on `G`. -/
theorem extend_subtype {H : Subgroup G} {φ : H → 𝕜}
    (hφ : (of fun a b : H ↦ φ (a⁻¹ * b)).PosSemidef) :
    (of fun g h : G ↦ Function.extend Subtype.val φ 0 (g⁻¹ * h)).PosSemidef := by
  classical
  -- The `H`-coordinate of `g` relative to the chosen representative of the coset `gH`.
  let c : G → H := fun g ↦
    ⟨(g : G ⧸ H).out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : G ⧸ H))⟩
  -- The kernel is the Hadamard product of the indicator of `gH = hH` with `φ (c g⁻¹ * c h)`.
  convert ((PosSemidef.diagonal (d := fun _ : G ⧸ H ↦ (1 : 𝕜)) fun _ ↦ zero_le_one).submatrix
    ((↑) : G → G ⧸ H)).hadamard (hφ.submatrix c) using 1
  ext g h
  simp only [of_apply, hadamard_apply, submatrix_apply, diagonal_apply]
  by_cases hgh : (g : G ⧸ H) = h
  · have hmem : g⁻¹ * h ∈ H := QuotientGroup.eq.mp hgh
    have hc : (c g)⁻¹ * c h = ⟨g⁻¹ * h, hmem⟩ := by
      ext
      simp [c, hgh, mul_assoc]
    rw [ite_eq_left hgh, one_mul, hc]
    exact Subtype.val_injective.extend_apply φ 0 ⟨g⁻¹ * h, hmem⟩
  · rw [ite_eq_right hgh, zero_mul, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦
      hgh (QuotientGroup.eq.mpr (ha ▸ a.property)), Pi.zero_apply]

end Matrix.PosSemidef

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G]

/-- A pointwise limit, along a nontrivial filter, of positive-definite functions on a group is
positive definite. -/
theorem posSemidef_inv_mul_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → G → 𝕜}
    {ψ : G → 𝕜} (hφ : ∀ i, (of fun g h : G ↦ φ i (g⁻¹ * h)).PosSemidef)
    (hψ : ∀ g, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g))) :
    (of fun g h : G ↦ ψ (g⁻¹ * h)).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun g ↦ tendsto_pi_nhds.mpr fun h ↦ hψ (g⁻¹ * h))
    (Eventually.of_forall hφ)

variable {H : Subgroup G}

section FintypeQuotient

variable [Fintype (G ⧸ H)]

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

/-- The finite set of transversal words `lWord H s (g • x) g` in `H` at which `inducedFun s φ`
samples `φ` as `g` ranges over `F` and `x` ranges over `G ⧸ H`. -/
def inducedFunSamples [DecidableEq H] {s : G ⧸ H → G} (hs : ∀ x, (s x : G ⧸ H) = x)
    (F : Finset G) : Finset H :=
  (F ×ˢ Finset.univ).image fun p : G × G ⧸ H ↦
    ⟨lWord H s (p.1 • p.2) p.1, lWord_mem H s hs (p.1 • p.2) p.1⟩

/-- If `φ` is within `ε` of `1` at the finitely many transversal words `lWord H s (g • x) g` of
`H`, then the induced function is within `ε` of `1` at `g`. -/
theorem norm_inducedFun_sub_one_lt {s : G ⧸ H → G} (hs : ∀ x, (s x : G ⧸ H) = x) {φ : H → 𝕜}
    {g : G} {ε : ℝ}
    (hφ : ∀ x, ‖φ ⟨lWord H s (g • x) g, lWord_mem H s hs (g • x) g⟩ - 1‖ < ε) :
    ‖inducedFun s φ g - 1‖ < ε := by
  rw [inducedFun_sub_one hs φ g]
  exact (RCLike.norm_expect_le (K := 𝕜)).trans_lt <|
    Finset.expect_lt (fun x _ ↦ (hφ x).le) ⟨_, Finset.mem_univ ((1 : G) : G ⧸ H), hφ _⟩

/-- If `φ` is within `ε` of `1` on `inducedFunSamples hs F`, then `inducedFun s φ` is within `ε` of
`1` on `F`. -/
theorem norm_inducedFun_sub_one_lt_of_mem_samples [DecidableEq H] {s : G ⧸ H → G}
    (hs : ∀ x, (s x : G ⧸ H) = x) {φ : H → 𝕜} {F : Finset G} {ε : ℝ}
    (hφ : ∀ k ∈ inducedFunSamples hs F, ‖φ k - 1‖ < ε) :
    ∀ g ∈ F, ‖inducedFun s φ g - 1‖ < ε :=
  fun _ hg ↦ norm_inducedFun_sub_one_lt hs fun x ↦
    hφ _ (Finset.mem_image.mpr ⟨(_, x), Finset.mem_product.mpr ⟨hg, Finset.mem_univ x⟩, rfl⟩)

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
    exact map_expect ((RCLike.reLm : 𝕜 →ₗ[ℝ] ℝ).restrictScalars ℚ≥0) _ _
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
      lWord_mem H s hs ((h : G) • ((1 : G) : G ⧸ H)) h⟩ : H) = h := by
    refine Subtype.ext ?_
    dsimp only
    rw [lWord_def, inv_smul_smul, hsmul, hs1]
    group
  rw [card_mul_one_sub_re_inducedFun hs φ h]
  simpa only [hx₀] using Finset.single_le_sum
    (f := fun x : G ⧸ H ↦
      1 - RCLike.re (φ ⟨lWord H s ((h : G) • x) h, lWord_mem H s hs ((h : G) • x) h⟩))
    (fun x _ ↦ hφ.one_sub_re_nonneg h1 _) (Finset.mem_univ ((1 : G) : G ⧸ H))

end FintypeQuotient

end TauCeti
