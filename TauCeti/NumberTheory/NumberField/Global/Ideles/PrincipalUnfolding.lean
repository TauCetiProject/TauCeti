/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
-- Proof-only: unfolding over a discrete subgroup, and discreteness of the principal ideles.
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact

/-!
# Unfolding a sum over `Kˣ` against the integral over the idele classes

Let `K` be a number field, `μ` a Haar measure on its ideles `𝔸_K^×` and `Γ` the principal ideles,
so that `Γ.cutoffMeasure μ` computes integrals over the idele classes `𝔸_K^× / Kˣ`. Let `a ↦ a′`
be an automorphism `j` of `𝔸_K^×` that permutes the principal ideles, and let `ν` and `ρ` be
s-finite measures on the infinite ideles `K_∞ˣ` and the finite ideles `𝔸_{K,f}ˣ` such that
`a ↦ (a′_∞, a′_f)` carries `μ` to `ν × ρ`. For integrable functions `Z` of `K_∞ˣ` (with two
parameters `y₁`, `y₂` in s-finite measure spaces) and `ζ` of `𝔸_{K,f}ˣ`, and an idele `c`, the
function `Θ(a, y₁, y₂) = ∑_{ξ ∈ Kˣ} Z(y₁, y₂, (ξ a′ c)_∞) ζ((ξ a′ c)_f)` is integrable over the
idele classes and its integral is `(∫ Z) (∫ ζ dρ)`.

A variant has a multiplicative weight `ω` that is trivial on the principal ideles, such as
`χ(x) |x|^s` for a Hecke character `χ`: this is Tate's integral
`∫ ω(x) ∑_{ξ ∈ Kˣ} F(y₁, y₂, ξ x)`, for a function `F` that is a product of a function of the
infinite part and a function of the finite part of its argument, up to a translation.

The automorphisms of interest are `a′ = a`, and `a′ = (τ • a)⁻¹` for a Galois automorphism `τ`
of `K`; for the complex conjugation of a CM field the second is `a′ = ā⁻¹`.

## Main results

* `TauCeti.GlobalNumberFields.integral_cutoffMeasure_tsum_unitEmbedding_mul`: the unfolding for
  an automorphism `j` of the ideles that preserves the principal ideles, `j(x) ∈ Kˣ ↔ x ∈ Kˣ`.
* `TauCeti.GlobalNumberFields.integral_cutoffMeasure_tsum_unitEmbedding_mul_smul_inv`:
  the case `a′ = (τ • a)⁻¹` for `τ ∈ Aut(K/F)`.
* `TauCeti.GlobalNumberFields.integral_cutoffMeasure_mul_tsum_of_factor`: Tate's integral of a
  function that factors, for a weight `ω`.

## References

Adapted from `New.Exchange.integral_ideleClass_tsum`,
`New.Exchange.exists_equiv_principalAdeleUnits` and
`New.Exchange.measurePreserving_prod_parameters` in
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the variable `a′` is `a` or `ā⁻¹` for a
CM field; here it is any automorphism of the ideles that permutes the principal ideles, and the
measure on the infinite ideles is any s-finite measure.

Tate's integral of a function that factors is adapted from
`New.Exchange.baseChange_mul_lineValue_eq_coneKernel_mul` and
`New.Exchange.integral_zetaIntegrand_of_one_lt` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of the same repository and commit, where `F`
is the theta value of a plane datum along an isotropic line and `ω` is `ν_E |·|^x` for the base
change `ν_E` of a character of `U(1)` and real `x`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField
open scoped AdeleGaloisAction NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **Unfolding over the idele classes.** Let `μ` be a Haar measure on the ideles of `K`, let `j`
be an automorphism of the ideles with `j(x)` principal exactly when `x` is principal, and let `ν`,
`ρ` be s-finite measures on the infinite and finite ideles such that `a ↦ (j(a)_∞, j(a)_f)` carries
`μ` to `ν × ρ`. Let `Z` be integrable on `Y₁ × Y₂ × K_∞ˣ` and `ζ`
integrable for `ρ`, and let `c` be an idele. Then
`Θ(a, y₁, y₂) = ∑_{ξ ∈ Kˣ} Z(y₁, y₂, (ξ j(a) c)_∞) ζ((ξ j(a) c)_f)` is integrable over the idele
classes times `Y₁ × Y₂`, for the measure `Γ.cutoffMeasure μ` of the principal ideles `Γ`, and its
integral is `(∫ Z) (∫ ζ dρ)`. -/
theorem integral_cutoffMeasure_tsum_unitEmbedding_mul {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure] {ν : Measure (InfiniteAdeleRing K)ˣ}
    [SFinite ν] {ρ : Measure 𝔸ᶠ[K]ˣ} [SFinite ρ]
    (j : IdeleGroup (𝓞 K) K ≃* IdeleGroup (𝓞 K) K)
    (hj : ∀ x, j x ∈ IdeleGroup.principalSubgroup (𝓞 K) K ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 K) K)
    (hρ : MeasurePreserving
      (fun a ↦ ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K] (j a)) μ (ν.prod ρ))
    {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ : Measure Y₁}
    {m₂ : Measure Y₂} [SFinite m₁] [SFinite m₂] {Z : Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ → 𝕜}
    {ζ : 𝔸ᶠ[K]ˣ → 𝕜} (hZ : Integrable Z (m₁.prod (m₂.prod ν))) (hζ : Integrable ζ ρ)
    (c : IdeleGroup (𝓞 K) K) :
    Integrable (fun p : (IdeleGroup (𝓞 K) K × Y₁) × Y₂ ↦ ∑' ξ : Kˣ,
        Z (p.1.2, p.2, (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
          (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j p.1.1 * c)).1) *
        ζ (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
          (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j p.1.1 * c)).2)
        ((((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure μ).prod m₁).prod m₂) ∧
      ∫ p : (IdeleGroup (𝓞 K) K × Y₁) × Y₂, ∑' ξ : Kˣ,
          Z (p.1.2, p.2, (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
            (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j p.1.1 * c)).1) *
          ζ (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
            (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j p.1.1 * c)).2
          ∂(((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure μ).prod m₁).prod m₂ =
        (∫ q, Z q ∂m₁.prod (m₂.prod ν)) * ∫ a, ζ a ∂ρ := by
  set Γ := IdeleGroup.principalSubgroup (𝓞 K) K
  set P := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
  -- Translate by `j⁻¹(c)` and split: `g ↦ (j(g) c)_∞, (j(g) c)_f` carries `μ` to `ν × ρ`.
  let ψ (g : IdeleGroup (𝓞 K) K) := P (j g * c)
  have hψ : MeasurePreserving ψ μ (ν.prod ρ) := by
    convert hρ.comp (measurePreserving_mul_right μ (j.symm c)) using 1
    funext g
    simp only [ψ, Function.comp_apply, map_mul, MulEquiv.apply_symm_apply]
  -- The integrand of the unfolded integral, with the parameters grouped as `(y₁, y₂)`.
  let f (q : (Y₁ × Y₂) × ((InfiniteAdeleRing K)ˣ × 𝔸ᶠ[K]ˣ)) : 𝕜 :=
    Z (q.1.1, q.1.2, q.2.1) * ζ q.2.2
  let e : (Y₁ × Y₂) × ((InfiniteAdeleRing K)ˣ × 𝔸ᶠ[K]ˣ) ≃ᵐ
      (Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ) × 𝔸ᶠ[K]ˣ :=
    MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl _))
  have he : MeasurePreserving e ((m₁.prod m₂).prod (ν.prod ρ))
      ((m₁.prod (m₂.prod ν)).prod ρ) :=
    ((measurePreserving_prodAssoc m₁ m₂ ν).prod (.id ρ)).comp
      (measurePreserving_prodAssoc (m₁.prod m₂) ν ρ).symm
  have hf : Integrable f ((m₁.prod m₂).prod (ν.prod ρ)) :=
    he.integrable_comp_of_integrable (hZ.mul_prod hζ)
  obtain ⟨h_int, h_eq⟩ := Γ.integral_cutoffMeasure_tsum_param hψ (m₁.prod m₂) hf
  -- List the principal ideles by `ξ ↦ j⁻¹(ξ)`, so that `j` sends the idele at `ξ` to `ξ`.
  let T : Γ ≃ Γ := j.toEquiv.subtypeEquiv fun x ↦ (hj x).symm
  let J : Kˣ ≃ Γ := (IdeleGroup.principalSubgroupEquiv (𝓞 K) K).toEquiv.trans T.symm
  have hJ (ξ : Kˣ) (a : IdeleGroup (𝓞 K) K) :
      j ((J ξ : IdeleGroup (𝓞 K) K) * a) * c =
        IdeleGroup.unitEmbedding (𝓞 K) K ξ * j a * c := by
    have h : j (J ξ) = IdeleGroup.unitEmbedding (𝓞 K) K ξ := by
      have h_val := congrArg Subtype.val
        (T.apply_symm_apply (IdeleGroup.principalSubgroupEquiv (𝓞 K) K ξ))
      -- `J ξ` is `T⁻¹(ξ)` by definition of `J`.
      rwa [Equiv.subtypeEquiv_apply, IdeleGroup.coe_principalSubgroupEquiv_apply] at h_val
    rw [map_mul, h]
  have hA := measurePreserving_prodAssoc (Γ.cutoffMeasure μ) m₁ m₂
  have h_sum : (fun p : (IdeleGroup (𝓞 K) K × Y₁) × Y₂ ↦ ∑' ξ : Kˣ,
      Z (p.1.2, p.2, (P (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j p.1.1 * c)).1) *
        ζ (P (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j p.1.1 * c)).2) =
      (fun p : IdeleGroup (𝓞 K) K × (Y₁ × Y₂) ↦ ∑' γ : Γ, f (p.2, ψ (γ * p.1))) ∘
        MeasurableEquiv.prodAssoc := by
    funext ⟨⟨a, y₁⟩, y₂⟩
    rw [Function.comp_apply, ← J.tsum_eq]
    simp only [f, ψ, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply,
      hJ]
  rw [h_sum, hA.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine ⟨h_int, (hA.integral_comp' fun p : IdeleGroup (𝓞 K) K × (Y₁ × Y₂) ↦
    ∑' γ : Γ, f (p.2, ψ (γ * p.1))).trans ?_⟩
  rw [h_eq, ← integral_prod_mul, ← he.integral_comp' (fun p ↦ Z p.1 * ζ p.2)]
  -- `f` is `(Z × ζ) ∘ e`: `e` only regroups the coordinates.
  rfl

/-- **Tate's integral of a function that factors.** Let `ω` be a multiplicative function on the
ideles of `K` that is `1` on the principal ideles, for instance `x ↦ χ(x) |x|^s` for a Hecke
character `χ`. Let `μ`, `j`, `ν` and `ρ` be as in `integral_cutoffMeasure_tsum_unitEmbedding_mul`,
and let `F` satisfy `F(y₁, y₂, x k) = Z(y₁, y₂, x_∞) ζ(x_f)` for a fixed idele `k` and all `x`. Let
`Z(y₁, y₂, a) ω(a)` be integrable on `Y₁ × Y₂ × K_∞ˣ` and `ζ(a) ω(a)` integrable for `ρ`, and let
`u` be an idele. Then, with `x = j(a) u`, the function
`(a, y₁, y₂) ↦ ω(x) ∑_{ξ ∈ Kˣ} F(y₁, y₂, ξ x)` is integrable over the idele classes times `Y₁ × Y₂`,
and its integral is `ω(k) (∫ Z ω) (∫ ζ ω dρ)`, which does not depend on `u`. -/
theorem integral_cutoffMeasure_mul_tsum_of_factor {𝕜 : Type*} [RCLike 𝕜]
    (ω : IdeleGroup (𝓞 K) K →* 𝕜) (hω : ∀ ξ : Kˣ, ω (IdeleGroup.unitEmbedding (𝓞 K) K ξ) = 1)
    {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure] {ν : Measure (InfiniteAdeleRing K)ˣ}
    [SFinite ν] {ρ : Measure 𝔸ᶠ[K]ˣ} [SFinite ρ]
    (j : IdeleGroup (𝓞 K) K ≃* IdeleGroup (𝓞 K) K)
    (hj : ∀ x, j x ∈ IdeleGroup.principalSubgroup (𝓞 K) K ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 K) K)
    (hρ : MeasurePreserving
      (fun a ↦ ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K] (j a)) μ (ν.prod ρ))
    {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ : Measure Y₁}
    {m₂ : Measure Y₂} [SFinite m₁] [SFinite m₂] {F : Y₁ → Y₂ → IdeleGroup (𝓞 K) K → 𝕜}
    {Z : Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ → 𝕜} {ζ : 𝔸ᶠ[K]ˣ → 𝕜} {k : IdeleGroup (𝓞 K) K}
    (hF : ∀ y₁ y₂ x, F y₁ y₂ (x * k) =
      Z (y₁, y₂, (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K] x).1) *
        ζ (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K] x).2)
    (hZ : Integrable (fun q : Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ ↦
      Z q * ω (IdeleGroup.ofInfiniteIdele (𝓞 K) K q.2.2)) (m₁.prod (m₂.prod ν)))
    (hζ : Integrable (fun a ↦ ζ a * ω (IdeleGroup.ofFiniteIdele (𝓞 K) K a)) ρ)
    (u : IdeleGroup (𝓞 K) K) :
    Integrable (fun p : (IdeleGroup (𝓞 K) K × Y₁) × Y₂ ↦ ω (j p.1.1 * u) *
        ∑' ξ : Kˣ, F p.1.2 p.2 (IdeleGroup.unitEmbedding (𝓞 K) K ξ * (j p.1.1 * u)))
        ((((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure μ).prod m₁).prod m₂) ∧
      ∫ p : (IdeleGroup (𝓞 K) K × Y₁) × Y₂, ω (j p.1.1 * u) *
          ∑' ξ : Kˣ, F p.1.2 p.2 (IdeleGroup.unitEmbedding (𝓞 K) K ξ * (j p.1.1 * u))
          ∂(((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure μ).prod m₁).prod m₂ =
        ω k * (∫ q, Z q * ω (IdeleGroup.ofInfiniteIdele (𝓞 K) K q.2.2) ∂m₁.prod (m₂.prod ν)) *
          ∫ a, ζ a * ω (IdeleGroup.ofFiniteIdele (𝓞 K) K a) ∂ρ := by
  let P := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
  -- `ω` at an idele is the product of its values at the infinite and the finite part.
  have h_split (x : IdeleGroup (𝓞 K) K) : ω x = ω (IdeleGroup.ofInfiniteIdele (𝓞 K) K (P x).1) *
      ω (IdeleGroup.ofFiniteIdele (𝓞 K) K (P x).2) := by
    obtain ⟨p, rfl⟩ := P.symm.surjective x
    have h_val := ContinuousMulEquiv.val_prodUnits_symm_apply (InfiniteAdeleRing K) 𝔸ᶠ[K] p
    rw [P.apply_symm_apply, ← map_mul]
    exact congrArg ω (Units.ext (Prod.ext (by simp [P, h_val]) (by simp [P, h_val])))
  -- One term of the sum, at `x k`, is a function of `x_∞` times a function of `x_f`.
  have h_term (y₁ : Y₁) (y₂ : Y₂) (a : IdeleGroup (𝓞 K) K) (ξ : Kˣ) :
      ω (j a * u) * F y₁ y₂ (IdeleGroup.unitEmbedding (𝓞 K) K ξ * (j a * u)) =
        ω k * (Z (y₁, y₂, (P (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j a * (u * k⁻¹))).1) *
            ω (IdeleGroup.ofInfiniteIdele (𝓞 K) K
              (P (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j a * (u * k⁻¹))).1)) *
          (ζ (P (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j a * (u * k⁻¹))).2 *
            ω (IdeleGroup.ofFiniteIdele (𝓞 K) K
              (P (IdeleGroup.unitEmbedding (𝓞 K) K ξ * j a * (u * k⁻¹))).2)) := by
    set x := IdeleGroup.unitEmbedding (𝓞 K) K ξ * j a * (u * k⁻¹) with hx
    have hxk : IdeleGroup.unitEmbedding (𝓞 K) K ξ * (j a * u) = x * k := by
      simp [hx, mul_assoc]
    have h_ω : ω (j a * u) = ω x * ω k := by
      rw [← map_mul ω x k, ← hxk, map_mul ω (IdeleGroup.unitEmbedding (𝓞 K) K ξ), hω, one_mul]
    rw [hxk, hF, h_ω, h_split x]
    ring
  obtain ⟨h_int, h_eq⟩ :=
    integral_cutoffMeasure_tsum_unitEmbedding_mul j hj hρ (hZ.const_mul (ω k)) hζ (u * k⁻¹)
  have h_sum : (fun p : (IdeleGroup (𝓞 K) K × Y₁) × Y₂ ↦ ω (j p.1.1 * u) *
      ∑' ξ : Kˣ, F p.1.2 p.2 (IdeleGroup.unitEmbedding (𝓞 K) K ξ * (j p.1.1 * u))) = _ :=
    funext fun p ↦ tsum_mul_left.symm.trans (tsum_congr (h_term p.1.2 p.2 p.1.1))
  rw [h_sum, h_eq, integral_const_mul]
  exact ⟨h_int, rfl⟩

/-- **Unfolding over the idele classes in the variable `(τ • a)⁻¹`.** Let `τ` be an automorphism
of `K` over a subfield `F`, let `μ` be a Haar measure on the ideles of `K`, and let `ν`, `ρ` be
s-finite measures on the infinite and finite ideles such that
`a ↦ ((τ • a)⁻¹_∞, (τ • a)⁻¹_f)` carries `μ` to `ν × ρ`. Let `Z` be integrable on `Y₁ × Y₂ × K_∞ˣ`
and `ζ` integrable for `ρ`, and let `c` be an idele. Then
`Θ(a, y₁, y₂) = ∑_{ξ ∈ Kˣ} Z(y₁, y₂, (ξ (τ • a)⁻¹ c)_∞) ζ((ξ (τ • a)⁻¹ c)_f)` is integrable over
the idele classes times `Y₁ × Y₂` and its integral is `(∫ Z) (∫ ζ dρ)`. For the complex
conjugation of a CM field, `(τ • a)⁻¹` is `ā⁻¹`. -/
theorem integral_cutoffMeasure_tsum_unitEmbedding_mul_smul_inv {F : Type*}
    [Field F] [Algebra F K] (τ : K ≃ₐ[F] K) {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure] {ν : Measure (InfiniteAdeleRing K)ˣ}
    [SFinite ν] {ρ : Measure 𝔸ᶠ[K]ˣ} [SFinite ρ]
    (hρ : MeasurePreserving
      (fun a : IdeleGroup (𝓞 K) K ↦
        ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K] (τ • a)⁻¹) μ (ν.prod ρ))
    {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ : Measure Y₁}
    {m₂ : Measure Y₂} [SFinite m₁] [SFinite m₂] {Z : Y₁ × Y₂ × (InfiniteAdeleRing K)ˣ → 𝕜}
    {ζ : 𝔸ᶠ[K]ˣ → 𝕜} (hZ : Integrable Z (m₁.prod (m₂.prod ν))) (hζ : Integrable ζ ρ)
    (c : IdeleGroup (𝓞 K) K) :
    Integrable (fun p : (IdeleGroup (𝓞 K) K × Y₁) × Y₂ ↦ ∑' ξ : Kˣ,
        Z (p.1.2, p.2, (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
          (IdeleGroup.unitEmbedding (𝓞 K) K ξ * (τ • p.1.1)⁻¹ * c)).1) *
        ζ (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
          (IdeleGroup.unitEmbedding (𝓞 K) K ξ * (τ • p.1.1)⁻¹ * c)).2)
        ((((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure μ).prod m₁).prod m₂) ∧
      ∫ p : (IdeleGroup (𝓞 K) K × Y₁) × Y₂, ∑' ξ : Kˣ,
          Z (p.1.2, p.2, (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
            (IdeleGroup.unitEmbedding (𝓞 K) K ξ * (τ • p.1.1)⁻¹ * c)).1) *
          ζ (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]
            (IdeleGroup.unitEmbedding (𝓞 K) K ξ * (τ • p.1.1)⁻¹ * c)).2
          ∂(((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure μ).prod m₁).prod m₂ =
        (∫ q, Z q ∂m₁.prod (m₂.prod ν)) * ∫ a, ζ a ∂ρ := by
  -- The Galois action and inversion preserve the principal ideles.
  have hj (x : IdeleGroup (𝓞 K) K) : (τ • x)⁻¹ ∈ IdeleGroup.principalSubgroup (𝓞 K) K ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 K) K := by
    rw [inv_mem_iff]
    exact ⟨fun h ↦ by simpa using smul_mem_principalSubgroup τ⁻¹ h, smul_mem_principalSubgroup τ⟩
  -- Apply the general unfolding to `j = (a ↦ (τ • a)⁻¹)`; `j a` is `(τ • a)⁻¹` by definition of
  -- `MulDistribMulAction.toMulEquiv` and `MulEquiv.inv`.
  exact integral_cutoffMeasure_tsum_unitEmbedding_mul
    ((MulDistribMulAction.toMulEquiv _ τ).trans (MulEquiv.inv _)) hj hρ hZ hζ c

end TauCeti.GlobalNumberFields
