/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.MovedFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SplitTame
import TauCeti.MeasureTheory.Group.OrbitCutoff.Conj
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Landherr

/-!
# Changing the spaces of the pair within their signs

Let `X, X₁` be hermitian spaces with adelic frames of signs `s` and `V, V₁` of signs `t` over a CM
field `E` (`TauCeti.FramedHermitianSpace`). If `k ∈ G(s)` carries the rational vectors `Λ_X` into
`Λ_{X₁}` and `k′ ∈ G(t)` carries `Λ_V` into `Λ_{V₁}`, then `(k, k′)`, acting by `Y ↦ k′ Y k⁻¹`,
carries the rational maps `Λ_{Hom(X, V)}` into `Λ_{Hom(X₁, V₁)}`
(`TauCeti.FramedHermitianSpace.mapsTo_onHom_smul_rationalVectors_hom`). So theta functionals of
`Hom(X₁, V₁)` composed with `ω(k, k′)` are theta functionals of `Hom(X, V)`, and translation by
`k′` identifies `[U(V)]` with `[U(V₁)]`: the theta integral of the pair `(X₁, V₁)` at `g` is a
number of modulus one times that of `(X, V)` at `k⁻¹ g`. By Landherr's theorem such `k`, `k′`
exist whenever the signs agree, which gives the change of spaces for the large theta integral
`TauCeti.WeilData.thetaLarge`.

When `X₁`, `V₁` are `X`, `V` with frames moved by the adelic groups, this is
`TauCeti.WeilData.exists_norm_eq_one_thetaIntegral_smul`; here the hermitian forms may differ as
well, and only the inclusions of rational vectors are used.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_apply_dataWeilRep_onHom`: `θ₁(ω(k, k′) f) = c₀ θ(f)` with
  `‖c₀‖ = 1`, for theta functionals `θ` of `Hom(X, V)` and `θ₁` of `Hom(X₁, V₁)`.
* `TauCeti.WeilData.exists_thetaIntegral_pairThetaKernel_eq_mul_of_mapsTo`: the theta integral of
  the pair `(X₁, V₁)` at `g` is `c` times that of `(X, V)` at `k⁻¹ g`, with `‖c‖ = 1`.
* `TauCeti.WeilData.exists_thetaLarge_eq_mul_apply_mul`: changing the spaces within their signs
  moves the large theta integral by a point of `G(s)` that does not depend on the character, and
  multiplies it by a number of modulus one.
* `TauCeti.WeilData.exists_thetaLarge_congr_right`: changing only `V` multiplies the large theta
  integral by a number of modulus one.

## Attribution

Adapted from `New.Exchange.exists_circle_thetaIntegral_localDatum_eq_mul`,
`New.Exchange.exists_thetaLarge_eq_mul_thetaLarge` and `New.Exchange.mem_ratVectors_hom_move` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
spaces are moved by Landherr's theorem in the form `x_V = c⁻¹ x_{V₁} k`; here the hypotheses are
the inclusions of rational vectors, and the datum is any datum of the pair.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField ProbabilityTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

section Conj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {s : ι → ℤˣ}

/-- If `k ∈ G(s)` carries `Λ_V` into `Λ_W`, conjugation by `k` carries `Γ_V` onto `Γ_W`. -/
theorem mul_mul_inv_mem_rationalPoints_iff_of_mapsTo {V W : FramedHermitianSpace E s}
    {k : adelicUnitaryGroup E s}
    (hk : Set.MapsTo (k • ·)
      (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      W.rationalVectors.range) (g : adelicUnitaryGroup E s) :
    k * g * k⁻¹ ∈ W.rationalPoints ↔ g ∈ V.rationalPoints := by
  have hk' := mapsTo_rationalVectors_inv hk
  rw [mem_rationalPoints_iff_mapsTo_rationalVectors, mem_rationalPoints_iff_mapsTo_rationalVectors]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa only [mul_smul, inv_smul_smul] using hk' (h (hk hx))
  · simpa only [mul_smul, smul_inv_smul] using hk (h (hk' hx))

/-- If `k ∈ G(s)` carries `Λ_V` into `Λ_W`, then `Γ_V = k⁻¹ Γ_W k`. -/
theorem rationalPoints_eq_map_conj_of_mapsTo {V W : FramedHermitianSpace E s}
    {k : adelicUnitaryGroup E s}
    (hk : Set.MapsTo (k • ·)
      (V.rationalVectors.range : Set ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])))
      W.rationalVectors.range) :
    V.rationalPoints = W.rationalPoints.map (MulAut.conj k⁻¹).toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv,
    mul_mul_inv_mem_rationalPoints_iff_of_mapsTo hk]

end Conj

section Hom

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n r : Type*} [Fintype n]
  [DecidableEq n] [Fintype r] [DecidableEq r] {s : n → ℤˣ} {t : r → ℤˣ}

/-- If `x_{X₁} k x_X⁻¹ = a` and `x_{V₁} k′ x_V⁻¹ = a′` for rational `a`, `a′`, then `(k, k′)`,
acting by `Y ↦ k′ Y k⁻¹`, carries the rational vector of `B ∈ Hom(X, V)` to that of `a′ B a⁻¹`
in `Hom(X₁, V₁)`. -/
theorem onHom_smul_rationalVectors_hom_of_frame_mul {X X₁ : FramedHermitianSpace E s}
    {V V₁ : FramedHermitianSpace E t} {k : adelicUnitaryGroup E s} {a : GL n E}
    (hk₁ : X₁.frame.1 * k.val.1 * X.frame.1⁻¹ =
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a)
    (hk₂ : X₁.frame.2 * k.val.2 * X.frame.2⁻¹ = GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a)
    {k' : adelicUnitaryGroup E t} {a' : GL r E}
    (hk'₁ : V₁.frame.1 * k'.val.1 * V.frame.1⁻¹ =
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a')
    (hk'₂ : V₁.frame.2 * k'.val.2 * V.frame.2⁻¹ =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a')
    (B : Matrix r n E) :
    adelicUnitaryGroup.onHom E s t (k, k') • (X.hom V).rationalVectors (vec Bᵀ) =
      (X₁.hom V₁).rationalVectors (vec ((a' : Matrix r r E) * B * (↑a⁻¹ : Matrix n n E))ᵀ) := by
  have e₁ : k'.val.1 = V₁.frame.1⁻¹ *
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a' * V.frame.1 := by
    rw [← hk'₁]; group
  have e₂ : k'.val.2 = V₁.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a' *
      V.frame.2 := by
    rw [← hk'₂]; group
  have e₃ : k.val.1⁻¹ = X.frame.1⁻¹ *
      (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a)⁻¹ * X₁.frame.1 := by
    rw [← hk₁]; group
  have e₄ : k.val.2⁻¹ = X.frame.2⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a)⁻¹ *
      X₁.frame.2 := by
    rw [← hk₂]; group
  rw [rationalVectors_hom, rationalVectors_hom, adelicUnitaryGroup.onHom_smul_adelicUncurry]
  -- In each component, `k′ (y⁻¹ B x) k⁻¹ = y₁⁻¹ a′ y y⁻¹ B x x⁻¹ a⁻¹ x₁ = y₁⁻¹ (a′ B a⁻¹) x₁`.
  congr 1
  refine Prod.ext ?_ ?_
  · rw [e₁, e₃, ← map_inv]
    simp only [Units.val_mul, Matrix.mul_assoc, GeneralLinearGroup.val_map_apply,
      Matrix.map_mul, coe_units_inv]
    rw [mul_nonsing_inv_cancel_left _ _ (isUnits_det_units V.frame.1),
      mul_nonsing_inv_cancel_left _ _ (isUnits_det_units X.frame.1)]
  · rw [e₂, e₄, ← map_inv]
    simp only [Units.val_mul, Matrix.mul_assoc, GeneralLinearGroup.val_map_apply,
      Matrix.map_mul, coe_units_inv]
    rw [mul_nonsing_inv_cancel_left _ _ (isUnits_det_units V.frame.2),
      mul_nonsing_inv_cancel_left _ _ (isUnits_det_units X.frame.2)]

/-- **Transport of rational maps**: if `k` carries `Λ_X` into `Λ_{X₁}` and `k′` carries `Λ_V` into
`Λ_{V₁}`, then `(k, k′)`, acting by `Y ↦ k′ Y k⁻¹`, carries `Λ_{Hom(X, V)}` into
`Λ_{Hom(X₁, V₁)}`. -/
theorem mapsTo_onHom_smul_rationalVectors_hom {X X₁ : FramedHermitianSpace E s}
    {V V₁ : FramedHermitianSpace E t} {k : adelicUnitaryGroup E s}
    (hk : Set.MapsTo (k • ·)
      (X.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      X₁.rationalVectors.range)
    {k' : adelicUnitaryGroup E t}
    (hk' : Set.MapsTo (k' • ·)
      (V.rationalVectors.range : Set ((r → InfiniteAdeleRing E) × (r → 𝔸ᶠ[E])))
      V₁.rationalVectors.range) :
    Set.MapsTo (adelicUnitaryGroup.onHom E s t (k, k') • ·)
      ((X.hom V).rationalVectors.range :
        Set ((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])))
      (X₁.hom V₁).rationalVectors.range := by
  obtain ⟨a, -, ha₁, ha₂⟩ := exists_star_mul_gram_mul_eq_of_mapsTo_rationalVectors hk
  obtain ⟨a', -, ha'₁, ha'₂⟩ := exists_star_mul_gram_mul_eq_of_mapsTo_rationalVectors hk'
  rintro _ ⟨γ, rfl⟩
  -- `γ` is the vector `vec Bᵀ` of the matrix `B = (i, j) ↦ γ (i, j)`.
  exact ⟨_, (onHom_smul_rationalVectors_hom_of_frame_mul ha₁ ha₂ ha'₁ ha'₂
    (Matrix.of fun i j ↦ γ (i, j))).symm⟩

end Hom

end TauCeti.FramedHermitianSpace

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] {s : n → ℤˣ}
  {t : r → ℤˣ} {X X₁ : FramedHermitianSpace E s} {V V₁ : FramedHermitianSpace E t}
  {k : adelicUnitaryGroup E s} {k' : adelicUnitaryGroup E t}

/-- **Theta functionals of spaces of maps with the same signs**: if `k` carries `Λ_X` into
`Λ_{X₁}` and `k′` carries `Λ_V` into `Λ_{V₁}`, theta functionals `θ` of `Hom(X, V)` and `θ₁` of
`Hom(X₁, V₁)`, for right-invariant probability measures, satisfy `θ₁(ω(x ↦ k′ x k⁻¹) f) = c₀ θ(f)`
with `‖c₀‖ = 1`. -/
theorem exists_norm_eq_one_apply_dataWeilRep_onHom
    (hk : Set.MapsTo (k • ·)
      (X.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      X₁.rationalVectors.range)
    (hk' : Set.MapsTo (k' • ·)
      (V.rationalVectors.range : Set ((r → InfiniteAdeleRing E) × (r → 𝔸ᶠ[E])))
      V₁.rationalVectors.range)
    {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {ν : Measure (((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])) ⧸
      (X.hom V).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    (hθ : IsThetaFunctional (X.hom V).rationalVectors ν θ)
    {θ₁ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {ν₁ : Measure (((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])) ⧸
      (X₁.hom V₁).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional (X₁.hom V₁).rationalVectors ν₁ θ₁) :
    ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∀ f, θ₁ (W.dataWeilRep (pairSigns t s) h₄ h₇
      (adelicUnitaryGroup.onHom E s t (k, k')) f) = c₀ * θ f := by
  obtain ⟨c₀, hc₀, hθc⟩ := (hθ.isThetaFunctional_iff_exists_smul
    (W.isSelfDualLattice_rationalVectors _)).1 (W.isThetaFunctional_comp_dataWeilRep_of_mapsTo
      h₄ h₇ hθ₁ (FramedHermitianSpace.mapsTo_onHom_smul_rationalVectors_hom hk hk') ν)
  exact ⟨c₀, hc₀, fun f ↦ by simpa using DFunLike.congr_fun hθc f⟩

/-- **Change of spaces within their signs for the theta integral of the pair** (community
`New.Exchange.exists_circle_thetaIntegral_localDatum_eq_mul`): if `k` carries `Λ_X` into
`Λ_{X₁}` and `k′` carries `Λ_V` into `Λ_{V₁}`, then for the characters `α`, `β` the theta integral
over `[U(V₁)]` of the pair `(X₁, V₁)` at `g` is `c` times the theta integral over `[U(V)]` of the
pair `(X, V)` at `k⁻¹ g`, for every datum, with `‖c‖ = 1`. -/
theorem exists_thetaIntegral_pairThetaKernel_eq_mul_of_mapsTo
    (hk : Set.MapsTo (k • ·)
      (X.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      X₁.rationalVectors.range)
    (hk' : Set.MapsTo (k' • ·)
      (V.rationalVectors.range : Set ((r → InfiniteAdeleRing E) × (r → 𝔸ᶠ[E])))
      V₁.rationalVectors.range)
    {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {ν : Measure (((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])) ⧸
      (X.hom V).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    (hθ : IsThetaFunctional (X.hom V).rationalVectors ν θ)
    {θ₁ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {ν₁ : Measure (((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])) ⧸
      (X₁.hom V₁).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional (X₁.hom V₁).rationalVectors ν₁ θ₁)
    [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]
    (μ : Measure (adelicUnitaryGroup E t)) [SFinite μ] [μ.IsMulLeftInvariant]
    (α β : normOneAutomorphicCharacters E) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f g,
      (W.pairThetaKernel α β h₄ h₇ hθ₁.isLatticeInvariant).thetaIntegral
          (V₁.rationalPoints.cutoffMeasure μ) f g =
        c * (W.pairThetaKernel α β h₄ h₇ hθ.isLatticeInvariant).thetaIntegral
          (V.rationalPoints.cutoffMeasure μ) f (k⁻¹ * g) := by
  obtain ⟨c₀, hc₀, hθc⟩ := W.exists_norm_eq_one_apply_dataWeilRep_onHom h₄ h₇ hk hk' hθ hθ₁
  let χ : ℂ := (pairCharacter s t α β (k, k') : ℂ)
  refine ⟨χ * c₀, by rw [norm_mul, hc₀, mul_one]; exact norm_pairCharacter _ _ _, fun f g ↦ ?_⟩
  set Θ := W.pairThetaKernel α β h₄ h₇ hθ.isLatticeInvariant
  -- The kernel of `(X₁, V₁)` at `(g, h)` is `χ c₀` times that of `(X, V)` at `(k⁻¹ g, k′⁻¹ h)`,
  -- as `(g, h) = (k, k′) (k⁻¹ g, k′⁻¹ h)` and `ω(k, k′) = χ · ω(x ↦ k′ x k⁻¹)`.
  have h_kernel (h : adelicUnitaryGroup E t) :
      θ₁ (W.pairWeilRep s t α β h₄ h₇ (g, h) f) =
        χ * c₀ * θ (W.pairWeilRep s t α β h₄ h₇ (k⁻¹ * g, k'⁻¹ * h) f) := by
    have hp : ((g, h) : adelicUnitaryGroup E s × adelicUnitaryGroup E t) =
        (k, k') * (k⁻¹ * g, k'⁻¹ * h) := by
      simp [Prod.mk_mul_mk, mul_inv_cancel_left]
    rw [hp, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, pairWeilRep_apply, map_smul,
      hθc, smul_eq_mul, mul_assoc]
  let F : adelicUnitaryGroup E t → ℂ := fun h ↦ Θ.swap.θ (Θ.swap.ω (k'⁻¹ * h, k⁻¹ * g) f)
  -- Translation by `k′` identifies the quotients by `Γ_V = k′⁻¹ Γ_{V₁} k′` and by `Γ_{V₁}`.
  have hF : Measurable F :=
    ((Θ.swap.isAutomorphicFunction_theta_omega f (k⁻¹ * g)).continuous.comp
      (continuous_const.mul continuous_id)).measurable
  have hF_inv : ∀ γ ∈ V₁.rationalPoints, ∀ h, F (γ * h) = F h := by
    intro γ hγ h
    have hγ' : k'⁻¹ * γ * k' ∈ V.rationalPoints := by
      rw [← FramedHermitianSpace.mul_mul_inv_mem_rationalPoints_iff_of_mapsTo hk']
      simpa [mul_assoc] using hγ
    simp only [F]
    rw [show k'⁻¹ * (γ * h) = (k'⁻¹ * γ * k') * (k'⁻¹ * h) by group]
    exact Θ.swap.theta_omega_rationalPoints_mul hγ' _ _ _
  have h_id := V₁.rationalPoints.identDistrib_cutoffMeasure_map_conj k' hF hF_inv (μ := μ)
  rw [← FramedHermitianSpace.rationalPoints_eq_map_conj_of_mapsTo hk'] at h_id
  have h1 (h : adelicUnitaryGroup E t) :
      (W.pairThetaKernel α β h₄ h₇ hθ₁.isLatticeInvariant).θ
          ((W.pairThetaKernel α β h₄ h₇ hθ₁.isLatticeInvariant).ω (g, h) f) = χ * c₀ * F h := by
    simp only [pairThetaKernel_omega, pairThetaKernel_theta, h_kernel, F, Θ,
      FramedHermitianSpace.ThetaKernel.swap_omega_apply,
      FramedHermitianSpace.ThetaKernel.swap_theta]
  rw [FramedHermitianSpace.ThetaKernel.thetaIntegral_def,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_def, integral_congr_ae (.of_forall h1),
    integral_const_mul, ← h_id.integral_eq]
  congr 1
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp only [F, Θ, FramedHermitianSpace.ThetaKernel.swap_omega_apply,
    FramedHermitianSpace.ThetaKernel.swap_theta, inv_mul_cancel_left]

variable [DecidableEq (InfinitePlace E)]
variable [MeasurableSpace (adelicUnitaryGroup E t)] [BorelSpace (adelicUnitaryGroup E t)]

include h₄ h₇ in
/-- **Changing the spaces within their signs** (Determinants 3.6; community
`New.Exchange.exists_thetaLarge_eq_mul_thetaLarge`): for theta functionals `θ` of `Hom(X, V)` and
`θ₁` of `Hom(X₁, V₁)`, where `X, X₁` have the same signs and so do `V, V₁`, there is `γ ∈ G(s)`
such that for every split tame character `ν` the large theta integral for `(X₁, V₁)` at `g` is
`c` times that for `(X, V)` at `γ g`, with `‖c‖ = 1` depending on `ν` only. -/
theorem exists_thetaLarge_eq_mul_apply_mul (X X₁ : FramedHermitianSpace E s)
    (V V₁ : FramedHermitianSpace E t) {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {ν : Measure (((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])) ⧸
      (X.hom V).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    (hθ : IsThetaFunctional (X.hom V).rationalVectors ν θ)
    {θ₁ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {ν₁ : Measure (((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])) ⧸
      (X₁.hom V₁).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional (X₁.hom V₁).rationalVectors ν₁ θ₁)
    (μV : Measure (adelicUnitaryGroup E t)) [μV.IsHaarMeasure] :
    ∃ γ : adelicUnitaryGroup E s, ∀ {μ : InfinitePlace E → ℤ}
      {S : Finset (HeightOneSpectrum (𝓞 E))}
      {ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle}
      {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.IsSplitTame μ ψ ν),
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v f g,
        W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal) S.finite_toSet
            (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθ₁.isLatticeInvariant μV v f
            g =
          c * W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
            S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem)
            hθ.isLatticeInvariant μV v f (γ * g) := by
  obtain ⟨k, hk⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors h₄ h₇ X X₁
  obtain ⟨k', hk'⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors h₄ h₇ V V₁
  refine ⟨k⁻¹, fun {μ S ψ ν} h ↦ ?_⟩
  obtain ⟨c, hc, h_eq⟩ := W.exists_thetaIntegral_pairThetaKernel_eq_mul_of_mapsTo h₄ h₇ hk hk'
    hθ hθ₁ μV ((circleNormOneAutomorphicCharacter ν h.apply_principal)⁻¹ *
      normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    ((circleNormOneAutomorphicCharacter ν h.apply_principal)⁻¹ *
      normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
  exact ⟨c, hc, fun v f g ↦ by rw [thetaLarge_def, thetaLarge_def, h_eq]⟩

include h₄ h₇ in
/-- **Changing the second space within its signs**: for theta functionals `θ` of `Hom(X, V)` and
`θ₁` of `Hom(X, V₁)`, where `V, V₁` have the same signs, the large theta integral for `(X, V₁)` is
`c` times that for `(X, V)`, with `‖c‖ = 1` depending on the character only. -/
theorem exists_thetaLarge_congr_right (V₁ : FramedHermitianSpace E t)
    {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {ν₀ : Measure (((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])) ⧸
      (X.hom V).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
    (hθ : IsThetaFunctional (X.hom V).rationalVectors ν₀ θ)
    {θ₁ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    {ν₁ : Measure (((r × n → InfiniteAdeleRing E) × (r × n → 𝔸ᶠ[E])) ⧸
      (X.hom V₁).rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    (hθ₁ : IsThetaFunctional (X.hom V₁).rationalVectors ν₁ θ₁)
    (μV : Measure (adelicUnitaryGroup E t)) [μV.IsHaarMeasure] {μ : InfinitePlace E → ℤ}
    {S : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.IsSplitTame μ ψ ν) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v f,
      W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal) S.finite_toSet
          (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem) hθ₁.isLatticeInvariant μV v f =
        c • W.thetaLarge h₄ h₇ (circleNormOneAutomorphicCharacter ν h.apply_principal)
          S.finite_toSet (indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem)
          hθ.isLatticeInvariant μV v f := by
  obtain ⟨k', hk'⟩ := FramedHermitianSpace.exists_mapsTo_rationalVectors h₄ h₇ V V₁
  obtain ⟨c, hc, h_eq⟩ := W.exists_thetaIntegral_pairThetaKernel_eq_mul_of_mapsTo h₄ h₇
    (k := 1) (fun x hx ↦ by simpa using hx) hk' hθ hθ₁ μV
    ((circleNormOneAutomorphicCharacter ν h.apply_principal)⁻¹ *
      normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
    ((circleNormOneAutomorphicCharacter ν h.apply_principal)⁻¹ *
      normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
  refine ⟨c, hc, fun v f ↦ funext fun g ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, thetaLarge_def, thetaLarge_def, h_eq, inv_one, one_mul]

end TauCeti.WeilData
