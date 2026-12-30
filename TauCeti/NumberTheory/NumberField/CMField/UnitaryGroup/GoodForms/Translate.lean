/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GoodForms.Basic
import TauCeti.RepresentationTheory.LevelForms.GroupAlgebra
import TauCeti.RepresentationTheory.Subrepresentation.ProjectedTranslate
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Passage to good forms by the scaled good projection

Let `V` be a framed hermitian space over a CM field `E`, let `w` be a finite family of finite
places of `E` at which reduction is surjective onto `G = ∏ᵢ GL_n(k_{wᵢ})`, and let `e₀ ∈ ℂ[G]`
be the good idempotent (`TauCeti.SecondMoment.goodIdempotent`). For each `s ∈ G`, the
*good-projected translate* sends a form `F` of principal level to `|G| · e₀ (s · F)` in the
subspace `V.goodForms` of good forms.

This file defines `TauCeti.FramedHermitianSpace.goodProjTranslate`, proves its characteristic
identities (evaluation, equivariance from `s = 1`, and surjectivity onto the good forms for every
`s`), gives the finite-sum value formula for any lift intertwining `principalRep` with right
translations, and shows that when every extension field `K i` is algebraically closed and the
translation representatives are integral at the primes induced by a `p`-adic embedding, passing to
the good-projected translate preserves gauge-based integrality
(`TauCeti.CMType.integralFormsOfLevel`).

## Main definitions

* `TauCeti.FramedHermitianSpace.goodProjTranslate`: the linear map `F ↦ |G| · e₀ (s · F)` from
  forms of principal level to good forms.

## Main results

* `TauCeti.FramedHermitianSpace.coe_goodProjTranslate_apply`: the value in `principalForms`.
* `TauCeti.FramedHermitianSpace.coe_goodProjTranslate_apply_eq_principalRep`: the translate at `s`
  is `principalRep s` applied to the translate at `1`.
* `TauCeti.FramedHermitianSpace.goodProjTranslate_surjective`: the map at any `s` is surjective
  onto the good forms.
* `TauCeti.FramedHermitianSpace.lift_goodProjTranslate_apply`: value formula for a lift
  intertwining `principalRep` with right translations.
* `TauCeti.FramedHermitianSpace.lift_goodProjTranslate_mem_integralFormsOfLevel`: passage to the
  good-projected translate preserves gauge-based integrality of a lifted form when every `K i` is
  algebraically closed.

## Attribution

Adapted from `New.Data.goodProjTranslate` in `src/New/Spanning/Unfolding/FillingAdmissible.lean`,
and `New.Data.lowerChain_goodProjTranslate_apply` and `New.Data.goodProjTranslate_mem_integralForms`
in `src/New/UpperBound/Size/ArchimedeanSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
lift is the lower chain on `Y₀`; here the framed space, places and equivariant lift are arbitrary.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing MeasureTheory NumberField Representation
open TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup TauCeti.integralAdelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

variable {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
  {w : σ → HeightOneSpectrum (𝓞 E)} (hsurj : Function.Surjective (residuePi E ι w))
  [Fintype σ] {K : σ → Type*} [∀ i, Field (K i)]
  [∀ i, Algebra (ResidueField ((w i).adicCompletionIntegers E)) (K i)] {J : Type*}

/-- For `g ∈ G = ∏ᵢ GL_n(k_{wᵢ})`, the **good-projected translate** on forms of principal level:
translate by `g`, apply the good idempotent `e₀`, and scale by `|G|` so that when every `K i` is
algebraically closed the coefficients in the group algebra are algebraic integers. -/
def goodProjTranslate (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ)
    (g : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) :
    V.principalForms μ e w →ₗ[ℂ] V.goodForms μ e hsurj T π M :=
  (LinearEquiv.ofEq _ _
      (by rw [IntertwiningMap.range_toSubmodule, V.goodForms_def]; rfl)).toLinearMap.comp
    ((IntertwiningMap.centralAlgebraMul (principalRep V μ e hsurj)
        (Submonoid.mem_center_iff.mpr
          (Subalgebra.mem_center_iff.mp
            (SecondMoment.goodIdempotent_mem_center T ι π M)))).normalizedProjectedTranslate
      LinearMap.id
      (Nat.card (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) : ℂ) g)

/-- In `principalForms`, `goodProjTranslate g F` is `|G| • e₀ (g · F)`. -/
@[simp]
theorem coe_goodProjTranslate_apply (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ)
    (g : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
    (F : V.principalForms μ e w) :
    (V.goodProjTranslate μ e hsurj T π M g F : V.principalForms μ e w) =
      (Nat.card (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) : ℂ) •
        (principalRep V μ e hsurj).asAlgebraHom (SecondMoment.goodIdempotent T ι π M)
          (principalRep V μ e hsurj g F) := by
  dsimp only [goodProjTranslate]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply]
  exact ((IntertwiningMap.centralAlgebraMul (principalRep V μ e hsurj)
      (SecondMoment.goodIdempotent_mem_center T ι π M)).coe_normalizedProjectedTranslate_apply
    LinearMap.id
    (Nat.card (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) : ℂ) g F).trans
    (congrArg _ <| (IntertwiningMap.centralAlgebraMul_apply (principalRep V μ e hsurj)
      (SecondMoment.goodIdempotent_mem_center T ι π M) _).trans (by rw [LinearMap.id_apply]))

/-- Because the good idempotent is central, the good-projected translate at `g` is `principalRep g`
applied to the good-projected translate at `1`. -/
theorem coe_goodProjTranslate_apply_eq_principalRep (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ)
    (g : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
    (F : V.principalForms μ e w) :
    (V.goodProjTranslate μ e hsurj T π M g F : V.principalForms μ e w) =
      principalRep V μ e hsurj g (V.goodProjTranslate μ e hsurj T π M 1 F) := by
  dsimp only [goodProjTranslate]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply]
  let e₀ := IntertwiningMap.centralAlgebraMul (principalRep V μ e hsurj)
    (SecondMoment.goodIdempotent_mem_center T ι π M)
  have h := LinearMap.congr_fun (e₀.normalizedProjectedTranslate_mul LinearMap.id
    (Nat.card (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) : ℂ) g 1) F
  rw [mul_one, LinearMap.comp_apply] at h
  exact (Subrepresentation.toRepresentation_apply_coe.mp h.symm).symm

/-- `goodProjTranslate` at any `g` is surjective onto the good forms, with no idempotence or
character-injectivity hypothesis. -/
theorem goodProjTranslate_surjective {T : ∀ i, MulChar (K i) ℂ} {π : σ → J} {M : ℕ}
    (g : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) :
    Function.Surjective (V.goodProjTranslate μ e hsurj T π M g) := by
  let G := ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))
  have : Finite G := Pi.finite
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  intro y
  have hy : (y : V.principalForms μ e w) ∈ LinearMap.range
      ((principalRep V μ e hsurj).asAlgebraHom (SecondMoment.goodIdempotent T ι π M)) := by
    rw [← V.goodForms_def hsurj T π M]; exact y.property
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
  have hg : principalRep V μ e hsurj g (principalRep V μ e hsurj g⁻¹ x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  refine ⟨(Nat.card G : ℂ)⁻¹ • principalRep V μ e hsurj g⁻¹ x, Subtype.ext ?_⟩
  rw [coe_goodProjTranslate_apply, map_smul, map_smul, hg, hx, smul_smul,
    mul_inv_cancel₀ hcard, one_smul]

/-- **Value formula for a lift on a good-projected translate.** If a linear map `lift` intertwines
`principalRep` with right translation by `γ`, then its value on `goodProjTranslate g z` is the
sum over `t ∈ G` of `|G| · e₀(t)` times `lift z (x * γ (t * g))`. -/
theorem lift_goodProjTranslate_apply {G' W : Type*} [Mul G'] [AddCommMonoid W] [Module ℂ W]
    (T : ∀ i, MulChar (K i) ℂ) (π : σ → J) (M : ℕ)
    (lift : V.principalForms μ e w →ₗ[ℂ] G' → W)
    {γ : (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) → G'}
    (g : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))
    (z : V.principalForms μ e w)
    (hlift : ∀ t x, lift (principalRep V μ e hsurj t z) x = lift z (x * γ t)) (x : G') :
    letI : Fintype (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) :=
      Fintype.ofFinite _
    lift (V.goodProjTranslate μ e hsurj T π M g z).val x =
      ∑ t, ((Nat.card (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) : ℂ) *
        (SecondMoment.goodIdempotent T ι π M).coeff t) • lift z (x * γ (t * g)) := by
  let : Fintype (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) :=
    Fintype.ofFinite _
  rw [coe_goodProjTranslate_apply, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul ℂ]
  exact (principalRep V μ e hsurj).lift_card_nsmul_asAlgebraHom_apply lift
    (SecondMoment.goodIdempotent T ι π M) g z hlift x

/-- **Passage to the good-projected translate keeps gauge-based integrality.** When every `K i`
is algebraically closed, for a lift into algebraic modular forms on the standard definite space
that intertwines `principalRep` with right translations by elements integral at the primes induced
by `j ∘ conj ∘ Φ`, if `lift z` is integral at `j` then so is `lift (goodProjTranslate g z)`. -/
theorem lift_goodProjTranslate_mem_integralFormsOfLevel [DecidableEq (InfinitePlace E)]
    (Φ : CMType E) {n : ℕ} (μ' : InfinitePlace E → YoungDiagram) (e' : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ' τ))]
    {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : L →* ℂ}
    [∀ i, IsAlgClosed (K i)] {T : ∀ i, MulChar (K i) ℂ} {π : σ → J} {M : ℕ}
    (lift : V.principalForms μ e w →ₗ[ℂ]
      (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        (Φ.schurWeightRep n μ' e') L χ)
    {γ : (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) →
      finiteAdelicUnitaryGroup E (Fin n)}
    (hγ : ∀ t, γ t ∈ integralOn E (Fin n) (Set.range fun τ : InfinitePlace E ↦
      RingHom.padicPrime (j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) p))
    {z : V.principalForms μ e w}
    (hlift : ∀ t x, (lift (principalRep V μ e hsurj t z)).val.val x = (lift z).val.val (x * γ t))
    (hz : lift z ∈ Φ.integralFormsOfLevel μ' e' p j L χ)
    (g : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) :
    lift (V.goodProjTranslate μ e hsurj T π M g z).val ∈ Φ.integralFormsOfLevel μ' e' p j L χ := by
  let : Fintype (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) := Fintype.ofFinite _
  -- A form of a level is integral iff its coinduced function is integral at the base point `1`.
  have mem_iff : ∀ ψ : (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
      (Φ.schurWeightRep n μ' e') L χ,
      ψ ∈ Φ.integralFormsOfLevel μ' e' p j L χ ↔ ψ.val ∈ Φ.integralFormsAt μ' e' p j 1 :=
    fun ψ => by
      rw [CMType.mem_integralFormsOfLevel, CMType.mem_integralFormsAt]; simp only [mul_one]
  rw [mem_iff] at hz ⊢
  -- The translate's value is a finite integral-scalar combination of right translates of `lift z`.
  have hval : (lift (V.goodProjTranslate μ e hsurj T π M g z).val).val =
      ∑ t, ((Nat.card (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) : ℂ) *
          (SecondMoment.goodIdempotent T ι π M).coeff t) •
        coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
          ((FramedHermitianSpace.standard E (Fin n)).coefficientRep (Φ.schurWeightRep n μ' e'))
          (γ (t * g)) (lift z).val := by
    refine Subtype.ext (funext fun x => ?_)
    have h := V.lift_goodProjTranslate_apply μ e hsurj T π M
      (((Submodule.subtype _).comp (Submodule.subtype _)).comp lift) g z hlift x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      coe_coind_apply]
  -- Each summand is an integral scalar times an integral translate of `lift z`.
  rw [hval]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _
    ⟨(Nat.card (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) : ℂ) *
        (SecondMoment.goodIdempotent T ι π M).coeff t,
      j.mem_integralScalarSubring_of_isIntegral (fun a _ _ ↦ norm_pow a _)
        (SecondMoment.isIntegral_card_mul_goodIdempotent_coeff T ι π M t)⟩
    (Φ.coind_apply_mem_integralFormsAt_one μ' e' p j (hγ (t * g)) hz)

end TauCeti.FramedHermitianSpace
