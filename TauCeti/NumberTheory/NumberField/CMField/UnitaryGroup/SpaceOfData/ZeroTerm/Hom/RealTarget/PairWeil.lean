/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealTarget.ZeroTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Determinant
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.InfiniteLevi
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Conductor
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Twist

/-!
# Real points of the target group under the real target zero term

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `V` over `V₀` along `p`
and `T` a framed hermitian space of dimension `|m|`. A real point `g` of `U(V)` that maps the
archimedean frame `x⁻¹ k` of `D` to `x⁻¹ k a`, for some `a ∈ GL_p(E_∞)`, stabilises the span of
the adelic frame `k`, and acts on the core modulo `k` by a real point `h` of `U(V₀)`
(`TauCeti.IsotropicSplitting.ofInfinite_smul_kVec_and_exists_smul_coreVec_of_mul_k`).

For `|m|` even the real target zero term `Z_∞` of `D` on `Hom(T, V)`
(`TauCeti.IsotropicSplitting.realTargetZeroTerm`) then intertwines the real Weil actions of `g`
and `h` with the weight `γ_w = |m|/2 − κ_w` (`TauCeti.realPairWeil`):
`Z_∞(ω^γ_∞(1, g) v) = ∏_w (Φ_w(d_w) / |Φ_w(d_w)|)^{−2κ_w} · |d|^{|m|/2} · ω^γ_∞(1, h) Z_∞(v)`,
with `d = det a` and `|d|` its idele norm. The case `γ = |m|/2` is the law of the zero term under
the stabiliser of the span of `k`
(`TauCeti.IsotropicSplitting.zeroTerm_homTarget_pairWeilRep_of_smul_kVec`)
for the characters `(υ_1^{|m|/2}, υ_1^{|p|})`, whose scalar is `|d|^{|m|/2}` because
`(υ_1^{|m|/2})_{|m|}` is trivial; it passes to the real zero term by
`TauCeti.IsotropicSplitting.IsAdapted.realZeroTerm_apply_eq_smul`. Other weights multiply the two
sides by `∏_w det(Φ_w g_w)^{−κ_w}` and `∏_w det(Φ_w h_w)^{−κ_w}`, whose ratio is the phase above
since `det g = (d / conj d) det h`.

## Main results

* `TauCeti.IsotropicSplitting.realTargetZeroTerm_realPairWeil_of_smul_kVec`: the law of the real
  target zero term under a real point `g` stabilising the span of `k` and acting on the core
  modulo `k` by a real point `h`, at the weight `|m|/2`.
* `TauCeti.IsotropicSplitting.exists_realTargetZeroTerm_realPairWeil`: the law at the weight
  `|m|/2 − κ`, for a real point `g` acting on `x⁻¹ k`.

## References

Ported from `New.Exchange.exists_realTargetZeroTerm_realPairWeil` in
`grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). The source treats a line (`p = Unit`, `a` a vector of
scalars); here `p` is any finite type and `d = det a`.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ m p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype m] [DecidableEq m] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {t : m → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D)
  (T : FramedHermitianSpace E t)
  (μ : Measure (((p × m → InfiniteAdeleRing E) × (p × m → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (p × m)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s t) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (T.hom V).rationalVectors θ)
  (h_ne : θ ≠ 0)
  {θ₀ : W.spaceOfData (pairSigns s₀ t) →L[ℂ] ℂ}
  {ν₀ : Measure (((n₀ × m → InfiniteAdeleRing E) × (n₀ × m → 𝔸ᶠ[E])) ⧸
    (T.hom V₀).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (T.hom V₀).rationalVectors ν₀ θ₀)

/-- **The real target zero term at the weight `|m|/2`.** Let `|m|` be even, and let real points
`g` of `U(V)` and `h` of `U(V₀)` be such that `(g, 1)` maps the adelic frame `k` of `D` to
`k (a, 1)`, with `a ∈ GL_p(E_∞)`, and acts on the core modulo `k` by `(h, 1)`. Then for the weight
`|m|/2` on `U(V)`, `U(V₀)` and `0` on `U(T)`, `Z_∞(ω_∞(1, g) v) = |d|^{|m|/2} · ω_∞(1, h) Z_∞(v)`,
where `Z_∞` is the real target zero term and `d` is the idele `(det a, 1)`. -/
theorem realTargetZeroTerm_realPairWeil_of_smul_kVec (hm : Even (Fintype.card m))
    {g : infiniteAdelicUnitaryGroup E s} {h : infiniteAdelicUnitaryGroup E s₀}
    {a : GL p (InfiniteAdeleRing E)}
    (hk : ∀ v, adelicUnitaryGroup.ofInfinite E s g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a : Matrix p p (InfiniteAdeleRing E)),
        ((1 : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E])) v))
    (hcore : ∀ w, ∃ b, adelicUnitaryGroup.ofInfinite E s g • D.coreVec w =
      D.coreVec (adelicUnitaryGroup.ofInfinite E s₀ h • w) + D.kVec b)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s t))) :
    realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ (realPairWeil Φ t s
        (fun _ ↦ (Fintype.card m / 2 : ℕ)) 0 (1, g) v) =
      (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a)) :
          NNReal) : ℝ) : ℂ) ^ Fintype.card m •
        realPairWeil Φ t s₀ (fun _ ↦ (Fintype.card m / 2 : ℕ)) 0 (1, h)
          (realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ v) := by
  set k := Fintype.card m / 2
  -- The weight-`k` characters of the pair: `υ_1^k` on `U(V)`, and `υ_1^{|p|}` or `1` on `U(T)`.
  have hυ (l : ℕ) (u : normOneIdeles (maximalRealSubfield E) E)
      (hu : IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1) :=
    W.isSplitting.coe_normOneAutomorphicRestriction_pow_apply_of_mem_integralUnits l u
      (hu ▸ one_mem _)
  -- `(υ_1^k)_{|m|}` is trivial, so the law of the zero term under the stabiliser of the span of
  -- `k` has the scalar `|d|^{|m|/2}`.
  have htwist := ofNormOneHom_mul_normOneAutomorphicRestriction_pow_div_two_mul_inv_pow_eq_ite
    W.isSplitting.apply_conj 1 (Fintype.card m)
  simp only [hm, ↓reduceIte, one_mul, map_one] at htwist
  rw [realPairWeil_one_mk_eq Φ t s _ 0 (fun _ ↦ (Fintype.card p : ℤ)), realTargetZeroTerm_def,
    ← (isAdapted_homTarget D T hD).realZeroTerm_def W h₄ h₇ μ hθ h_ne hθ₀]
  refine (isAdapted_homTarget D T hD).realZeroTerm_apply_eq_smul W h₄ h₇ μ hθ h_ne hθ₀ _
    (P := W.pairWeilRep t s (normOneAutomorphicRestriction W.υ ^ k)
      (1 * normOneAutomorphicRestriction W.υ ^ Fintype.card p) h₄ h₇
      (adelicUnitaryGroup.ofInfinite E t 1, adelicUnitaryGroup.ofInfinite E s g))
    (Q := W.pairWeilRep t s₀ (normOneAutomorphicRestriction W.υ ^ k) 1 h₄ h₇
      (adelicUnitaryGroup.ofInfinite E t 1, adelicUnitaryGroup.ofInfinite E s₀ h))
    (fun v f ↦ W.pairWeilRep_ofInfinite_realIntegrated _ _ h₄ h₇ (hυ k)
      (fun u hu ↦ by rw [one_mul, hυ _ u hu]) 1 g v f)
    (fun v f ↦ W.pairWeilRep_ofInfinite_realIntegrated _ 1 h₄ h₇ (γ' := 0) (hυ k)
      (by simp) 1 h v f) (fun f ↦ ?_) v
  rw [map_one, zeroTerm_homTarget_pairWeilRep_of_smul_kVec D T W μ hθ h₄ h₇ hθ₀ _ 1
    (m := (a, 1)) hk hcore, htwist]
  simp

/-- **Real points under the real target zero term.** Let `|m|` be even and let the real point `g`
of `U(V)` map the archimedean frame `x⁻¹ k` of `D` to `x⁻¹ k a`, with `a ∈ GL_p(E_∞)`. Then there
is a real point `h` of `U(V₀)` such that for the weight `γ_w = |m|/2 − κ_w` and every Fock vector
`v`, `Z_∞(ω^γ_∞(1, g) v) = ∏_w (Φ_w(d_w) / |Φ_w(d_w)|)^{−2κ_w} · |d|^{|m|/2} · ω^γ_∞(1, h) Z_∞(v)`,
where `Z_∞` is the real target zero term, `ω^γ_∞` is the real Weil action with weight `γ` on `U(V)`
(and `U(V₀)`) and `0` on `U(T)`, `d = det a` and `|d|` is the norm of the idele `(d, 1)`. -/
theorem exists_realTargetZeroTerm_realPairWeil (hm : Even (Fintype.card m))
    (κ : InfinitePlace E → ℤ) {g : infiniteAdelicUnitaryGroup E s} {a : GL p (InfiniteAdeleRing E)}
    (hg : ((g : GL n (InfiniteAdeleRing E)) : Matrix n n (InfiniteAdeleRing E)) *
      D.infiniteSplitting.k = D.infiniteSplitting.k * (a : Matrix p p (InfiniteAdeleRing E))) :
    ∃ h : infiniteAdelicUnitaryGroup E s₀, ∀ v,
      realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀
          (realPairWeil Φ t s (fun w ↦ (Fintype.card m / 2 : ℕ) - κ w) 0 (1, g) v) =
        ((∏ w, (Φ.completionEmbedding w ((GeneralLinearGroup.det a).val w) /
            ‖Φ.completionEmbedding w ((GeneralLinearGroup.det a).val w)‖) ^ (-2 * κ w)) *
          (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a)) :
            NNReal) : ℝ) : ℂ) ^ Fintype.card m) •
          realPairWeil Φ t s₀ (fun w ↦ (Fintype.card m / 2 : ℕ) - κ w) 0 (1, h)
            (realTargetZeroTerm W h₄ h₇ hD T μ hθ h_ne hθ₀ v) := by
  obtain ⟨hk, h, hcore⟩ := D.ofInfinite_smul_kVec_and_exists_smul_coreVec_of_mul_k hg
  -- Other weights: the ratio of `∏_w det(Φ_w g_w)^{−κ_w}` and `∏_w det(Φ_w h_w)^{−κ_w}`, from
  -- `det g = (d / conj d) det h`.
  have hdet := D.det_eq_of_smul_kVec (a := (a, 1)) hk hcore
  rw [show GeneralLinearGroup.det (1 : GL p 𝔸ᶠ[E]) = 1 from map_one _, map_one, mul_one] at hdet
  have hphase := Φ.coe_normOneWeightCharacter_det_ofInfinite (-κ) g
  -- The weight character of `−κ` at `d / conj d` is the phase.
  have hP : (∏ w, Φ.completionEmbedding w (w.ideleInfiniteCoord (ideleDivConj
      (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a))).val : w.Completion) ^
        (-κ) w) = ∏ w, (Φ.completionEmbedding w ((GeneralLinearGroup.det a).val w) /
          ‖Φ.completionEmbedding w ((GeneralLinearGroup.det a).val w)‖) ^ (-2 * κ w) :=
    Finset.prod_congr rfl fun w _ ↦ by
      rw [Φ.completionEmbedding_ideleInfiniteCoord_ideleDivConj, Pi.neg_apply,
        show -2 * κ w = 2 * -κ w by ring, _root_.zpow_mul, zpow_ofNat,
        InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele]
  rw [hdet, map_mul, Circle.coe_mul, Φ.coe_normOneWeightCharacter_det_ofInfinite,
    Φ.coe_normOneWeightCharacter_apply, hP] at hphase
  refine ⟨h, fun v ↦ ?_⟩
  have hγ : (fun w ↦ ((Fintype.card m / 2 : ℕ) : ℤ) - κ w) =
      (fun _ ↦ ((Fintype.card m / 2 : ℕ) : ℤ)) + -κ := funext fun w ↦ by simp [sub_eq_add_neg]
  rw [hγ, realPairWeil_add_left, _root_.smul_apply, map_smul,
    realTargetZeroTerm_realPairWeil_of_smul_kVec W h₄ h₇ hD T μ hθ h_ne hθ₀ hm hk hcore,
    realPairWeil_add_left, _root_.smul_apply, smul_smul, smul_smul]
  congr 1
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply,
    coe_fockUnitaryAt] at hphase ⊢
  rw [← hphase]
  ring

end IsotropicSplitting

end TauCeti
