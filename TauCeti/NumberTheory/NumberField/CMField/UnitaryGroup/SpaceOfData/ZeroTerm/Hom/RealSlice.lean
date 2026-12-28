/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# Real points of the target group on the real slices of spaces of maps

Let `A` be a base-adapted splitting of a framed hermitian space `S′` over `S` along `p`, and `T′` a
framed hermitian space of signature `t′` on `m′`. The point `1` is adapted to the splitting of
`Hom(S′, T′)` over `Hom(S, T′)` induced by `A`
(`TauCeti.IsotropicSplitting.isAdapted_homSource`), so its slices have a real mixed model
(`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`), whose value `v[Y]` at a real `m′ × p`
matrix `Y` is the **real slice** of a Fock vector `v` at `Y`.

A real point `h` of `U(T′)` acts on both spaces of maps through the real Weil action
`ω^γ_∞(1, h)` with weight `γ` on `U(T′)` (`TauCeti.realPairWeil`). The real slices transform as
`(ω^{γ + |p|}_∞(1, h) v)[Y] = ω^γ_∞(1, h) (v[h⁻¹ Y])`. This is the real part of the law of the
matrix slices under the target group (`TauCeti.IsotropicSplitting.homSlice_pairWeilRep_one_left`):
the slices of a real insertion `v ⊗ f` are the real slices of `v` tensored with a finite part
(`TauCeti.IsotropicSplitting.IsBaseAdapted.homSlice_realIntegrated`), real points act on `v`
alone (`TauCeti.WeilData.pairWeilRep_ofInfinite_realIntegrated`), and the restriction `υ_1` of
the splitting character to the norm-one ideles has weight `1`.

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.mixedModel_homSource_slice_realPairWeil`:
  `(ω^{γ + |p|}_∞(1, h) v)[Y] = ω^γ_∞(1, h) (v[h⁻¹ Y])` for real points `h` of `U(T′)`.

## References

Ported from `New.Exchange.realSlice_realPairWeil` and `New.Exchange.realPairWeil_target_eq_smul`
in `grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC). The source treats a line (`p = Unit`) and slices of the canonical
theta functionals; here `p` is any finite type and the slices are those of any functional `θ`
invariant under the rational vectors of `Hom(S′, T′)` and any theta functional `θ₁` of
`Hom(S, T′)`, nonzero at `0`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m'] [DecidableEq m'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T' : FramedHermitianSpace E t'}
  {A : IsotropicSplitting S'.gram S.gram p} (hA : IsBaseAdapted S' S A)
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) [DecidableEq (InfinitePlace E)]
  {μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range)} [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsFiniteMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  (hT0 : (A.homSource T').slice W μ θ θ₁ 0 ≠ 0)

/-- **Real points of the target group on real slices.** Let `A` be a base-adapted splitting of
`S′` over `S` along `p`, and let the slices of the induced splitting of `Hom(S′, T′)` be nonzero
at `0`, for a functional `θ` invariant under the rational vectors of `Hom(S′, T′)` and a theta
functional `θ₁` of `Hom(S, T′)`; these slices have the mixed law
(`TauCeti.IsotropicSplitting.isMixedLaw_slice`). Let `v[Y]` be the value at the real coordinates
of a real `m′ × p` matrix `Y` in the real mixed model of these slices. Then for every weight `γ`
and every real point `h` of `U(T′)`, `(ω^{γ + |p|}_∞(1, h) v)[Y] = ω^γ_∞(1, h) (v[h⁻¹ Y])`, where
`ω^γ_∞` is the real Weil action with weight `γ` on `U(T′)` and `0` on the source group. -/
theorem IsBaseAdapted.mixedModel_homSource_slice_realPairWeil (γ : InfinitePlace E → ℤ)
    (h : infiniteAdelicUnitaryGroup E t') (Y : Matrix m' p (InfiniteAdeleRing E))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    ((isAdapted_homSource A T' hA).mixedModel W h₄ h₇
        ((A.homSource T').isMixedLaw_slice W μ hθ hθ₁) hT0).slice (W.realCoord.symm (vec Yᵀ))
        (realPairWeil Φ s' t' (γ + fun _ ↦ (Fintype.card p : ℤ)) 0 (1, h) v) =
      realPairWeil Φ s t' γ 0 (1, h)
        (((isAdapted_homSource A T' hA).mixedModel W h₄ h₇
          ((A.homSource T').isMixedLaw_slice W μ hθ hθ₁) hT0).slice
          (W.realCoord.symm (vec ((((h : GL m' (InfiniteAdeleRing E))⁻¹ : GL m' _) :
            Matrix m' m' _) * Y)ᵀ)) v) := by
  have hT := (A.homSource T').isMixedLaw_slice W μ hθ hθ₁
  set M := (isAdapted_homSource A T' hA).mixedModel W h₄ h₇ hT hT0
  set Y' := (((h : GL m' (InfiniteAdeleRing E))⁻¹ : GL m' _) : Matrix m' m' _) * Y
  -- The matrix slices at real points `(Z, 0)` of `u ⊗ vac`.
  have key Z u : A.homSlice T' W μ θ θ₁ (Z, 0) (W.realIntegrated _ u (W.dataVacuum _)) =
      W.realIntegrated _ (M.slice (W.realCoord.symm (vec Zᵀ)) u)
        ((A.homSource T').slice W μ θ θ₁ 0 (W.projReal _ (W.dataVacuum _))) := by
    rw [hA.homSlice_realIntegrated W μ h₄ h₇ hT hT0, homSlice_eq_slice_adelicMulVec,
      adelicUncurry_apply, adelicUncurry_apply]
    simp only [transpose_zero, vec_zero, Prod.mk_zero_zero, map_zero, M]
  have ha (u : normOneIdeles (maximalRealSubfield E) E)
      (hu : IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1) :=
    W.isSplitting.coe_normOneAutomorphicRestriction_pow_apply_of_mem_integralUnits
      (Fintype.card p) u (hu ▸ one_mem _)
  -- The law of the matrix slices under the target group, at the real point `h`.
  have hLevi (F : W.spaceOfData (pairSigns t' s')) :
      A.homSlice T' W μ θ θ₁ (Y, 0) (W.pairWeilRep s' t'
          (normOneAutomorphicRestriction W.υ ^ Fintype.card p) 1 h₄ h₇
          (1, adelicUnitaryGroup.ofInfinite E t' h) F) =
        W.pairWeilRep s t' 1 1 h₄ h₇ (1, adelicUnitaryGroup.ofInfinite E t' h)
          (A.homSlice T' W μ θ θ₁ (Y', 0) F) := by
    have h' := A.homSlice_pairWeilRep_one_left T' W μ hθ h₄ h₇ hθ₁
      (normOneAutomorphicRestriction W.υ ^ Fintype.card p) 1
      (adelicUnitaryGroup.ofInfinite E t' h) (Y, 0) F
    simpa only [div_self', adelicUnitaryGroup.coe_ofInfinite, Matrix.mul_zero, Y'] using h'
  -- Real points act on the Fock factor alone.
  have hω₁ := W.pairWeilRep_ofInfinite_realIntegrated _ 1 h₄ h₇ (γ' := 0) ha (by simp) 1 h v
    (W.dataVacuum _)
  have hω₂ := W.pairWeilRep_ofInfinite_realIntegrated 1 1 h₄ h₇ (γ := 0) (γ' := 0)
    (by simp) (by simp) 1 h (M.slice (W.realCoord.symm (vec Y'ᵀ)) v)
    ((A.homSource T').slice W μ θ θ₁ 0 (W.projReal _ (W.dataVacuum _)))
  rw [map_one] at hω₁ hω₂
  -- The case of the weights `|p|` and `0`, by the uniqueness of the real part of `u ⊗ c₀`.
  have hcore : M.slice (W.realCoord.symm (vec Yᵀ))
      (realPairWeil Φ s' t' (fun _ ↦ (Fintype.card p : ℤ)) 0 (1, h) v) =
        realPairWeil Φ s t' 0 0 (1, h) (M.slice (W.realCoord.symm (vec Y'ᵀ)) v) := by
    refine (isAdapted_homSource A T' hA).eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄
      h₇ hT hT0 ?_
    rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, ← key, ← hω₁, hLevi,
      key, hω₂]
  -- Other weights multiply both sides by `∏_w det(Φ_w h_w)^{γ_w}`.
  have h0 := realPairWeil_add_left Φ s t' (γ := 0) (γ' := 0) γ 1 h
  rw [zero_add] at h0
  rw [add_comm γ, realPairWeil_add_left, _root_.smul_apply, map_smul, hcore, h0, _root_.smul_apply]

end IsotropicSplitting

end TauCeti
