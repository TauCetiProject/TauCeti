/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted
import TauCeti.Analysis.HeisenbergModel.Fock.GaussianGrowth
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteRestriction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport

/-!
# The real vacuum in a mixed model

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, let `g` be
adapted to `t ∈ GL_p(𝔸)`, and let `T_ξ : 𝒮(V) → 𝒮(V₀)`, `ξ ∈ 𝔸^p`, be a family of bounded maps
with the mixed law of `D`, for instance the slices. The real projection `pr_∞` integrates the
Heisenberg translates `ϱ(y) f` against the Gaussian `e` over the real vectors `y`. Since `g` is
adapted, the real frames of `D` seen from `g` are unitary, so this integral can be taken in the
frame coordinates `(c, b, w)`. Under the mixed law, the `b`-integral is a Gaussian Fourier integral
and the `w`-integral is the real projection of `V₀`, so the real vacuum becomes a Gaussian in the
mixed model:
`T_{(t⁻¹)* a}(ω(g) pr_∞ f) = e(a)² pr_∞(T_0(ω(g) pr_∞ f))` for real vectors `a`.

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.map_projReal_eq_integral`: the real projection in the
  coordinates of the adapted frames.
* `TauCeti.IsotropicSplitting.IsAdapted.map_apply_dataWeilRep_projReal_eq_integral`:
  `M(T_{(t⁻¹)* x}(ω(g) pr_∞ f)) = e(x)² ∫ 2^N e(c)² M(pr_∞ T_{(t⁻¹)* c}(ω(g) f)) dc`.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_projReal_of_isMixedLaw`: the real vacuum
  is a Gaussian in the mixed model.

## References

Ported from `New.Space.Splitting.IsAdapted.map_projReal_eq_integral_frameAt`,
`New.Space.Splitting.IsAdapted.map_apply_omega_projReal_eq_integral` and
`New.Space.Splitting.IsAdapted.omega_projReal_of_isMixedLaw` in
`src/Lib/Weil/MixedModel/RealTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **The real projection in the adapted frames.** Let `g` be adapted to `t` and `F` the frames
of `D` seen from `g` and scaled by `t`. For a bounded map `S` from the space of data to a Banach
space, `S(pr_∞ f) = ∫∫∫ e(c) e(b) e(w) S(ϱ(F(realVec c, realVec b, realVec w)) f) dw db dc`, for the
Gaussian `e` and the measures of the Fock models of the real coordinates. -/
theorem IsAdapted.map_projReal_eq_integral (hg : D.IsAdapted g t)
    (S : W.spaceOfData s →L[ℂ] Y) (f : W.spaceOfData s) :
    S (W.projReal s f) = ∫ c, ∫ b, ∫ w,
      (Fock.gaussian (InfinitePlace E × p) c * Fock.gaussian (InfinitePlace E × p) b *
          Fock.gaussian (InfinitePlace E × n₀) w) •
        S (W.dataHeisenbergRep s ((D.adelicFramesAt g t).adelicMulVec
          (Sum.elim (Sum.elim (W.realVec c).1 (W.realVec b).1) (W.realVec w).1,
            Sum.elim (Sum.elim (W.realVec c).2 (W.realVec b).2) (W.realVec w).2)) f)
        ∂Fock.measure (InfinitePlace E × n₀) ∂Fock.measure (InfinitePlace E × p)
        ∂Fock.measure (InfinitePlace E × p) := by
  classical
  set F := D.adelicFramesAt g t
  have hF : F.1ᴴ * F.1 = 1 := (isAdapted_iff.1 hg).conjTranspose_mul_self
  have h_card : Fintype.card n = Fintype.card ((p ⊕ p) ⊕ n₀) := by
    rw [Fintype.card_sum, Fintype.card_sum, D.card_eq]
    ring
  set G : (InfinitePlace E × ((p ⊕ p) ⊕ n₀) → ℂ) → Y :=
    fun y ↦ S (W.dataHeisenbergRep s (F.adelicMulVec (W.realVec y)) f)
  have hG : Continuous G := by fun_prop
  have hC (y) : ‖G y‖ ≤ ‖S‖ * ‖f‖ :=
    (S.le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply])
  set e₁ := Fock.blockSplitEquiv (InfinitePlace E) (Equiv.sumAssoc p p n₀).symm
  set e₂ := Fock.blockSplitEquiv (InfinitePlace E) (Equiv.refl (p ⊕ n₀))
  have h_split (c b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
      W.realVec (Fock.coordSumEquiv _ _ e₁ (c, Fock.coordSumEquiv _ _ e₂ (b, w))) =
        (Sum.elim (Sum.elim (W.realVec c).1 (W.realVec b).1) (W.realVec w).1,
          Sum.elim (Sum.elim (W.realVec c).2 (W.realVec b).2) (W.realVec w).2) := by
    rw [← adelicSplitEquiv_realVec, ← adelicSplitEquiv_realVec, adelicSplitEquiv_apply,
      adelicSplitEquiv_apply]
    ext ((i | i) | i) : 2 <;> simp
  have hmp := Φ.measurePreserving_realMatrix_mulVec hF h_card
  rw [projReal_apply, map_realIntegrated_eq_integral_realVec]
  simp_rw [ReproducingModel.vacuum_apply]
  rw [← hmp.map_eq, integral_map hmp.aemeasurable (by fun_prop)]
  simp_rw [Φ.gaussian_realMatrix_mulVec hF, realVec_realMatrix_mulVec]
  rw [Fock.integral_gaussian_smul_eq_integral_integral e₁ hG hC]
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  simp_rw [mul_comm (Fock.gaussian _ c), mul_smul]
  rw [Fock.integral_gaussian_smul_eq_integral_integral e₂ (by fun_prop)
    (C := ‖Fock.gaussian _ c‖ * (‖S‖ * ‖f‖)) fun y ↦ (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))]
  refine integral_congr_ae (.of_forall fun b ↦ integral_congr_ae (.of_forall fun w ↦ ?_))
  simp only [G, h_split, smul_smul]
  congr 1
  ring

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

/-- **The real projection under a mixed law.** Let `E` contain primitive fourth and seventh roots
of unity, let `T` obey the law of a mixed model for `D`, let `g` be adapted to `t`, and let `M` be
a bounded map from the space of data of `V₀` to a Banach space. Then
`M(T_{t⁻* x}(ω(g) pr_∞ f)) = e(x)² ∫ 2^N e(c)² M(pr_∞ T_{t⁻* c}(ω(g) f)) dc` for real vectors
`x` and `c`, the Gaussian `e` and `N` the number of real coordinates of `c`. -/
theorem IsAdapted.map_apply_dataWeilRep_projReal_eq_integral (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (x : InfinitePlace E × p → ℂ) (M : W.spaceOfData s₀ →L[ℂ] Y)
    (f : W.spaceOfData s) :
    M (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.realVec x)) (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) =
      Fock.gaussian _ x ^ 2 • ∫ c, (2 ^ Fintype.card (InfinitePlace E × p) *
        Fock.gaussian _ c ^ 2) • M (W.projReal s₀
          (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
            (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec (W.realVec c))
              (W.dataWeilRep s h₄ h₇ g f))) ∂Fock.measure (InfinitePlace E × p) := by
  classical
  set tInv := ((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ)
  have h_proj (u : W.spaceOfData s₀) :
      ∫ w, Fock.gaussian _ w • M (W.dataHeisenbergRep s₀ (W.realVec w) u)
        ∂Fock.measure (InfinitePlace E × n₀) = M (W.projReal s₀ u) := by
    rw [projReal_apply, map_realIntegrated_eq_integral_realVec]
    simp_rw [ReproducingModel.vacuum_apply]
  have h_inner (c b : InfinitePlace E × p → ℂ) :
      ∫ w, (Fock.gaussian _ c * Fock.gaussian _ b * Fock.gaussian _ w) •
        M (T (tInv.adelicMulVec (W.realVec x)) (W.dataWeilRep s h₄ h₇ g
          (W.dataHeisenbergRep s ((D.adelicFramesAt g t).adelicMulVec
            (Sum.elim (Sum.elim (W.realVec c).1 (W.realVec b).1) (W.realVec w).1,
              Sum.elim (Sum.elim (W.realVec c).2 (W.realVec b).2) (W.realVec w).2)) f)))
          ∂Fock.measure (InfinitePlace E × n₀) =
        (Fock.heisenbergDatum 1 (x + (x + c)) b * (Fock.gaussian _ c * Fock.gaussian _ b)) •
          M (W.projReal s₀ (T (tInv.adelicMulVec (W.realVec (x + c)))
            (W.dataWeilRep s h₄ h₇ g f))) := by
    rw [← h_proj, ← integral_smul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [hT.apply_dataWeilRep_dataHeisenbergRep_adelicFramesAt, ← W.realVec_add, ← W.realVec_add,
      adelicHeisenbergDatum_realVec, Fock.blockSign_one, M.map_smul, smul_smul, smul_smul]
    congr 1
    ring
  have h_step (c : InfinitePlace E × p → ℂ) :
      ∫ b, ∫ w, (Fock.gaussian _ c * Fock.gaussian _ b * Fock.gaussian _ w) •
        M (T (tInv.adelicMulVec (W.realVec x)) (W.dataWeilRep s h₄ h₇ g
          (W.dataHeisenbergRep s ((D.adelicFramesAt g t).adelicMulVec
            (Sum.elim (Sum.elim (W.realVec c).1 (W.realVec b).1) (W.realVec w).1,
              Sum.elim (Sum.elim (W.realVec c).2 (W.realVec b).2) (W.realVec w).2)) f)))
          ∂Fock.measure (InfinitePlace E × n₀) ∂Fock.measure (InfinitePlace E × p) =
        Fock.gaussian _ x ^ 2 • (2 ^ Fintype.card (InfinitePlace E × p) *
          Fock.gaussian _ (x + c) ^ 2) • M (W.projReal s₀ (T (tInv.adelicMulVec
            (W.realVec (x + c))) (W.dataWeilRep s h₄ h₇ g f))) := by
    simp_rw [h_inner, mul_left_comm _ (Fock.gaussian _ c)]
    rw [integral_smul_const, integral_const_mul, Fock.integral_heisenbergDatum_one_mul_gaussian,
      smul_smul]
    congr 1
    linear_combination (2 ^ Fintype.card (InfinitePlace E × p) : ℂ) *
      Fock.gaussian_mul_gaussian_add_add x c
  have h_frame := hg.map_projReal_eq_integral W
    (M ∘L T (tInv.adelicMulVec (W.realVec x)) ∘L W.dataWeilRep s h₄ h₇ g) f
  simp only [ContinuousLinearMap.comp_apply] at h_frame
  rw [h_frame]
  simp_rw [h_step]
  rw [integral_smul]
  exact congrArg _ (integral_add_left_eq_self (fun c ↦
    (2 ^ Fintype.card (InfinitePlace E × p) * Fock.gaussian _ c ^ 2) •
      M (W.projReal s₀ (T (tInv.adelicMulVec (W.realVec c)) (W.dataWeilRep s h₄ h₇ g f)))) x)

/-- **The real vacuum is Gaussian in a mixed model.** Let `E` contain primitive fourth and seventh
roots of unity, let `T` obey the law of a mixed model for `D` and let `g` be adapted to `t`. Then
`T_{t⁻* a}(ω(g) pr_∞ f) = e(a)² pr_∞(T_0(ω(g) pr_∞ f))` for real vectors `a` and the Gaussian
`e`. -/
theorem IsAdapted.apply_dataWeilRep_projReal_of_isMixedLaw (hT : D.IsMixedLaw W T)
    (hg : D.IsAdapted g t) (a : InfinitePlace E × p → ℂ) (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.realVec a)) (W.dataWeilRep s h₄ h₇ g (W.projReal s f)) =
      Fock.gaussian _ a ^ 2 • W.projReal s₀ (T 0 (W.dataWeilRep s h₄ h₇ g (W.projReal s f))) := by
  have h_zero := hg.map_apply_dataWeilRep_projReal_eq_integral W h₄ h₇ hT 0 (W.projReal s₀) f
  -- The Gaussian is the vacuum of the Fock model, so it is `1` at `0`.
  have h_gauss : Fock.gaussian (InfinitePlace E × p) 0 = 1 := by
    classical
    exact (Fock.isVacuum_gaussian (ε := 1)).apply_zero
  simp only [realVec_zero, Prod.adelicMulVec_apply, Prod.fst_zero, Prod.snd_zero, mulVec_zero,
    Prod.mk_zero_zero, projReal_projReal, h_gauss, one_pow, one_smul] at h_zero
  rw [h_zero]
  simpa only [ContinuousLinearMap.id_apply, Prod.adelicMulVec_apply] using
    hg.map_apply_dataWeilRep_projReal_eq_integral W h₄ h₇ hT a (.id ℂ _) f

end IsotropicSplitting

end TauCeti
