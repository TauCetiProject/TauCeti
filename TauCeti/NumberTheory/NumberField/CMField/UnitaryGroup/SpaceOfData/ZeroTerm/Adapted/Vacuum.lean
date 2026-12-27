/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.RealVacuum
public import TauCeti.Analysis.HeisenbergModel.Wiener
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData

/-!
# The mixed model of a moved vacuum and Wiener's bound for slices

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p` and let
`T_ξ : 𝒮(V) → 𝒮(V₀)`, `ξ ∈ 𝔸^p`, be a family of bounded maps with the mixed law of `D`, for
instance the slices. For `g` adapted to `t`, the vacuum of `V` is fixed by the real projection and
by the vacuum projection above all finite places. The mixed law turns the first into a Gaussian
and the second into the indicator of the integral finite vectors, so `T_x(ω(g) vac)` is a multiple
of `|vac(t* x)|² vac₀`; superposing translates of the vacuum then gives `T_x(ω(g) f)` for
every `f`. Taking `t = 1`, the norms of `T_0` on the translates of `ω(g) vac` along
`l` are the translates of an integrable function, which is what Wiener's bound needs: the sums of
`‖T_ξ f‖` over the rational vectors `ξ ∈ E^p` are bounded by a multiple of `‖f‖`.

## Main results

* `TauCeti.IsotropicSplitting.IsMixedLaw.eq_smul_of_apply_dataWeilRep_dataVacuum`:
  two mixed families satisfy `T = c • S` for a prescribed scalar `c` if
  `T_x(ω(g) vac) = c • S_x(ω(g) vac)` at every index `x` for one `g`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw`: for
  `g` adapted to `t` there is `c` with `T_x(ω(g) vac) = c |vac(t* x)|² vac₀` for all `x ∈ 𝔸^p`.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_dataVacuum_finVec`: if
  `T_0(ω(g) vac) = c vac₀`, then `T_{(t⁻¹)* finVec w}(ω(g) vac)` is `c vac₀` for integral `w` and
  `0` otherwise.
* `TauCeti.IsotropicSplitting.IsMixedLaw.ne_zero_of_apply_dataWeilRep_dataVacuum`: such a `c` is
  nonzero when `T_0 ≠ 0`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_eq_smul`: two families with the mixed law are
  proportional when one of them is nonzero at `0`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.apply_dataWeilRep_eq_integral`: given the formula for
  `T_x(ω(g) vac)`, `T_x(ω(g) f)` is an integral over `⟨ϱ(y) vac, f⟩` of translates of `vac₀`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_isCompact_tsum_enorm_le`: there are a compact
  `B ⊂ 𝔸^p` and `M` with `∑_i ‖T_{φ(i)} f‖ ≤ #φ⁻¹(B) · M · ‖f‖` for every homomorphism `φ` from
  an additive group to `𝔸^p`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_tsum_enorm_rationalVectors_le`,
  `TauCeti.IsotropicSplitting.IsMixedLaw.summable_norm_rationalVectors`: there is `M` with
  `∑_{ξ ∈ E^p} ‖T_ξ f‖ ≤ M · ‖f‖`.

## References

Ported from `New.Space.Splitting.IsAdapted.exists_omega_vacElem_of_isMixedLaw`,
`New.Space.Splitting.exists_tsum_slice_le`, `New.Space.Splitting.tsum_enorm_slice_le` and
`New.Space.Splitting.summable_norm_slice` in `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source states the bounds for the slices;
here they hold for every family with the mixed law.
The criterion `IsMixedLaw.eq_smul_of_apply_dataWeilRep_dataVacuum` and its consequences
`IsMixedLaw.ne_zero_of_apply_dataWeilRep_dataVacuum` and `IsMixedLaw.exists_eq_smul`
follow the first step of `New.Space.Splitting.exists_zeroTerm_omega_eq_smul` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of the same repository.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

/-- Two mixed families are proportional with a prescribed scalar if they are so on a
single moved vacuum, at every slice index. The moving element need not be adapted.
This criterion applies both to nonvanishing of the vacuum coefficient and to uniqueness
up to scale. -/
theorem IsMixedLaw.eq_smul_of_apply_dataWeilRep_dataVacuum (hT : D.IsMixedLaw W T)
    {S : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hS : D.IsMixedLaw W S) {c : ℂ}
    (h : ∀ x, T x (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      c • S x (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s))) :
    T = c • S := by
  have h0 : T 0 = c • S 0 := by
    refine W.hom_ext_dataWeilRep h₄ h₇ g fun y ↦ ?_
    rw [_root_.smul_apply, dataWeilRep_dataHeisenbergRep,
      ← D.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec (g • y),
      (isMixedLaw_iff D W).1 hT, (isMixedLaw_iff D W).1 hS, h]
    simp only [map_smul]
    rw [smul_comm]
  funext ξ
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [Pi.smul_apply, _root_.smul_apply,
    ← hT.apply_zero_dataHeisenbergRep_lVec, ← hS.apply_zero_dataHeisenbergRep_lVec, h0,
    _root_.smul_apply]

/-- **The mixed model of a moved vacuum.** Let `E` contain primitive fourth and seventh roots of
unity, let `T` obey the law of a mixed model for `D` and let `g` be adapted to `t`. Then there is
`c` with `T_x(ω(g) vac) = c |vac(t* x)|² vac₀` for all `x ∈ 𝔸^p`, for the vacuum `vac` of the
standard space on `𝔸^p`. -/
theorem IsAdapted.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw (hg : D.IsAdapted g t)
    (hT : D.IsMixedLaw W T) :
    ∃ c : ℂ, ∀ x, T x (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (c * ‖W.adelicVacuum p
        (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec x)‖
          ^ 2) • W.dataVacuum s₀ := by
  set u := W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)
  refine ⟨ReproducingModel.innerSL (W.dataVacuum s₀) (T 0 u), fun x ↦ ?_⟩
  set tH := ((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ)
  set tInv := ((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ)
  have hx : tInv.adelicMulVec (tH.adelicMulVec x) = x := by
    simp only [tInv, tH, Prod.adelicMulVec_apply, mulVec_mulVec, ← conjTranspose_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one, one_mulVec]
  obtain ⟨⟨a, z⟩, hy⟩ := W.coordEquiv.surjective (tH.adelicMulVec x)
  have hu_fin : u = W.dataWeilRep s h₄ h₇ g (W.projOn s Set.univ (W.dataVacuum s)) := by
    rw [projOn_dataVacuum]
  have hu_real : u = W.dataWeilRep s h₄ h₇ g (W.projReal s (W.dataVacuum s)) := by
    rw [projReal_dataVacuum]
  have h_real := hg.apply_dataWeilRep_projReal_eq_smul W h₄ h₇ hT a (W.dataVacuum s)
  rw [← hu_real] at h_real
  conv_lhs => rw [← hx, ← hy, hu_fin, hg.apply_dataWeilRep_projOn_eq_ite W h₄ h₇ hT]
  rw [← hy, adelicVacuum_coordEquiv, ← hu_fin]
  have ha : W.coordEquiv (a, z) - W.finVec z = W.realVec a := by
    rw [← realVec_add_finVec, add_sub_cancel_right]
  -- `simp` does not rewrite inside the condition of the `if`, so the finite coordinate goes in
  -- by `rw`
  rw [inv_smul_coordEquiv_snd]
  split_ifs with hz_mem
  · simp only [Set.univ_union, projectPlaces_univ, ha, h_real]
    rw [W.finiteVacuum_of_mem (by simpa using hz_mem), map_smul, ← projReal_projOn,
      ← innerSL_dataVacuum_smul_dataVacuum]
    simp [smul_smul, mul_comm]
  · simp [W.finiteVacuum_of_notMem (by simpa using hz_mem)]

open scoped Classical in
/-- **The moved vacuum at a finite index.** Let `E` contain primitive fourth and seventh roots of
unity, let `T` obey the law of a mixed model for `D`, let `g` be adapted to `t` and
`T_0(ω(g) vac) = c vac₀`. Then for `w ∈ 𝔸_f^p`, `T_{(t⁻¹)* finVec w}(ω(g) vac)` is `c vac₀` if
`w` is integral and `0` otherwise. -/
theorem IsAdapted.apply_dataWeilRep_dataVacuum_finVec (hg : D.IsAdapted g t)
    (hT : D.IsMixedLaw W T) {c : ℂ}
    (hc : T 0 (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) = c • W.dataVacuum s₀)
    (w : p → 𝔸ᶠ[E]) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.finVec w)) (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (if w ∈ piIntegralAdeles (𝓞 E) E p then c else 0) • W.dataVacuum s₀ := by
  obtain ⟨c', hc'⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  -- The adelic vacuum at the finite vector of `w` is `1_{Ô^p}(w)` in absolute value.
  have h_norm (w : p → 𝔸ᶠ[E]) : (‖W.adelicVacuum p (W.finVec w)‖ : ℂ) ^ 2 =
      if w ∈ piIntegralAdeles (𝓞 E) E p then 1 else 0 := by
    rw [finVec_eq_coordEquiv, adelicVacuum_coordEquiv, Fock.gaussian_zero, one_mul]
    split_ifs with hw
    · rw [finiteVacuum_of_mem W hw, Circle.norm_coe, Complex.ofReal_one, one_pow]
    · rw [finiteVacuum_of_notMem W hw, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero]
  -- At the index `0` the constant of `hc'` is `c`.
  have h_cc' : c' = c := by
    have h_one := h_norm 0
    rw [W.finVec_zero, ite_eq_left (zero_mem _)] at h_one
    have h0 := hc' 0
    rw [map_zero, h_one, mul_one, hc] at h0
    exact (smul_left_injective ℂ (W.dataVacuum_ne_zero s₀) h0).symm
  have h_inv : ((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
      (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.finVec w)) = W.finVec w := by
    simp only [Prod.adelicMulVec_apply, mulVec_mulVec, ← conjTranspose_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, conjTranspose_one, one_mulVec]
  rw [hc', h_inv, h_norm, h_cc']
  split_ifs <;> simp

include h₄ h₇ in
/-- For `T` with the mixed law of `D` and `T_0 ≠ 0`, a constant `c` with
`T_x(ω(g) vac) = c |vac(t* x)|² vac₀` for all `x` is nonzero, for any `g ∈ G(s)` and `t`. Here
`E` contains primitive fourth and seventh roots of unity. -/
theorem IsMixedLaw.ne_zero_of_apply_dataWeilRep_dataVacuum (hT : D.IsMixedLaw W T)
    (hT0 : T 0 ≠ 0) {c : ℂ}
    (hc : ∀ x, T x (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (c * ‖W.adelicVacuum p
        (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec x)‖
          ^ 2) • W.dataVacuum s₀) :
    c ≠ 0 := by
  rintro rfl
  have heq := hT.eq_smul_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hT
    (g := g) (c := 0) (fun x ↦ by rw [hc]; simp)
  rw [zero_smul] at heq
  exact hT0 (congrFun heq 0)

include h₄ h₇ in
/-- **A family with the mixed law is determined up to a scalar**: if `T` and `S` have the mixed
law of `D` and `S_0 ≠ 0`, then `T = c • S` for some `c`. Here `E` contains primitive fourth and
seventh roots of unity. -/
theorem IsMixedLaw.exists_eq_smul (hT : D.IsMixedLaw W T)
    {S : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hS : D.IsMixedLaw W S) (hS0 : S 0 ≠ 0) : ∃ c : ℂ, T = c • S := by
  obtain ⟨_, _, _, _, -, -, g, hg, -⟩ := D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  obtain ⟨c', hc'⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hS
  have hc'0 := hS.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hS0 hc'
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  refine ⟨c / c', hT.eq_smul_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hS (g := g) fun x ↦ ?_⟩
  rw [hc, hc', smul_smul, ← mul_assoc, div_mul_cancel₀ _ hc'0]

include h₄ h₇ in
/-- A family with the mixed law of `D` that is nonzero at `0` is a nonzero multiple of any other
such family. Here `E` contains primitive fourth and seventh roots of unity. -/
theorem IsMixedLaw.exists_ne_zero_eq_smul (hT : D.IsMixedLaw W T) (hT0 : T 0 ≠ 0)
    {S : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hS : D.IsMixedLaw W S) (hS0 : S 0 ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ S = c • T := by
  obtain ⟨c, hc⟩ := hS.exists_eq_smul W h₄ h₇ hT hT0
  refine ⟨c, fun h0 ↦ hS0 ?_, hc⟩
  rw [hc, h0, zero_smul, Pi.zero_apply]

/-- **The mixed model of a moved vector.** Let `E` contain primitive fourth and seventh roots of
unity, let `T` obey the law of a mixed model for `D`, let `T_x(ω(g) vac) = c |vac(t* x)|² vac₀`
for all `x`, and write `g y = x⁻¹(l a_y + ι x₀ w_y + k b_y)` in the coordinates of the splitting,
`a_y = lCoordVec(g y)`, `w_y = ιCoordVec(g y)` and `b_y = kCoordVec(g y)`. Then
`T_x(ω(g) f) = ∫ ⟨ϱ(y) vac, f⟩ β_1(x + (x + a_y), b_y) c |vac(t*(x + a_y))|² ϱ(w_y) vac₀ dμ(y)`. -/
theorem IsMixedLaw.apply_dataWeilRep_eq_integral (hT : D.IsMixedLaw W T) {c : ℂ}
    (hc : ∀ x, T x (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (c * ‖W.adelicVacuum p
        (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec x)‖
          ^ 2) • W.dataVacuum s₀)
    (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    T x (W.dataWeilRep s h₄ h₇ g f) = ∫ y,
      (ReproducingModel.innerSL (W.dataHeisenbergRep s y (W.dataVacuum s)) f *
        adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1
          (x + (x + D.lCoordVec (g • y))) (D.kCoordVec (g • y)) *
        (c * ‖W.adelicVacuum p
          (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
            (x + D.lCoordVec (g • y)))‖ ^ 2)) •
        W.dataHeisenbergRep s₀ (D.ιCoordVec (g • y)) (W.dataVacuum s₀) ∂W.vacuumMeasure n := by
  rw [← ContinuousLinearMap.comp_apply,
    ReproducingModel.map_eq_integral f (T x ∘L W.dataWeilRep s h₄ h₇ g)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  -- the translates of the vacuum of the model are those of the data vacuum
  rw [← dataVacuum_eq, ← dataHeisenbergRep_eq, ContinuousLinearMap.comp_apply,
    dataWeilRep_dataHeisenbergRep]
  -- write `g y` in the coordinates of the splitting, only where `T x` is applied to it
  conv_lhs => rw [← D.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec (g • y)]
  rw [(isMixedLaw_iff D W).1 hT, hc]
  simp [smul_smul, mul_assoc]

include h₄ h₇ in
/-- **Wiener's bound for a mixed law.** Let `E` contain primitive fourth and seventh roots of unity
and let `T` obey the law of a mixed model for `D`. There are a compact `B ⊂ 𝔸^p` and a constant `M`
such that `∑_i ‖T_{φ(i)} f‖ ≤ #φ⁻¹(B) · M · ‖f‖` for every homomorphism `φ` from an additive group
to `𝔸^p` and every `f`. -/
theorem IsMixedLaw.exists_isCompact_tsum_enorm_le (hT : D.IsMixedLaw W T) :
    ∃ B : Set ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])), IsCompact B ∧ ∃ M : NNReal,
      ∀ {I : Type*} [AddGroup I] (φ : I →+ (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
        (f : W.spaceOfData s), ∑' i, ‖T (φ i) f‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖f‖ₑ := by
  -- A point `g` adapted to `1`: the mixed model of `ω(g) vac` is `c |vac|² vac₀`.
  obtain ⟨_, _, _, _, -, -, g, hg, -⟩ := D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  set u := W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)
  have hu : u 0 ≠ 0 := by
    rw [← W.innerSL_dataVacuum s u, W.innerSL_dataVacuum_dataWeilRep_dataVacuum h₄ h₇ g]
    exact inv_ne_zero ((map_ne_zero _).2 (W.weilMultiplier_ne_zero g))
  set G : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → W.spaceOfData s₀ :=
    fun x ↦ (c * ‖W.adelicVacuum p x‖ ^ 2) • W.dataVacuum s₀
  have hcG (x) : T x u = G x := by simpa [G] using hc x
  have hG : Integrable G (W.vacuumMeasure p) :=
    (((ReproducingModel.integrable_norm_sq (W.dataVacuum (1 : p → ℤˣ))).ofReal.const_mul
      c).smul_const (W.dataVacuum s₀)).congr (.of_forall fun x ↦ by simp [G])
  have h_enorm (z : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
      (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
      ‖T 0 (ReproducingModel.heisenbergRep (z + D.lVec x) u)‖ₑ = ‖G (D.lCoordVec z + x)‖ₑ := by
    have h_vec : z + D.lVec x =
        D.lVec (D.lCoordVec z + x) + D.coreVec (D.ιCoordVec z) + D.kVec (D.kCoordVec z) := by
      conv_lhs => rw [← D.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec z]
      rw [map_add]
      abel
    rw [← dataHeisenbergRep_eq, h_vec, (isMixedLaw_iff D W).1 hT, zero_add, hcG]
    simp [eNorm_smul, -adelicHeisenbergDatum_apply]
  obtain ⟨B, hB, M, hM⟩ := ReproducingModel.exists_isCompact_tsum_enorm_le (T 0) hu D.lVec hG
    D.lCoordVec h_enorm
  refine ⟨B, hB, M, fun φ f ↦ ?_⟩
  simpa only [← dataHeisenbergRep_eq, hT.apply_zero_dataHeisenbergRep_lVec] using hM φ f

include h₄ h₇ in
/-- **The sum over rational vectors is bounded.** Let `E` contain primitive fourth and seventh roots
of unity and let `T` obey the law of a mixed model for `D`. There is `M` with
`∑_{ξ ∈ E^p} ‖T_ξ f‖ ≤ M · ‖f‖` for every `f`. -/
theorem IsMixedLaw.exists_tsum_enorm_rationalVectors_le (hT : D.IsMixedLaw W T) :
    ∃ M : NNReal, ∀ f : W.spaceOfData s,
      ∑' ξ : p → E, ‖T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f‖ₑ ≤
        M * ‖f‖ₑ := by
  obtain ⟨B, hB, M, hM⟩ := hT.exists_isCompact_tsum_enorm_le W h₄ h₇
  have h_fin := (W.isSelfDualLattice_rationalVectors
    (FramedHermitianSpace.standard E p)).finite_preimage B hB
  exact ⟨((FramedHermitianSpace.standard E p).rationalVectors ⁻¹' B).ncard * M, fun f ↦ by
    simpa [← h_fin.cast_ncard_eq] using hM (FramedHermitianSpace.standard E p).rationalVectors f⟩

include h₄ h₇ in
/-- The norms `‖T_ξ f‖`, `ξ ∈ E^p`, of a family with the mixed law are summable, when `E` contains
primitive fourth and seventh roots of unity. -/
theorem IsMixedLaw.summable_norm_rationalVectors (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    Summable fun ξ : p → E ↦ ‖T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f‖ := by
  obtain ⟨M, hM⟩ := hT.exists_tsum_enorm_rationalVectors_le W h₄ h₇
  simpa using ENNReal.summable_toReal ((hM f).trans_lt (by finiteness)).ne

end IsotropicSplitting

end TauCeti
