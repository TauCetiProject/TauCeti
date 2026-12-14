/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.RealVacuum
public import TauCeti.Analysis.HeisenbergModel.Wiener
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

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

* `TauCeti.IsotropicSplitting.IsAdapted.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw`: for
  `g` adapted to `t` there is `c` with `T_x(ω(g) vac) = c |vac(t* x)|² vac₀` for all `x ∈ 𝔸^p`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.apply_dataWeilRep_eq_integral`: given the formula for
  `T_x(ω(g) vac)`, `T_x(ω(g) f)` is an integral over `⟨ϱ(y) vac, f⟩` of translates of `vac₀`.
* `TauCeti.IsotropicSplitting.exists_isAdapted_of_isPrimitiveRoot`: adapted points exist.
* `TauCeti.IsotropicSplitting.exists_lVec_add_coreVec_add_kVec`: every adelic vector is
  `x⁻¹(l a + ι x₀ w + k b)`.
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
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

namespace Fock

variable {ι : Type*} [Fintype ι]

/-- The Gaussian is positive: `e(x) = |e(x)|`. -/
theorem ofReal_norm_gaussian (x : ι → ℂ) : (‖gaussian ι x‖ : ℂ) = gaussian ι x := by
  rw [norm_gaussian, gaussian_apply, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end Fock

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

/-- **The mixed model of a moved vacuum.** Let `T` obey the law of a mixed model for `D` and let
`g` be adapted to `t`. Then there is `c` with `T_x(ω(g) vac) = c |vac(t* x)|² vac₀` for all
`x ∈ 𝔸^p`, for the vacuum `vac` of the standard space on `𝔸^p`. -/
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
  have h_real := hg.apply_dataWeilRep_projReal_of_isMixedLaw W h₄ h₇ hT a (W.dataVacuum s)
  rw [← hu_real] at h_real
  conv_lhs => rw [← hx, ← hy, hu_fin, hg.apply_dataWeilRep_projOn_of_isMixedLaw W h₄ h₇ hT]
  rw [← hy, adelicVacuum_coordEquiv, ← hu_fin]
  have hz : W.α⁻¹ • (W.coordEquiv (a, z)).2 = z := by
    rw [coordEquiv_apply, finCoord_apply, inv_smul_smul]
  have ha : W.coordEquiv (a, z) - W.finVec z = W.realVec a := by
    rw [← realVec_add_finVec, add_sub_cancel_right]
  rw [hz, Set.univ_union, mem_integralBox_univ, projectPlaces_univ, ha, h_real]
  split_ifs with hz_mem
  · rw [W.finiteVacuum_of_mem hz_mem, map_smul, ← projReal_projOn,
      ← innerSL_dataVacuum_smul_dataVacuum, smul_smul, norm_mul, Circle.norm_coe, mul_one,
      Fock.ofReal_norm_gaussian, mul_comm]
  · rw [W.finiteVacuum_of_notMem hz_mem, mul_zero, norm_zero, Complex.ofReal_zero,
      zero_pow two_ne_zero, mul_zero, zero_smul]

/-- Every adelic vector is `x⁻¹(l a + ι x₀ w + k b)` for some `a`, `w` and `b`. -/
theorem exists_lVec_add_coreVec_add_kVec (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    ∃ a w b, D.lVec a + D.coreVec w + D.kVec b = y := by
  refine ⟨(D.infiniteSplitting.lCoord *ᵥ y.1, D.finiteSplitting.lCoord *ᵥ y.2),
    (D.infiniteSplitting.ιCoord *ᵥ y.1, D.finiteSplitting.ιCoord *ᵥ y.2),
    (D.infiniteSplitting.kCoord *ᵥ y.1, D.finiteSplitting.kCoord *ᵥ y.2), ?_⟩
  rw [lVec_apply, coreVec_apply, kVec_apply]
  refine Prod.ext ?_ ?_
  · conv_rhs => rw [← one_mulVec y.1,
      ← D.infiniteSplitting.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
    simp only [Prod.fst_add, add_mulVec, mulVec_mulVec]
    abel
  · conv_rhs => rw [← one_mulVec y.2,
      ← D.finiteSplitting.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
    simp only [Prod.snd_add, add_mulVec, mulVec_mulVec]
    abel

/-- **The mixed model of a moved vector.** Let `T` obey the law of a mixed model for `D`, let
`T_x(ω(g) vac) = c |vac(t* x)|² vac₀` for all `x`, and write `g y = x⁻¹(l a_y + ι x₀ w_y + k b_y)`.
Then
`T_x(ω(g) f) = ∫ ⟨ϱ(y) vac, f⟩ β_1(x + (x + a_y), b_y) c |vac(t*(x + a_y))|² ϱ(w_y) vac₀ dμ(y)`. -/
theorem IsMixedLaw.apply_dataWeilRep_eq_integral (hT : D.IsMixedLaw W T) {c : ℂ}
    (hc : ∀ x, T x (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (c * ‖W.adelicVacuum p
        (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec x)‖
          ^ 2) • W.dataVacuum s₀)
    {a b : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) → (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])}
    {w : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) → (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])}
    (hy : ∀ y, D.lVec (a y) + D.coreVec (w y) + D.kVec (b y) = g • y)
    (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    T x (W.dataWeilRep s h₄ h₇ g f) = ∫ y,
      (ReproducingModel.innerSL (W.dataHeisenbergRep s y (W.dataVacuum s)) f *
        adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1 (x + (x + a y)) (b y) *
        (c * ‖W.adelicVacuum p
          (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
            (x + a y))‖ ^ 2)) •
        W.dataHeisenbergRep s₀ (w y) (W.dataVacuum s₀) ∂W.vacuumMeasure n := by
  rw [← ContinuousLinearMap.comp_apply,
    ReproducingModel.map_eq_integral f (T x ∘L W.dataWeilRep s h₄ h₇ g)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hv : W.dataHeisenbergRep s y (W.dataVacuum s) =
      ReproducingModel.heisenbergRep y ReproducingModel.vacuum := by
    rw [dataHeisenbergRep_eq, dataVacuum_eq]
  dsimp only
  rw [← hv, ContinuousLinearMap.comp_apply, dataWeilRep_dataHeisenbergRep, ← hy,
    (isMixedLaw_iff D W).1 hT, hc, map_smul, smul_smul, hv,
    ReproducingModel.innerSL_heisenbergRep_vacuum, smul_smul, mul_assoc]

variable (D) in
include W h₄ h₇ in
/-- **Adapted points exist** for a CM field with Weil data containing primitive fourth and seventh
roots of unity: for every `t ∈ GL_p(𝔸)` some `g ∈ G(s)` is adapted to `t`. -/
theorem exists_isAdapted_of_isPrimitiveRoot (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ∃ g : adelicUnitaryGroup E s, D.IsAdapted g t := by
  obtain ⟨ν, hν⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  obtain ⟨g, hg, -⟩ := D.exists_isAdapted (IsCMField.coe_star_mul_self_eq_neg_one hν) hε
    (ν : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E).property
    W.algebraMap_traceOne_mem_integralAdeles t
  exact ⟨g, hg⟩

variable {W} in
/-- A family with the mixed law is the translate of its value at `0`: `T_ξ f = T_0(ϱ(x⁻¹ l ξ) f)`.
-/
theorem IsMixedLaw.apply_zero_dataHeisenbergRep_lVec (hT : D.IsMixedLaw W T)
    (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    T 0 (W.dataHeisenbergRep s (D.lVec ξ) f) = T ξ f := by
  have h := (isMixedLaw_iff D W).1 hT 0 ξ 0 0 f
  rwa [map_zero, map_zero, add_zero, add_zero, HeisenbergDatum.apply_zero, one_smul,
    HeisenbergDatum.Representation.zero_apply, zero_add] at h

include h₄ h₇ in
/-- **Wiener's bound for a mixed law.** Let `T` obey the law of a mixed model for `D`. There are a
compact `B ⊂ 𝔸^p` and a constant `M` such that `∑_i ‖T_{φ(i)} f‖ ≤ #φ⁻¹(B) · M · ‖f‖` for every
homomorphism `φ` from an additive group to `𝔸^p` and every `f`. -/
theorem IsMixedLaw.exists_isCompact_tsum_enorm_le (hT : D.IsMixedLaw W T) :
    ∃ B : Set ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])), IsCompact B ∧ ∃ M : NNReal,
      ∀ {I : Type*} [AddGroup I] (φ : I →+ (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
        (f : W.spaceOfData s), ∑' i, ‖T (φ i) f‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖f‖ₑ := by
  -- A point `g` adapted to `1`: the mixed model of `ω(g) vac` is `c |vac|² vac₀`.
  obtain ⟨g, hg⟩ := D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  set u := W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)
  have hu : u 0 ≠ 0 := by
    have h := W.innerSL_dataVacuum_dataWeilRep_dataVacuum h₄ h₇ g
    rw [dataVacuum_eq, ReproducingModel.innerSL_vacuum, ← dataVacuum_eq] at h
    rw [h]
    exact inv_ne_zero ((map_ne_zero _).2 (W.weilMultiplier_ne_zero g))
  set G : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → W.spaceOfData s₀ :=
    fun x ↦ (c * ‖W.adelicVacuum p x‖ ^ 2) • W.dataVacuum s₀
  have hG : Integrable G (W.vacuumMeasure p) :=
    (((ReproducingModel.integrable_norm_sq (W.dataVacuum (1 : p → ℤˣ))).ofReal.const_mul
      c).smul_const (W.dataVacuum s₀)).congr (.of_forall fun x ↦ by simp [G])
  choose a w b hz using D.exists_lVec_add_coreVec_add_kVec
  have h_enorm (z : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
      (x : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
      ‖T 0 (ReproducingModel.heisenbergRep (z + D.lVec x) u)‖ₑ = ‖G (a z + x)‖ₑ := by
    have h_vec : z + D.lVec x = D.lVec (a z + x) + D.coreVec (w z) + D.kVec (b z) := by
      conv_lhs => rw [← hz z]
      rw [map_add]
      abel
    have h_iso (v : W.spaceOfData s₀) : ‖W.dataHeisenbergRep s₀ (w z) v‖ₑ = ‖v‖ₑ := by
      simp only [eNorm_eq_nnNorm, ENNReal.coe_inj]
      exact NNReal.eq (HeisenbergDatum.Representation.norm_apply _ _ _)
    rw [← dataHeisenbergRep_eq, h_vec, (isMixedLaw_iff D W).1 hT, eNorm_smul,
      HeisenbergDatum.enorm_apply, one_mul, h_iso, zero_add, hc]
    simp only [G, Prod.fst_one, Prod.snd_one, Units.val_one, conjTranspose_one,
      Prod.adelicMulVec_apply, one_mulVec, Prod.mk.eta]
  obtain ⟨B, hB, M, hM⟩ := ReproducingModel.exists_isCompact_tsum_enorm_le (T 0) hu D.lVec hG a
    h_enorm
  refine ⟨B, hB, M, fun φ f ↦ ?_⟩
  simpa only [← dataHeisenbergRep_eq, hT.apply_zero_dataHeisenbergRep_lVec] using hM φ f

include h₄ h₇ in
/-- **The sum over rational vectors is bounded.** Let `T` obey the law of a mixed model for `D`.
There is `M` with `∑_{ξ ∈ E^p} ‖T_ξ f‖ ≤ M · ‖f‖` for every `f`. -/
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
/-- The norms `‖T_ξ f‖`, `ξ ∈ E^p`, of a family with the mixed law are summable. -/
theorem IsMixedLaw.summable_norm_rationalVectors (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    Summable fun ξ : p → E ↦ ‖T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f‖ := by
  obtain ⟨M, hM⟩ := hT.exists_tsum_enorm_rationalVectors_le W h₄ h₇
  simpa using ENNReal.summable_toReal ((hM f).trans_lt (by finiteness)).ne

end IsotropicSplitting

end TauCeti
