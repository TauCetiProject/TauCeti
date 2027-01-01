/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Curvature
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Covariant
import TauCeti.Analysis.PDE.Regularity.DivCurl
import TauCeti.Analysis.Sobolev.WeakDeriv.AprioriEstimate
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv

/-!
# Interior regularity of Coulomb potentials

Let `A` be a connection potential in the Coulomb gauge `∑ₖ ∂ₖ Aₖ = 0` on an open set `Ω` of a
`d`-dimensional space, with curvature `F = dA + ½[A ∧ A]`. The equation
`∂ᵥ A_w - ∂_w Aᵥ = F_{vw} - [Aᵥ, A_w]` and the Coulomb condition form an elliptic system for `A`, so
bounds for covariant derivatives of `F` give bounds for derivatives of `A` in the interior.

The exponents are the scale-invariant ones: a derivative of order `j` of `A` is measured in
`L^{d/(j+1)}`, and a covariant derivative of order `j` of `F` in `L^{d/(j+2)}`. If
`d / (m + 2) > 1`, if `‖A‖_{L^d(Ω)} ≤ M` and if the covariant derivatives of `F` of order `j ≤ m`
are bounded by `M` in `L^{d/(j+2)}(Ω)`, then the derivatives of `A` of order `j + 1 ≤ m + 1` are
bounded in `L^{d/(j+2)}(Ω')`, for every `Ω'` at a positive distance from the complement of `Ω`. The
potential need not be small. The constant is the same for all `Ω`, `Ω'` and `A` with given bounds
for `M`, for the volume of `Ω` and, from below, for the distance.

The proof is by induction on `m`. Bounds for `n` derivatives of `A` turn bounds for covariant
derivatives of `F` into bounds for ordinary ones
(`TauCeti.HasWeakDerivBoundsOn.of_hasWeakIteratedCovariantDerivOn`), and bound `n` derivatives of
`[A, A]` by Hölder's inequality. The div–curl estimate then gives one more derivative of `A` on a
smaller set (`TauCeti.HasWeakDerivBoundsOn.succ_of_eLpNorm_fderiv_le`).

## Main definitions

* `TauCeti.CompactMatrixStructureGroup.adBilinL`: the adjoint action on bilinear forms with values
  in the Lie algebra, which gives the covariant derivative of a curvature.

## Main statements

* `TauCeti.CompactMatrixStructureGroup.exists_hasWeakDerivBoundsOn_of_coulomb`: interior
  regularity on bounded open sets.
* `TauCeti.CompactMatrixStructureGroup.exists_hasWeakDerivBoundsOn_ball_of_coulomb`: the
  case of concentric balls of radii `1` and `lam < 1`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal NNReal

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The adjoint action `(X, G) ↦ [X, G ·, ·]` of the Lie algebra on bilinear forms with values in
it. With it, the covariant derivative of a curvature for the potential `A` is
`D_v F = ∂_v F + [A v, F]`. -/
def adBilinL : S.NormedLieAlgebra →L[ℝ]
    (E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) →L[ℝ] E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra :=
  precompR E (precompR E (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra))

@[simp]
theorem adBilinL_apply (X : S.NormedLieAlgebra) (G : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
    (w z : E) : S.adBilinL X G w z = ⁅X, G w z⁆ := by
  simp [adBilinL, precompR]

variable {S} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section DivCurl

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The divergence and the exterior derivative of a one-form, as a linear map of its derivative. -/
private def divCurlL (b : OrthonormalBasis ι ℝ E) :
    (E →L[ℝ] E →L[ℝ] V) →L[ℝ] V × (E →L[ℝ] E →L[ℝ] V) :=
  (∑ k, apply ℝ V (b k) ∘L apply ℝ (E →L[ℝ] V) (b k)).prod
    (ContinuousLinearMap.id ℝ _ - (flipₗᵢ ℝ E E V).toContinuousLinearEquiv.toContinuousLinearMap)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem divCurlL_apply (b : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] V) :
    divCurlL b B = (∑ k, B (b k) (b k), B - B.flip) := by
  simp [divCurlL]

/-- The div–curl estimate, written for the operator `divCurlL b`. -/
private theorem exists_eLpNorm_fderiv_le_divCurlL [FiniteDimensional ℝ V]
    (b : OrthonormalBasis ι ℝ E) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ w : E → E →L[ℝ] V, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) p volume ≤
        C * eLpNorm (fun x => divCurlL b (fderiv ℝ w x)) p volume := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_fderiv_le_eLpNorm_sum_add_eLpNorm_sub_flip (ι := ι) (E := E) (V := V) hp hp'
  refine ⟨C * 2, fun w hw hwc => (hC b (hw.of_le (by simp)) hwc).trans ?_⟩
  have hm : Continuous fun x => divCurlL b (fderiv ℝ w x) :=
    (divCurlL b).continuous.comp (hw.continuous_fderiv (by simp))
  have hm₁ := continuous_fst.comp hm
  have hm₂ := continuous_snd.comp hm
  simp only [Function.comp_def, divCurlL_apply] at hm₁ hm₂
  have h₁ : eLpNorm (fun x => ∑ k, fderiv ℝ w x (b k) (b k)) p volume ≤
      eLpNorm (fun x => divCurlL b (fderiv ℝ w x)) p volume := by
    refine eLpNorm_mono (g := fun x => divCurlL b (fderiv ℝ w x)) hm₁.aestronglyMeasurable
      fun x => ?_
    rw [divCurlL_apply]
    exact le_max_left _ _
  have h₂ : eLpNorm (fun x => fderiv ℝ w x - (fderiv ℝ w x).flip) p volume ≤
      eLpNorm (fun x => divCurlL b (fderiv ℝ w x)) p volume := by
    refine eLpNorm_mono (f := fun x => fderiv ℝ w x - (fderiv ℝ w x).flip)
      (g := fun x => divCurlL b (fderiv ℝ w x)) hm₂.aestronglyMeasurable fun x => ?_
    rw [divCurlL_apply]
    exact le_max_right _ _
  push_cast
  rw [mul_assoc, two_mul]
  gcongr

end DivCurl

/-! ### The induction, for an abstract first-order system

The potential `A` has values in `X` and the curvature `F` in `W`. The covariant derivative is
`D_v = ∂_v + Λ v (A x)` and the equation is `T (∇A) = J (F - Q(A, A))`. -/

section Abstract

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W]

/-- The bounds for `F - Q(A, A)`, from bounds for `A` and for the covariant derivatives of `F`. -/
private theorem hasWeakDerivBoundsOn_sub {Λ : E → X →L[ℝ] W →L[ℝ] W} {K : ℝ≥0}
    (hΛ : ∀ v a w, ‖Λ v a w‖ ≤ K * ‖v‖ * ‖a‖ * ‖w‖) (Q : X →L[ℝ] X →L[ℝ] W) {k : ℕ}
    (hk : k + 2 < finrank ℝ E) {M C : ℝ≥0} {Ω : Opens E} {A : E → X} {F : E → W}
    (hA : HasWeakDerivBoundsOn volume Ω k (fun j => finrank ℝ E / (j + 1 : ℕ)) C A)
    (hF : ∀ j ≤ k, ∀ v : Fin j → E, ∃ G : E → W,
      HasWeakIteratedCovariantDerivOn volume Ω (fun x v => Λ v (A x)) F G v ∧
        eLpNorm G (finrank ℝ E / (j + 2 : ℕ)) (volume.restrict Ω) ≤ (M * ∏ i, ‖v i‖₊ : ℝ≥0)) :
    HasWeakDerivBoundsOn volume Ω k (fun j => finrank ℝ E / (j + 2 : ℕ))
      ((1 + 2 ^ k * (K * C)) ^ k * M + 2 ^ k * ‖Q‖₊ * C * C) (F - fun x => Q (A x) (A x)) := by
  have hd : finrank ℝ E ≠ 0 := by lia
  have htop (a : ℕ) : ((finrank ℝ E : ℕ) : ℝ≥0∞) / (a + 1 : ℕ) ≠ ⊤ :=
    ENNReal.natCast_div_natCast_ne_top (Nat.succ_ne_zero a)
  have hone (j : ℕ) (hj : j ≤ k) : (1 : ℝ≥0∞) ≤ (finrank ℝ E : ℕ) / (j + 2 : ℕ) :=
    (ENNReal.one_le_natCast_div_natCast_iff hd).2 (by lia)
  have hL (e : E) : HasWeakDerivBoundsOn volume Ω k (fun j => finrank ℝ E / (j + 1 : ℕ))
      (K * C * ‖e‖₊) fun x => Λ e (A x) := by
    refine (hA.clm_comp (Λ e)).mono le_rfl le_rfl ?_
    have he' : ‖Λ e‖ ≤ K * ‖e‖ := opNorm_le_bound₂ _ (by positivity) (hΛ e)
    have he : ‖Λ e‖₊ ≤ K * ‖e‖₊ := NNReal.coe_le_coe.1 (by simpa using he')
    calc ‖Λ e‖₊ * C ≤ K * ‖e‖₊ * C := by gcongr
      _ = K * C * ‖e‖₊ := by ring
  have hFB := HasWeakDerivBoundsOn.of_hasWeakIteratedCovariantDerivOn
    (p := fun j => finrank ℝ E / (j + 1 : ℕ)) (q := fun j => finrank ℝ E / (j + 2 : ℕ))
    (fun i _ => htop i) (fun i _ => htop (i + 1)) hone (fun i j _ => by
      have := ENNReal.HolderTriple.natCast_div hd (i + 1) (j + 2)
      rwa [show i + 1 + (j + 2) = i + j + 1 + 2 by lia] at this) hL hF
  refine hFB.sub hone (HasWeakDerivBoundsOn.bilin Q
    (fun i _ => htop i) (fun i _ => htop i) hone (fun i j _ => ?_) hA hA)
  have := ENNReal.HolderTriple.natCast_div hd (i + 1) (j + 1)
  rwa [show i + 1 + (j + 1) = i + j + 2 by lia] at this

/-- Interior regularity for the system `T (∇A) = J (F - Q(A, A))`, by induction on the number `k` of
derivatives of `A`. -/
private theorem exists_hasWeakDerivBoundsOn_of_system [CompleteSpace Y]
    {Λ : E → X →L[ℝ] W →L[ℝ] W} {K : ℝ≥0} (hΛ : ∀ v a w, ‖Λ v a w‖ ≤ K * ‖v‖ * ‖a‖ * ‖w‖)
    (Q : X →L[ℝ] X →L[ℝ] W) (J : W →L[ℝ] Y) (T : (E →L[ℝ] X) →L[ℝ] Y)
    (hT : ∀ p : ℝ≥0∞, 1 < p → p ≠ ⊤ → ∃ C : ℝ≥0, ∀ w : E → X, ContDiff ℝ ∞ w →
      HasCompactSupport w → eLpNorm (fderiv ℝ w) p volume ≤
        C * eLpNorm (fun x => T (fderiv ℝ w x)) p volume)
    (k : ℕ) (hk : k = 0 ∨ k + 1 < finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) (R M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (Ω Ω' : Opens E) (A : E → X) (D : E → E →L[ℝ] X) (F : E → W),
      Bornology.IsBounded (Ω : Set E) → volume (Ω : Set E) ≤ R →
      thickening δ (Ω' : Set E) ⊆ Ω → HasWeakFDerivOn volume Ω A D →
      (fun x => J (F x - Q (A x) (A x))) =ᵐ[volume.restrict Ω] (fun x => T (D x)) →
      eLpNorm A (finrank ℝ E) (volume.restrict Ω) ≤ M →
      (∀ j < k, ∀ v : Fin j → E, ∃ G : E → W,
        HasWeakIteratedCovariantDerivOn volume Ω (fun x v => Λ v (A x)) F G v ∧
          eLpNorm G (finrank ℝ E / (j + 2 : ℕ)) (volume.restrict Ω) ≤
            (M * ∏ i, ‖v i‖₊ : ℝ≥0)) →
      HasWeakDerivBoundsOn volume Ω' k (fun j => finrank ℝ E / (j + 1 : ℕ)) C A := by
  induction k generalizing δ with
  | zero =>
    refine ⟨M, fun Ω Ω' A D F _ _ hΩ' hD _ hA _ => ?_⟩
    have hA0 := hD.hasWeakLineDerivOn 0
    exact (hasWeakDerivBoundsOn_zero_iff.2 ⟨hA0.completeSpace, hA0.locallyIntegrableOn,
      by simpa using hA⟩).mono ((self_subset_thickening hδ _).trans hΩ') le_rfl le_rfl
  | succ k ih =>
    have hk : k + 2 < finrank ℝ E := by lia
    obtain ⟨C₀, hC₀⟩ := ih (by lia) (half_pos hδ)
    have hp : (1 : ℝ≥0∞) < (finrank ℝ E : ℕ) / (k + 1 + 1 : ℕ) :=
      ENNReal.one_lt_natCast_div_natCast_iff.2 hk
    have hptop : ((finrank ℝ E : ℕ) : ℝ≥0∞) / (k + 1 + 1 : ℕ) ≠ ⊤ :=
      ENNReal.natCast_div_natCast_ne_top (Nat.succ_ne_zero _)
    obtain ⟨C₁, hC₁⟩ := hT _ hp hptop
    let s : ℝ := 1 / ((finrank ℝ E : ℕ) / (k + 1 + 1 : ℕ) : ℝ≥0∞).toReal -
      1 / ((finrank ℝ E : ℕ) / (k + 1 : ℕ) : ℝ≥0∞).toReal
    let C₂ : ℝ≥0 := (1 + 2 ^ k * (K * C₀)) ^ k * M + 2 ^ k * ‖Q‖₊ * C₀ * C₀
    refine ⟨C₀ + C₁ * (‖J‖₊ * C₂ + ‖T‖₊ * (4 / (δ / 2)).toNNReal * (C₀ * R ^ s)),
      fun Ω Ω' A D F hΩ hR hΩ' hD hE hA hcov => ?_⟩
    -- An intermediate open set, on which `k` derivatives of `A` are bounded.
    let U : Opens E := ⟨thickening (δ / 2) (Ω' : Set E), isOpen_thickening⟩
    have hUΩ : thickening (δ / 2) (U : Set E) ⊆ Ω :=
      (thickening_thickening_subset _ _ _).trans (by rwa [add_halves])
    have hU : U ≤ Ω := (self_subset_thickening (half_pos hδ) _).trans hUΩ
    have hUv : volume.restrict (U : Set E) ≤ volume.restrict Ω := Measure.restrict_mono_set _ hU
    have hAU := hC₀ Ω U A D F hΩ hR hUΩ hD hE hA fun j hj => hcov j (by lia)
    have hcurl := hasWeakDerivBoundsOn_sub hΛ Q hk hAU (F := F) (M := M) fun j hj v => by
      obtain ⟨G, hG, hGM⟩ := hcov j (by lia) v
      exact ⟨G, hG.mono hU, (eLpNorm_mono_measure _ hUv).trans hGM⟩
    exact hAU.succ_of_eLpNorm_fderiv_le hp.le hptop
      (ENNReal.div_le_div_left (by exact_mod_cast Nat.le_succ _) _) (hD.mono hU) T hC₁
      (hΩ.subset hU) ((measure_mono hU).trans hR) (half_pos hδ) subset_rfl
      ((hcurl.clm_comp J).congr_ae (ae_mono hUv hE))

end Abstract

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The operator norm bound for a bilinear map of normed spaces, as an existence statement. -/
private theorem exists_forall_norm_apply_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W →L[ℝ] W) :
    ∃ K : ℝ≥0, ∀ (v : E) (a : E →L[ℝ] V) (w : W), ‖L (a v) w‖ ≤ K * ‖v‖ * ‖a‖ * ‖w‖ := by
  refine ⟨‖L‖₊, fun v a w => (L.le_opNorm₂ _ _).trans ?_⟩
  calc ‖L‖ * ‖a v‖ * ‖w‖ ≤ ‖L‖ * (‖a‖ * ‖v‖) * ‖w‖ := by gcongr; exact a.le_opNorm v
    _ = ‖L‖ * ‖v‖ * ‖a‖ * ‖w‖ := by ring

variable {ι : Type*} [Fintype ι]

/-- Interior regularity for one-forms `A` with values in a finite-dimensional space `V`, with
`div A = 0` and `dA = F - Q(A, A)`. The covariant derivative of `F` is `D_v = ∂_v + L (A v)`. -/
private theorem exists_hasWeakDerivBoundsOn_of_divCurl {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ E)
    (L : V →L[ℝ] (E →L[ℝ] E →L[ℝ] V) →L[ℝ] E →L[ℝ] E →L[ℝ] V)
    (Q : (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] V) →L[ℝ] E →L[ℝ] E →L[ℝ] V) {k : ℕ}
    (hk : k + 1 < finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) (R M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (Ω Ω' : Opens E) (A : E → E →L[ℝ] V) (D F : E → E →L[ℝ] E →L[ℝ] V),
      Bornology.IsBounded (Ω : Set E) → volume (Ω : Set E) ≤ R →
      thickening δ (Ω' : Set E) ⊆ Ω → HasWeakFDerivOn volume Ω A D →
      (fun x => inr ℝ V (E →L[ℝ] E →L[ℝ] V) (F x - Q (A x) (A x))) =ᵐ[volume.restrict Ω]
        (fun x => divCurlL b (D x)) →
      eLpNorm A (finrank ℝ E) (volume.restrict Ω) ≤ M →
      (∀ j < k, ∀ v : Fin j → E, ∃ G : E → E →L[ℝ] E →L[ℝ] V,
        HasWeakIteratedCovariantDerivOn volume Ω (fun x v => L (A x v)) F G v ∧
          eLpNorm G (finrank ℝ E / (j + 2 : ℕ)) (volume.restrict Ω) ≤
            (M * ∏ i, ‖v i‖₊ : ℝ≥0)) →
      HasWeakDerivBoundsOn volume Ω' k (fun j => finrank ℝ E / (j + 1 : ℕ)) C A := by
  obtain ⟨K, hK⟩ := exists_forall_norm_apply_le (E := E) (W := E →L[ℝ] E →L[ℝ] V) L
  have := FiniteDimensional.completeSpace ℝ V
  exact exists_hasWeakDerivBoundsOn_of_system (X := E →L[ℝ] V) (W := E →L[ℝ] E →L[ℝ] V)
    (Y := V × (E →L[ℝ] E →L[ℝ] V)) (Λ := fun v => L ∘L apply ℝ V v) hK Q
    (inr ℝ V (E →L[ℝ] E →L[ℝ] V)) (divCurlL b)
    (fun p hp hp' => exists_eLpNorm_fderiv_le_divCurlL b hp hp') k (.inr hk) hδ R M

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The elliptic system for a Coulomb potential at a point: the divergence of `A` is `0` and its
exterior derivative is `F - [A, A]`. -/
private theorem inr_curvatureOfFDeriv_sub_bracketL (b : OrthonormalBasis ι ℝ E)
    (a : E →L[ℝ] S.NormedLieAlgebra) {B : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (hB : ∑ i, B (b i) (b i) = 0) :
    inr ℝ S.NormedLieAlgebra (E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
      (S.curvatureOfFDeriv a B - S.bracketL a a) = divCurlL b B := by
  have h : S.curvatureOfFDeriv a B - S.bracketL a a = B - B.flip := by
    ext v w
    simp
  rw [divCurlL_apply, hB, inr_apply, h]

/-- **Interior regularity of Coulomb potentials.** Let `d` be the dimension of `E`, let `d / (m +
2) > 1` and let `δ > 0`. Let `A` be a potential on a bounded open set `Ω` of volume at most `R`,
with weak derivative `D`, in the Coulomb gauge `∑ᵢ D (b i) (b i) = 0`, and with curvature `F`. If
`‖A‖_{L^d(Ω)} ≤ M` and the covariant derivatives of `F` of order `j ≤ m` are bounded by `M` in
`L^{d/(j+2)}(Ω)`, then on every open set `Ω'` whose `δ`-neighbourhood is in `Ω` the weak
derivatives of `A` of order `j ≤ m + 1` are bounded in `L^{d/(j+1)}(Ω')`. The bound `C` depends
only on `m`, `δ`, `R`, `M`, the basis and the structure group. -/
theorem exists_hasWeakDerivBoundsOn_of_coulomb (S : CompactMatrixStructureGroup n)
    (b : OrthonormalBasis ι ℝ E) {m : ℕ} (hm : m + 2 < finrank ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (R M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (Ω Ω' : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra)
      (D F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra), Bornology.IsBounded (Ω : Set E) →
      volume (Ω : Set E) ≤ R → thickening δ (Ω' : Set E) ⊆ Ω → HasWeakFDerivOn volume Ω A D →
      (∀ᵐ x ∂volume.restrict Ω, ∑ i, D x (b i) (b i) = 0) →
      F =ᵐ[volume.restrict Ω] (fun x => S.curvatureOfFDeriv (A x) (D x)) →
      eLpNorm A (finrank ℝ E) (volume.restrict Ω) ≤ M →
      (∀ j ≤ m, ∀ v : Fin j → E, ∃ G : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra,
        HasWeakIteratedCovariantDerivOn volume Ω (fun x v => S.adBilinL (A x v)) F G v ∧
          eLpNorm G (finrank ℝ E / (j + 2 : ℕ)) (volume.restrict Ω) ≤
            (M * ∏ i, ‖v i‖₊ : ℝ≥0)) →
      HasWeakDerivBoundsOn volume Ω' (m + 1) (fun j => finrank ℝ E / (j + 1 : ℕ)) C A := by
  obtain ⟨C, hC⟩ := exists_hasWeakDerivBoundsOn_of_divCurl b (S.adBilinL (E := E))
    (S.bracketL (E := E)) hm hδ R M
  refine ⟨C, fun Ω Ω' A D F hΩ hR hΩ' hD hdiv hF hA hcov =>
    hC Ω Ω' A D F hΩ hR hΩ' hD ?_ hA fun j hj => hcov j (by lia)⟩
  filter_upwards [hdiv, hF] with x hx hx'
  rw [hx', inr_curvatureOfFDeriv_sub_bracketL b (A x) hx]

/-- **Interior regularity of Coulomb potentials on balls.** For `d / (m + 2) > 1` and `lam < 1`, the
weak derivatives of order `j ≤ m + 1` of a Coulomb potential on the unit ball about `c` are
bounded in `L^{d/(j+1)}` of the concentric ball of radius `lam`, in terms of `m`, `lam`, a bound for
`‖A‖_{L^d}` and bounds for the covariant derivatives of order `j ≤ m` of the curvature in
`L^{d/(j+2)}`. The bound does not depend on the centre `c`. -/
theorem exists_hasWeakDerivBoundsOn_ball_of_coulomb (S : CompactMatrixStructureGroup n)
    (b : OrthonormalBasis ι ℝ E) {m : ℕ} (hm : m + 2 < finrank ℝ E) {lam : ℝ} (hlam : lam < 1)
    (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (c : E) (A : E → E →L[ℝ] S.NormedLieAlgebra)
      (D F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra),
      HasWeakFDerivOn volume ⟨ball c 1, isOpen_ball⟩ A D →
      (∀ᵐ x ∂volume.restrict (ball c 1), ∑ i, D x (b i) (b i) = 0) →
      F =ᵐ[volume.restrict (ball c 1)] (fun x => S.curvatureOfFDeriv (A x) (D x)) →
      eLpNorm A (finrank ℝ E) (volume.restrict (ball c 1)) ≤ M →
      (∀ j ≤ m, ∀ v : Fin j → E, ∃ G : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra,
        HasWeakIteratedCovariantDerivOn volume ⟨ball c 1, isOpen_ball⟩
          (fun x v => S.adBilinL (A x v)) F G v ∧
          eLpNorm G (finrank ℝ E / (j + 2 : ℕ)) (volume.restrict (ball c 1)) ≤
            (M * ∏ i, ‖v i‖₊ : ℝ≥0)) →
      HasWeakDerivBoundsOn volume ⟨ball c lam, isOpen_ball⟩ (m + 1)
        (fun j => finrank ℝ E / (j + 1 : ℕ)) C A := by
  obtain ⟨C, hC⟩ := S.exists_hasWeakDerivBoundsOn_of_coulomb b hm (sub_pos.2 hlam)
    (volume (ball (0 : E) 1)).toNNReal M
  refine ⟨C, fun c A D F hD hdiv hF hA hcov => hC ⟨ball c 1, isOpen_ball⟩ ⟨ball c lam, isOpen_ball⟩
    A D F isBounded_ball ?_ ?_ hD hdiv hF hA hcov⟩
  · rw [ENNReal.coe_toNNReal measure_ball_lt_top.ne]
    exact (Measure.addHaar_ball_center volume c 1).le
  · exact (Metric.thickening_ball c (1 - lam) lam).trans (ball_subset_ball (by linarith))

end TauCeti.CompactMatrixStructureGroup
