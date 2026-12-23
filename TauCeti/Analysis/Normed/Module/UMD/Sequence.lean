/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Hilbert
public import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.UMD.Bochner
import TauCeti.Analysis.Normed.Module.UMD.Duality
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Probability.Distributions.Stable.LpSpan
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Sharp UMD constants of scalar sequence spaces

For real or complex scalar sequences, the optimal UMD constant at exponent `p > 1`
is `max p (Real.conjExponent p) - 1` whenever the sequence exponent lies between `p`
and `2`, including both endpoints. The index type can be any nonempty type.
These estimates provide the scalar sequence bounds used in finite-partition models
of Bochner spaces.

For `p ≤ q ≤ 2`, a stable-variable embedding places `ℓ^q` isometrically in scalar
`Lᵖ`. The matching-exponent Bochner identity and the sharp scalar bound therefore
give the upper estimate without a loss. Duality gives the range `2 ≤ q ≤ p`.
The scalar-line lower bound proves equality in both ranges. Real signs and complex
phases are treated with their respective isometric stable embeddings.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 291–298.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Springer, 2006,
  Chapter 6, for stable-variable embeddings of sequence spaces.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {ι : Type*}

/-- A cube bound on a finite-exponent sequence space can be tested on its countable
coordinate subspaces. No restriction is imposed on the testing exponent. -/
theorem cubeBound_lp_iff_countable {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {C : ℝ≥0} :
    CubeBound 𝕜 (lp (fun _ : ι ↦ E) q) p C ↔
      ∀ s : Set ι, s.Countable → CubeBound 𝕜 (lp (fun _ : s ↦ E) q) p C := by
  classical
  constructor
  · intro h s _
    exact h.of_linearIsometry
      (LinearIsometry.lpExtendByZero q 𝕜 E ⟨Subtype.val, Subtype.val_injective⟩)
  · intro h
    refine cubeBound_iff.mpr fun n v c hc ↦ ?_
    let s : Set ι := ⋃ k, ⋃ a, {i | v k a i ≠ 0}
    have hs : s.Countable := Set.countable_iUnion fun k ↦
      Set.countable_iUnion fun a ↦ (v k a).countable_dsupport hq
    let w (k : ℕ) (a : Fin k → Bool) : lp (fun _ : s ↦ E) q :=
      ⟨fun i ↦ v k a i, (lp.memℓp (v k a)).comp_injective Subtype.val_injective⟩
    let J := LinearIsometry.lpExtendByZero q 𝕜 E
      (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ ι)
    have hw (k : ℕ) (a : Fin k → Bool) : J (w k a) = v k a := by
      ext i
      by_cases hi : i ∈ s
      · exact LinearIsometry.lpExtendByZero_apply q 𝕜 E _ (w k a) ⟨i, hi⟩
      · have hv : v k a i = 0 := by
          by_contra hv
          exact hi (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨a, hv⟩⟩)
        exact (LinearIsometry.lpExtendByZero_apply_eq_zero q 𝕜 E _ (w k a)
          (j := i) (by simpa using hi)).trans hv.symm
    have hmap (z : (k : ℕ) → (Fin k → Bool) → lp (fun _ : s ↦ E) q) :
        paleyWalshCube 0 (fun k a ↦ J (z k a)) n = fun a ↦ J (paleyWalshCube 0 z n a) := by
      funext a
      simp only [map_paleyWalshCube, map_zero]
    have hb := cubeBound_iff.mp (h s hs) n w c hc
    rw [← J.eLpNorm_comp (paleyWalshCube 0 (fun k a ↦ c k • w k a) n) p _,
      ← J.eLpNorm_comp (paleyWalshCube 0 w n) p _, ← hmap, ← hmap] at hb
    simpa only [J.map_smul, hw] using hb

private theorem beta_lp_le_of_countable_embeddings {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p)
    (hJ : ∀ (s : Set ι) [Countable s],
      Nonempty (lp (fun _ : s ↦ 𝕜) (.ofReal q) →ₗᵢ[𝕜] Lp 𝕜 (.ofReal p) (gaussianReal 0 1))) :
    beta 𝕜 (lp (fun _ : ι ↦ 𝕜) (.ofReal q)) (.ofReal p) ≤
      .ofReal (max p (Real.conjExponent p) - 1) := by
  apply le_trans ?_ (beta_hilbert_le (𝕜 := 𝕜) (E := 𝕜) hp)
  apply le_beta_iff.mpr
  intro C hC
  apply CubeBound.beta_le
  apply (cubeBound_lp_iff_countable ENNReal.ofReal_ne_top).mpr
  intro s hs
  let : Countable s := hs.to_subtype
  obtain ⟨J⟩ := hJ s
  exact (hC.bochner ENNReal.ofReal_ne_top).of_linearIsometry J

private theorem beta_lp_real_le_of_le_two {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p)
    (hpq : p ≤ q) (hq : q ≤ 2) :
    beta ℝ (lp (fun _ : ι ↦ ℝ) (.ofReal q)) (.ofReal p) ≤
      .ofReal (max p (Real.conjExponent p) - 1) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact beta_lp_le_of_countable_embeddings hp fun s _ ↦
    (gaussianReal 0 1).exists_linearIsometry_lp_Lp_real_of_nullSingleton s
      (Or.inl ⟨ENNReal.ofReal_le_ofReal hpq, by simpa using ENNReal.ofReal_le_ofReal hq⟩)

private theorem beta_lp_complex_le_of_le_two {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p)
    (hpq : p ≤ q) (hq : q ≤ 2) :
    beta ℂ (lp (fun _ : ι ↦ ℂ) (.ofReal q)) (.ofReal p) ≤
      .ofReal (max p (Real.conjExponent p) - 1) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact beta_lp_le_of_countable_embeddings hp fun s _ ↦
    (gaussianReal 0 1).exists_linearIsometry_lp_Lp_complex_of_nullSingleton s
      (Or.inl ⟨ENNReal.ofReal_le_ofReal hpq, by simpa using ENNReal.ofReal_le_ofReal hq⟩)

private theorem beta_lp_scalar_between_aux {𝕜 : Type*} [RCLike 𝕜] [Nonempty ι]
    (h : ∀ {r s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)], 1 < r → r ≤ s → s ≤ 2 →
      beta 𝕜 (lp (fun _ : ι ↦ 𝕜) (.ofReal s)) (.ofReal r) ≤
        .ofReal (max r (Real.conjExponent r) - 1))
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : q ∈ Set.uIcc (2 : ℝ) p) :
    beta 𝕜 (lp (fun _ : ι ↦ 𝕜) (.ofReal q)) (.ofReal p) =
      .ofReal (max p (Real.conjExponent p) - 1) := by
  have hq1 : 1 < q := lt_of_lt_of_le (lt_min one_lt_two hp) hq.1
  apply le_antisymm ?_ (max_conjExponent_sub_one_le_beta hp)
  rcases Set.mem_uIcc.mp hq with hq | hq
  · have hp' := Real.HolderConjugate.conjExponent hp
    have hq' := Real.HolderConjugate.conjExponent hq1
    let := hp'.ennrealOfReal
    let := hq'.ennrealOfReal
    let : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent q)) := ⟨by simpa using hq'.symm.lt.le⟩
    have hpq' : Real.conjExponent p ≤ Real.conjExponent q := by
      rw [Real.conjExponent, Real.conjExponent, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hq.2]
    have hq2' : Real.conjExponent q ≤ 2 := by
      rw [Real.conjExponent, div_le_iff₀ (by linarith)]
      linarith [hq.1]
    rw [← beta_dual (q := .ofReal (Real.conjExponent p)),
      ← (lp.dualEquiv 𝕜 ι (.ofReal (Real.conjExponent q)) (.ofReal q)
        ENNReal.ofReal_ne_top).beta_eq]
    simpa only [hp'.symm.conjExponent_eq, max_comm] using h hp'.symm.lt hpq' hq2'
  · exact h hp hq.1 hq.2

/-- The sharp UMD constant of real `ℓ^q` is the larger conjugate testing exponent minus
one when `q` lies between `2` and `p`. Both endpoints are included. -/
@[simp]
theorem beta_lp_real_between [Nonempty ι] {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p)
    (hq : q ∈ Set.uIcc (2 : ℝ) p) :
    beta ℝ (lp (fun _ : ι ↦ ℝ) (.ofReal q)) (.ofReal p) =
      .ofReal (max p (Real.conjExponent p) - 1) :=
  beta_lp_scalar_between_aux (ι := ι) beta_lp_real_le_of_le_two hp hq

/-- The sharp complex-phase UMD constant of complex `ℓ^q` is the larger conjugate
testing exponent minus one when `q` lies between `2` and `p`, including both endpoints. -/
@[simp]
theorem beta_lp_complex_between [Nonempty ι] {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p)
    (hq : q ∈ Set.uIcc (2 : ℝ) p) :
    beta ℂ (lp (fun _ : ι ↦ ℂ) (.ofReal q)) (.ofReal p) =
      .ofReal (max p (Real.conjExponent p) - 1) :=
  beta_lp_scalar_between_aux (ι := ι) beta_lp_complex_le_of_le_two hp hq

end TauCeti.UMD
