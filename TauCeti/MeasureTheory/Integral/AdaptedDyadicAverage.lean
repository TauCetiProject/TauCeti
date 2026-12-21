/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicCarleson
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dyadic conditional expectations and accretive adapted averages

On `ℝⁿ = ι → ℝ` with Lebesgue measure, the **level-`k` dyadic average** of `f : (ι → ℝ) → E` is

`dyadicExpectation k f x = ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume`,

and the **level-`k` dyadic martingale difference** is

`dyadicDifference k f x = dyadicExpectation k f x - dyadicExpectation (k + 1) f x`.

Because `dyadicExpectation (k + 1) f` is constant on every parent cube `dyadicCube (k + 1) m` and
equals the average of `dyadicExpectation k f` over that parent cube, the differences satisfy the
exact
Pythagorean identity on every dyadic cube `Q = dyadicCube K M` for `k < K`:

`∫⁻ x in Q, ‖D_k f x‖ₑ ^ 2 + ∫⁻ x in Q, ‖E_{k+1} f x‖ₑ ^ 2 = ∫⁻ x in Q, ‖E_k f x‖ₑ ^ 2`.

Telescoping yields both the global `L²` orthogonality bound
`∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k f x‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2` and the dyadic Carleson packing
condition for `a(j, m) = ∫⁻ x in dyadicCube j m, ‖dyadicDifference (j - 1) b x‖ₑ ^ 2` with
Carleson constant `M²` whenever `‖b‖ ≤ M` almost everywhere.

Now let `b : (ι → ℝ) → ℂ` be **accretive** and essentially bounded: `δ ≤ (b x).re` and `‖b x‖ ≤ M`
almost everywhere, for some `δ > 0`. Then
`|dyadicExpectation k b x| ≥ (dyadicExpectation k b x).re ≥ δ`,
so the **adapted dyadic averages** and **adapted dyadic differences**

`adaptedDyadicAverage b k f x =
  dyadicExpectation k (fun y ↦ b y * f y) x / dyadicExpectation k b x`,
`adaptedDyadicDifference b k f x =
  adaptedDyadicAverage b k f x - adaptedDyadicAverage b (k + 1) f x`

are well-defined everywhere. Splitting `D_k^b f` via

`D_k^b f = D_k(b f) / E_k b - E_{k+1}(b f) * D_k b / (E_k b * E_{k+1} b)`

and applying the `L²` dyadic Carleson embedding theorem (`TauCeti.tsum_mul_setLAverage_sq_le`) to
the second term gives the **adapted square function bound** (McIntosh–Meyer, 1985):

`∑' k : ℤ, ∫⁻ x, ‖D_k^b f x‖ₑ ^ 2 ≤ (2 * (M / δ) ^ 2 + 8 * (M / δ) ^ 4) * ∫⁻ x, ‖f x‖ₑ ^ 2`.

## Main declarations

* `TauCeti.dyadicExpectation`: the level-`k` dyadic average `E_k f`.
* `TauCeti.dyadicDifference`: the level-`k` dyadic difference `D_k f = E_k f - E_{k+1} f`.
* `TauCeti.tsum_lintegral_enorm_dyadicDifference_sq_le`: global `L²` orthogonality bound for `D_k`.
* `TauCeti.carleson_lintegral_enorm_dyadicDifference_sq`: Carleson packing bound for `|D_k b|²`.
* `TauCeti.adaptedDyadicAverage`, `TauCeti.adaptedDyadicDifference`: adapted averages `E_k^b` and
  differences `D_k^b`.
* `TauCeti.tsum_lintegral_enorm_adaptedDyadicDifference_sq_le`: the `L²` square function bound
  for `D_k^b f` with explicit constant `2 * (M / δ)² + 8 * (M / δ)⁴`.

## References

* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris Sér. I Math. **301** (1985), 395–397.
* G. David, J.-L. Journé, and S. Semmes, *Opérateurs de Calderón–Zygmund, fonctions
  para-accrétives et interpolation*, Rev. Mat. Iberoamericana **1** (1985), no. 4, 1–56.
-/

public section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {ι : Type*} [Fintype ι]

section DyadicAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **level-`k` dyadic average** of `f : (ι → ℝ) → E`: at each point `x`, the Bochner
average of `f` over the dyadic cube of level `k` containing `x`. -/
noncomputable def dyadicExpectation (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume

theorem dyadicExpectation_def (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k f x = ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume :=
  (rfl)

/-- On any dyadic cube `dyadicCube k m`, `dyadicExpectation k f` takes the constant value
`⨍ y in dyadicCube k m, f y ∂volume`. -/
theorem dyadicExpectation_eq_setAverage {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) (f : (ι → ℝ) → E) :
    dyadicExpectation k f x = ⨍ y in dyadicCube k m, f y ∂volume := by
  rw [dyadicExpectation_def, mem_dyadicCube.1 hx]

@[simp]
theorem dyadicExpectation_zero (k : ℤ) (x : ι → ℝ) :
    dyadicExpectation k (0 : (ι → ℝ) → E) x = 0 := by
  simp [dyadicExpectation_def]

@[simp]
theorem dyadicExpectation_const [CompleteSpace E] (k : ℤ) (c : E) (x : ι → ℝ) :
    dyadicExpectation k (fun _ ↦ c) x = c := by
  rw [dyadicExpectation_def, setAverage_const (volume_dyadicCube_pos _ _).ne'
    (volume_dyadicCube_ne_top _ _)]

theorem dyadicExpectation_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k (fun y ↦ c • f y) x = c • dyadicExpectation k f x := by
  rw [dyadicExpectation_def, dyadicExpectation_def, setAverage_eq, setAverage_eq, integral_smul,
    smul_comm]

theorem enorm_dyadicExpectation_le_setLAverage (k : ℤ) (f : (ι → ℝ) → E) {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) :
    ‖dyadicExpectation k f x‖ₑ ≤ ⨍⁻ y in dyadicCube k m, ‖f y‖ₑ ∂volume := by
  rw [dyadicExpectation_eq_setAverage hx]
  exact enorm_setAverage_le_setLAverage volume f (dyadicCube k m)

/-- The **level-`k` dyadic martingale difference** `D_k f = E_k f - E_{k+1} f`. -/
noncomputable def dyadicDifference (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  dyadicExpectation k f x - dyadicExpectation (k + 1) f x

theorem dyadicDifference_def (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k f x = dyadicExpectation k f x - dyadicExpectation (k + 1) f x :=
  (rfl)

@[simp]
theorem dyadicDifference_zero (k : ℤ) (x : ι → ℝ) :
    dyadicDifference k (0 : (ι → ℝ) → E) x = 0 := by
  simp [dyadicDifference_def]

@[simp]
theorem dyadicDifference_const [CompleteSpace E] (k : ℤ) (c : E) (x : ι → ℝ) :
    dyadicDifference k (fun _ ↦ c) x = 0 := by
  simp [dyadicDifference_def]

theorem dyadicDifference_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k (fun y ↦ c • f y) x = c • dyadicDifference k f x := by
  rw [dyadicDifference_def, dyadicDifference_def, dyadicExpectation_smul, dyadicExpectation_smul,
    smul_sub]

/-- `dyadicExpectation k f` is Borel measurable, as it is constant on each measurable dyadic
cube. -/
@[fun_prop]
theorem measurable_dyadicExpectation [MeasurableSpace E] [BorelSpace E]
    (k : ℤ) (f : (ι → ℝ) → E) : Measurable (dyadicExpectation k f) := by
  refine (measurable_of_countable fun m : ι → ℤ ↦ ⨍ y in dyadicCube k m, f y ∂volume).comp ?_
  refine measurable_to_countable' fun m ↦ ?_
  rw [show dyadicIndex k ⁻¹' {m} = dyadicCube k m from Set.ext fun _ ↦ mem_dyadicCube.symm]
  exact measurableSet_dyadicCube k m

/-- `dyadicDifference k f` is Borel measurable. -/
@[fun_prop]
theorem measurable_dyadicDifference [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
    (k : ℤ) (f : (ι → ℝ) → E) : Measurable (dyadicDifference k f) :=
  (measurable_dyadicExpectation k f).sub (measurable_dyadicExpectation (k + 1) f)

end DyadicAverage

section Orthogonality

omit [Fintype ι] in
/-- For `j ≤ k`, every dyadic cube of level `k` is the disjoint union of the dyadic cubes of
level `j` contained in it. -/
private theorem dyadicCube_eq_biUnion_level {j k : ℤ} (hjk : j ≤ k) (m : ι → ℤ) :
    dyadicCube k m = ⋃ m' ∈ {m' : ι → ℤ | dyadicCube j m' ⊆ dyadicCube k m}, dyadicCube j m' := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · intro hx
    refine ⟨dyadicIndex j x, ?_, mem_dyadicCube_dyadicIndex j x⟩
    have hsub := dyadicCube_subset_dyadicCube hjk (mem_dyadicCube_dyadicIndex j x)
    rwa [mem_dyadicCube.1 hx] at hsub
  · rintro ⟨m', hm', hx⟩
    exact hm' hx

omit [Fintype ι] in
/-- The set of level-`j` dyadic cubes contained in a level-`k` dyadic cube is finite. -/
private theorem finite_subcubes [Finite ι] (j k : ℤ) (m : ι → ℤ) :
    {m' : ι → ℤ | dyadicCube j m' ⊆ dyadicCube k m}.Finite := by
  have := Fintype.ofFinite ι
  have hbdd : Bornology.IsBounded (dyadicCube k m) :=
    Metric.isBounded_closedBall.subset (dyadicCube_subset_closedBall k m)
  refine (hbdd.finite_image_dyadicIndex j).subset fun m' hm' ↦ ?_
  obtain ⟨x, hx⟩ := dyadicCube_nonempty j m'
  exact ⟨x, hm' hx, mem_dyadicCube.1 hx⟩

/-- The set integral of `dyadicExpectation j f` over a coarser dyadic cube `dyadicCube k m`
(`j ≤ k`) equals the set integral of `f` over `dyadicCube k m`. -/
private theorem setIntegral_dyadicExpectation_eq {j k : ℤ} (hjk : j ≤ k) (m : ι → ℤ)
    {f : (ι → ℝ) → ℂ} (hf : IntegrableOn f (dyadicCube k m) volume) :
    ∫ x in dyadicCube k m, dyadicExpectation j f x = ∫ x in dyadicCube k m, f x := by
  let S : Finset (ι → ℤ) := (finite_subcubes j k m).toFinset
  have hS (m' : ι → ℤ) : m' ∈ S ↔ dyadicCube j m' ⊆ dyadicCube k m :=
    (finite_subcubes j k m).mem_toFinset
  have hunion : dyadicCube k m = ⋃ m' ∈ S, dyadicCube j m' := by
    rw [dyadicCube_eq_biUnion_level hjk m]; ext x; simp [hS]
  have hdisj : (S : Set (ι → ℤ)).PairwiseDisjoint fun m' ↦ dyadicCube j m' :=
    fun _ _ _ _ hne ↦ disjoint_dyadicCube.2 hne
  have hint_cube (m' : ι → ℤ) : IntegrableOn (dyadicExpectation j f) (dyadicCube j m') volume :=
    (integrableOn_const (C := ⨍ y in dyadicCube j m', f y ∂volume)
      (hs := volume_dyadicCube_ne_top j m')).congr_fun
      (fun x hx ↦ (dyadicExpectation_eq_setAverage hx f).symm) (measurableSet_dyadicCube j m')
  rw [hunion, integral_biUnion_finset S (fun _ _ ↦ measurableSet_dyadicCube j _) hdisj
      (fun m' _ ↦ hint_cube m'),
    integral_biUnion_finset S (fun _ _ ↦ measurableSet_dyadicCube j _) hdisj
      (fun m' hm' ↦ hf.mono_set ((hS m').1 hm'))]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [setIntegral_congr_fun (measurableSet_dyadicCube j m')
      (fun x hx ↦ dyadicExpectation_eq_setAverage hx f),
    setIntegral_const, setAverage_eq, smul_smul, Measure.real,
    mul_inv_cancel₀ (ENNReal.toReal_pos (volume_dyadicCube_pos j m').ne'
      (volume_dyadicCube_ne_top j m')).ne', one_smul]

/-- **One-step Pythagorean identity on a parent cube.** For `f` integrable on
`P = dyadicCube (k + 1) m`, the squared `L²` norm of `E_k f` splits orthogonally into
`D_k f` and `E_{k+1} f`. -/
private theorem eNorm_le_ofReal_of_norm_le {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) :
    ‖z‖ₑ ≤ ENNReal.ofReal M := by
  rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

private theorem lintegral_eq_tsum_dyadicCube (k : ℤ) (g : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x, g x = ∑' m : ι → ℤ, ∫⁻ x in dyadicCube k m, g x := by
  have huniv : (univ : Set (ι → ℝ)) = ⋃ m : ι → ℤ, dyadicCube k m := by
    ext x; simp only [mem_univ, mem_iUnion, true_iff]; exact ⟨_, mem_dyadicCube_dyadicIndex _ x⟩
  have hdisj : Pairwise fun m₁ m₂ : ι → ℤ ↦ Disjoint (dyadicCube k m₁) (dyadicCube k m₂) :=
    fun _ _ hne ↦ disjoint_dyadicCube.2 hne
  rw [← setLIntegral_univ, huniv, lintegral_iUnion (fun m ↦ measurableSet_dyadicCube k m) hdisj]

private theorem integrableOn_dyadicExpectation_and_diff (k : ℤ) (m : ι → ℤ) (f : (ι → ℝ) → ℂ) :
    IntegrableOn (dyadicExpectation k f) (dyadicCube (k + 1) m) volume ∧
    IntegrableOn (fun x ↦ ‖dyadicExpectation k f x‖ ^ 2) (dyadicCube (k + 1) m) volume ∧
    IntegrableOn (fun x ↦ ‖dyadicDifference k f x‖ ^ 2) (dyadicCube (k + 1) m) volume := by
  set P := dyadicCube (k + 1) m
  let c : ℂ := ⨍ y in P, f y ∂volume
  have hc_eq : EqOn (dyadicExpectation (k + 1) f) (fun _ ↦ c) P :=
    fun x hx ↦ dyadicExpectation_eq_setAverage hx f
  let S : Finset (ι → ℤ) := (finite_subcubes k (k + 1) m).toFinset
  have hS (m' : ι → ℤ) : m' ∈ S ↔ dyadicCube k m' ⊆ P :=
    (finite_subcubes k (k + 1) m).mem_toFinset
  have hunion : P = ⋃ m' ∈ S, dyadicCube k m' := by
    dsimp only [P]; rw [dyadicCube_eq_biUnion_level (by omega : k ≤ k + 1) m]; ext x; simp [hS, P]
  refine ⟨?_, ?_, ?_⟩
  · rw [hunion]
    refine integrableOn_finset_iUnion.2 fun m' _ ↦
      (integrableOn_const (C := ⨍ y in dyadicCube k m', f y ∂volume)
        (hs := volume_dyadicCube_ne_top k m')).congr_fun
        (fun x hx ↦ (dyadicExpectation_eq_setAverage hx f).symm) (measurableSet_dyadicCube k m')
  · rw [hunion]
    refine integrableOn_finset_iUnion.2 fun m' _ ↦
      (integrableOn_const (C := ‖⨍ y in dyadicCube k m', f y ∂volume‖ ^ 2)
        (hs := volume_dyadicCube_ne_top k m')).congr_fun
        (fun x hx ↦ by dsimp only; rw [dyadicExpectation_eq_setAverage hx f])
        (measurableSet_dyadicCube k m')
  · rw [hunion]
    refine integrableOn_finset_iUnion.2 fun m' hm' ↦
      (integrableOn_const (C := ‖(⨍ y in dyadicCube k m', f y ∂volume) - c‖ ^ 2)
        (hs := volume_dyadicCube_ne_top k m')).congr_fun
        (fun x hx ↦ by
          dsimp only
          rw [dyadicDifference_def, dyadicExpectation_eq_setAverage hx f, hc_eq ((hS m').1 hm' hx)])
        (measurableSet_dyadicCube k m')

/-- For a measurable set `P` and `g` with `‖g‖²` integrable on `P`, the lower Lebesgue integral of
`‖g‖ₑ²` over `P` is `ENNReal.ofReal` of the Bochner integral of `‖g‖²`. -/
private theorem setLIntegral_enorm_sq_eq_ofReal {P : Set (ι → ℝ)} (hP : MeasurableSet P)
    {g : (ι → ℝ) → ℂ} (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) P volume) :
    ∫⁻ x in P, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in P, ‖g x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine setLIntegral_congr_fun hP fun x _ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]

private theorem setLIntegral_enorm_dyadicDifference_sq_add (k : ℤ) (m : ι → ℤ)
    {f : (ι → ℝ) → ℂ} (hf : IntegrableOn f (dyadicCube (k + 1) m) volume) :
    (∫⁻ x in dyadicCube (k + 1) m, ‖dyadicDifference k f x‖ₑ ^ 2) +
        (∫⁻ x in dyadicCube (k + 1) m, ‖dyadicExpectation (k + 1) f x‖ₑ ^ 2) =
      ∫⁻ x in dyadicCube (k + 1) m, ‖dyadicExpectation k f x‖ₑ ^ 2 := by
  let P := dyadicCube (k + 1) m
  let c : ℂ := ⨍ y in P, f y ∂volume
  have hc_eq : EqOn (dyadicExpectation (k + 1) f) (fun _ ↦ c) P :=
    fun x hx ↦ dyadicExpectation_eq_setAverage hx f
  have hP_meas : MeasurableSet P := measurableSet_dyadicCube (k + 1) m
  have hP_ne_top : volume P ≠ ∞ := volume_dyadicCube_ne_top (k + 1) m
  obtain ⟨hint_Ek, hint_Ek_sq, hint_diff_sq⟩ := integrableOn_dyadicExpectation_and_diff k m f
  -- Pointwise identity: `‖a - c‖² + ‖c‖² = ‖a‖² - 2 Re(conj c * (a - c))`.
  have hreal : (∫ x in P, ‖dyadicDifference k f x‖ ^ 2) + (∫ x in P, ‖c‖ ^ 2) =
      ∫ x in P, ‖dyadicExpectation k f x‖ ^ 2 := by
    have hpt : EqOn (fun x ↦ ‖dyadicDifference k f x‖ ^ 2 + ‖c‖ ^ 2)
        (fun x ↦ ‖dyadicExpectation k f x‖ ^ 2 -
          2 * (conj c * (dyadicExpectation k f x - c)).re) P := fun x hx ↦ by
      dsimp only
      rw [dyadicDifference_def, hc_eq hx]
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      simp only [hsq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    have hint_cross :
        IntegrableOn (fun x ↦ 2 * (conj c * (dyadicExpectation k f x - c)).re) P volume :=
      (Complex.reCLM.integrable_comp ((hint_Ek.sub (integrableOn_const hP_ne_top)).const_mul
        (conj c))).const_mul 2
    have hzero : ∫ x in P, (dyadicExpectation k f x - c) = 0 := by
      rw [integral_sub hint_Ek (integrableOn_const hP_ne_top),
        setIntegral_dyadicExpectation_eq (by omega : k ≤ k + 1) m hf, setIntegral_const]
      have hc_val : volume.real P • c = ∫ y in P, f y := by
        rw [show c = (volume.real P)⁻¹ • ∫ y in P, f y from setAverage_eq volume f P, smul_smul,
          Measure.real,
          mul_inv_cancel₀ (ENNReal.toReal_pos (volume_dyadicCube_pos (k + 1) m).ne' hP_ne_top).ne',
          one_smul]
      rw [hc_val, sub_self]
    have hcross_zero : ∫ x in P, 2 * (conj c * (dyadicExpectation k f x - c)).re = 0 := by
      rw [integral_const_mul,
        -- `Complex.reCLM` commutes with Bochner integration.
        show (∫ x in P, (conj c * (dyadicExpectation k f x - c)).re) =
          (∫ x in P, conj c * (dyadicExpectation k f x - c)).re from
            (Complex.reCLM.integral_comp_comm
              ((hint_Ek.sub (integrableOn_const hP_ne_top)).const_mul (conj c))),
        integral_const_mul, hzero, mul_zero, Complex.zero_re, mul_zero]
    rw [← integral_add hint_diff_sq (integrableOn_const hP_ne_top),
      setIntegral_congr_fun hP_meas hpt, integral_sub hint_Ek_sq hint_cross, hcross_zero, sub_zero]
  have h2 : ∫⁻ x in P, ‖dyadicExpectation (k + 1) f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in P, ‖c‖ ^ 2) :=
    (setLIntegral_congr_fun hP_meas fun x hx ↦
      congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) (hc_eq hx)).trans
      (setLIntegral_enorm_sq_eq_ofReal hP_meas (g := fun _ ↦ c) (integrableOn_const hP_ne_top))
  rw [setLIntegral_enorm_sq_eq_ofReal hP_meas hint_diff_sq, h2,
    setLIntegral_enorm_sq_eq_ofReal hP_meas hint_Ek_sq,
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _), hreal]

/-- **One-step Pythagorean identity on any coarser dyadic cube.** For `k < K` and `f` integrable on
`Q = dyadicCube K M`,
`∫⁻ x in Q, ‖D_k f x‖ₑ ^ 2 + ∫⁻ x in Q, ‖E_{k+1} f x‖ₑ ^ 2 = ∫⁻ x in Q, ‖E_k f x‖ₑ ^ 2`. -/
private theorem setLIntegral_enorm_dyadicDifference_sq_add_of_lt {k K : ℤ} (hkK : k < K)
    (M : ι → ℤ) {f : (ι → ℝ) → ℂ} (hf : IntegrableOn f (dyadicCube K M) volume) :
    (∫⁻ x in dyadicCube K M, ‖dyadicDifference k f x‖ₑ ^ 2) +
        (∫⁻ x in dyadicCube K M, ‖dyadicExpectation (k + 1) f x‖ₑ ^ 2) =
      ∫⁻ x in dyadicCube K M, ‖dyadicExpectation k f x‖ₑ ^ 2 := by
  let S : Set (ι → ℤ) := {m : ι → ℤ | dyadicCube (k + 1) m ⊆ dyadicCube K M}
  have hS_count : S.Countable := Set.to_countable _
  have hdisj : S.PairwiseDisjoint fun m ↦ dyadicCube (k + 1) m :=
    fun _ _ _ _ hne ↦ disjoint_dyadicCube.2 hne
  have hunion : dyadicCube K M = ⋃ m ∈ S, dyadicCube (k + 1) m :=
    dyadicCube_eq_biUnion_level (Int.add_one_le_iff.2 hkK) M
  rw [hunion,
    lintegral_biUnion hS_count (fun _ _ ↦ measurableSet_dyadicCube (k + 1) _) hdisj,
    lintegral_biUnion hS_count (fun _ _ ↦ measurableSet_dyadicCube (k + 1) _) hdisj,
    lintegral_biUnion hS_count (fun _ _ ↦ measurableSet_dyadicCube (k + 1) _) hdisj,
    ← tsum_add]
  congr 1; ext m
  exact setLIntegral_enorm_dyadicDifference_sq_add k m.val (hf.mono_set m.property)

/-- Jensen's inequality on a dyadic cube `Q = dyadicCube K M` for any finer level `k ≤ K`:
`∫⁻ x in Q, ‖dyadicExpectation k f x‖ₑ ^ 2 ≤ ∫⁻ x in Q, ‖f x‖ₑ ^ 2`. -/
private theorem setLIntegral_enorm_dyadicExpectation_sq_le {k K : ℤ} (hkK : k ≤ K) (M : ι → ℤ)
    (f : (ι → ℝ) → ℂ) :
    ∫⁻ x in dyadicCube K M, ‖dyadicExpectation k f x‖ₑ ^ 2 ≤
      ∫⁻ x in dyadicCube K M, ‖f x‖ₑ ^ 2 := by
  let S : Set (ι → ℤ) := {m : ι → ℤ | dyadicCube k m ⊆ dyadicCube K M}
  have hS_count : S.Countable := Set.to_countable _
  have hdisj : S.PairwiseDisjoint fun m ↦ dyadicCube k m :=
    fun _ _ _ _ hne ↦ disjoint_dyadicCube.2 hne
  have hunion : dyadicCube K M = ⋃ m ∈ S, dyadicCube k m := dyadicCube_eq_biUnion_level hkK M
  rw [hunion,
    lintegral_biUnion hS_count (fun _ _ ↦ measurableSet_dyadicCube k _) hdisj,
    lintegral_biUnion hS_count (fun _ _ ↦ measurableSet_dyadicCube k _) hdisj]
  refine tsum_le_tsum fun m ↦ ?_
  have hconst : EqOn (fun x ↦ ‖dyadicExpectation k f x‖ₑ ^ 2)
      (fun _ ↦ ‖⨍ y in dyadicCube k m.val, f y ∂volume‖ₑ ^ 2) (dyadicCube k m.val) :=
    fun x hx ↦ by dsimp only; rw [dyadicExpectation_eq_setAverage hx f]
  rw [setLIntegral_congr_fun (measurableSet_dyadicCube k m.val) hconst, setLIntegral_const]
  have hle : ‖⨍ y in dyadicCube k m.val, f y ∂volume‖ₑ ^ 2 ≤
      ⨍⁻ y in dyadicCube k m.val, ‖f y‖ₑ ^ 2 ∂volume := by
    have h1 := enorm_setAverage_le_setLAverage volume f (dyadicCube k m.val)
    have h2 : (⨍⁻ y in dyadicCube k m.val, ‖f y‖ₑ ∂volume) ^ (2 : ℝ) ≤
        ⨍⁻ y in dyadicCube k m.val, ‖f y‖ₑ ^ (2 : ℝ) ∂volume :=
      rpow_laverage_le_laverage_rpow (by norm_num)
    simp only [ENNReal.rpow_two] at h2
    exact (pow_le_pow_left h1 2).trans h2
  calc ‖⨍ y in dyadicCube k m.val, f y ∂volume‖ₑ ^ 2 * volume (dyadicCube k m.val)
      ≤ (⨍⁻ y in dyadicCube k m.val, ‖f y‖ₑ ^ 2 ∂volume) * volume (dyadicCube k m.val) :=
        mul_le_mul_of_nonneg_right hle zero_le
    _ = ∫⁻ y in dyadicCube k m.val, ‖f y‖ₑ ^ 2 := by
        rw [setLAverage_eq, ENNReal.div_mul_cancel (volume_dyadicCube_pos _ _).ne'
          (volume_dyadicCube_ne_top _ _)]

/-- **Local `L²` orthogonality on a dyadic cube.** For `f` integrable on `Q = dyadicCube K M`,
the sum of `∫⁻_Q ‖D_k f‖ₑ²` over all levels `k < K` is at most `∫⁻_Q ‖f‖ₑ²`. -/
private theorem sum_setLIntegral_enorm_dyadicDifference_sq_add (K : ℤ) (M : ι → ℤ)
    {f : (ι → ℝ) → ℂ} (hf : IntegrableOn f (dyadicCube K M) volume) (n : ℕ) :
    (∑ j ∈ Finset.range n,
        ∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - n + j) f x‖ₑ ^ 2) +
      (∫⁻ x in dyadicCube K M, ‖dyadicExpectation K f x‖ₑ ^ 2) =
    ∫⁻ x in dyadicCube K M, ‖dyadicExpectation (K - n) f x‖ₑ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift : ∀ j : ℕ, K - ((n + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) = K - (n : ℤ) + j :=
      fun j ↦ by omega
    calc (∑ j ∈ Finset.range (n + 1),
            ∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - ↑(n + 1) + j) f x‖ₑ ^ 2) +
          (∫⁻ x in dyadicCube K M, ‖dyadicExpectation K f x‖ₑ ^ 2)
        = (∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - ↑(n + 1)) f x‖ₑ ^ 2) +
            ((∑ j ∈ Finset.range n,
              ∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - n + j) f x‖ₑ ^ 2) +
              (∫⁻ x in dyadicCube K M, ‖dyadicExpectation K f x‖ₑ ^ 2)) := by
            rw [Finset.sum_range_succ', Nat.cast_zero, add_zero]
            simp_rw [hshift]
            ac_rfl
      _ = (∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - ↑(n + 1)) f x‖ₑ ^ 2) +
            (∫⁻ x in dyadicCube K M, ‖dyadicExpectation ((K - ↑(n + 1)) + 1) f x‖ₑ ^ 2) := by
            -- Shift the index by 1 to match the one-step orthogonality identity.
            rw [ih, show K - (n : ℤ) = (K - ((n + 1 : ℕ) : ℤ)) + 1 by omega]
      _ = ∫⁻ x in dyadicCube K M, ‖dyadicExpectation (K - ↑(n + 1)) f x‖ₑ ^ 2 :=
            setLIntegral_enorm_dyadicDifference_sq_add_of_lt (by omega) M hf

/-- **Cube-local `L²` orthogonality.** For `f` integrable on `Q = dyadicCube K M`, the squared
`L²(Q)` norms of the martingale differences `dyadicDifference k f` at levels `k < K` sum to at most
`∫⁻ x in Q, ‖f x‖ₑ ^ 2`. -/
theorem tsum_setLIntegral_enorm_dyadicDifference_sq_le (K : ℤ) (M : ι → ℤ) {f : (ι → ℝ) → ℂ}
    (hf : IntegrableOn f (dyadicCube K M) volume) :
    ∑' k : {k : ℤ // k < K}, ∫⁻ x in dyadicCube K M, ‖dyadicDifference k.val f x‖ₑ ^ 2 ≤
      ∫⁻ x in dyadicCube K M, ‖f x‖ₑ ^ 2 := by
  -- Embed each finite subset `s` of `{k | k < K}` into a contiguous block `[K - n, K)`.
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  by_cases hs : s.Nonempty
  · let a : ℤ := s.inf' hs Subtype.val
    have haK : a < K := by
      obtain ⟨k, _, hka⟩ := Finset.exists_mem_eq_inf' hs Subtype.val
      dsimp only [a]; rw [hka]; exact k.property
    let n : ℕ := (K - a).toNat
    have hn : K - (n : ℤ) = a := by dsimp only [n]; omega
    let φ : {k : ℤ // k < K} → ℕ := fun k ↦ (k.val - a).toNat
    have hφ_inj : Set.InjOn φ s := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 : a ≤ k₁.val := Finset.inf'_le Subtype.val hk₁
      have h2 : a ≤ k₂.val := Finset.inf'_le Subtype.val hk₂
      dsimp only [φ] at heq
      exact Subtype.ext (by omega)
    have hφ_maps : Set.MapsTo φ s (Finset.range n) := fun k hk ↦ by
      have h1 : a ≤ k.val := Finset.inf'_le Subtype.val hk
      have := k.property
      exact Finset.mem_range.2 (by dsimp only [φ, n]; omega)
    have hsub : ∑ k ∈ s, ∫⁻ x in dyadicCube K M, ‖dyadicDifference k.val f x‖ₑ ^ 2 ≤
        ∑ j ∈ Finset.range n,
          ∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - n + j) f x‖ₑ ^ 2 := by
      calc ∑ k ∈ s, ∫⁻ x in dyadicCube K M, ‖dyadicDifference k.val f x‖ₑ ^ 2
          = ∑ k ∈ s, ∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - n + φ k) f x‖ₑ ^ 2 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have h1 : a ≤ k.val := Finset.inf'_le Subtype.val hk
            have heq : K - (n : ℤ) + (φ k : ℤ) = k.val := by dsimp only [φ]; omega
            rw [heq]
        _ = ∑ j ∈ s.image φ,
              ∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - n + j) f x‖ₑ ^ 2 :=
            (Finset.sum_image (f := fun j : ℕ ↦
              ∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - n + j) f x‖ₑ ^ 2) hφ_inj).symm
        _ ≤ ∑ j ∈ Finset.range n,
              ∫⁻ x in dyadicCube K M, ‖dyadicDifference (K - n + j) f x‖ₑ ^ 2 :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hφ_maps)
    exact hsub.trans
      ((le_self_add.trans_eq (sum_setLIntegral_enorm_dyadicDifference_sq_add K M hf n)).trans
      (setLIntegral_enorm_dyadicExpectation_sq_le (by omega : K - (n : ℤ) ≤ K) M f))
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.sum_empty]
    exact zero_le

/-- **Global `L²` orthogonality of dyadic martingale differences.** For every locally integrable
`f : (ι → ℝ) → ℂ`, `∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k f x‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem tsum_lintegral_enorm_dyadicDifference_sq_le {f : (ι → ℝ) → ℂ}
    (hf : LocallyIntegrable f volume) :
    ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k f x‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  -- Lift the cube-wise Pythagorean identity and Jensen bound to ℝⁿ by summing over cubes.
  have hglobal_step (k : ℤ) :
      (∫⁻ x, ‖dyadicDifference k f x‖ₑ ^ 2) + (∫⁻ x, ‖dyadicExpectation (k + 1) f x‖ₑ ^ 2) =
        ∫⁻ x, ‖dyadicExpectation k f x‖ₑ ^ 2 := by
    rw [lintegral_eq_tsum_dyadicCube (k + 1), lintegral_eq_tsum_dyadicCube (k + 1),
      lintegral_eq_tsum_dyadicCube (k + 1), ← tsum_add]
    congr 1; ext m
    exact setLIntegral_enorm_dyadicDifference_sq_add k m
      ((hf.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
        (dyadicCube_subset_closedBall (k + 1) m))
  have hglobal_jensen (k : ℤ) : ∫⁻ x, ‖dyadicExpectation k f x‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [lintegral_eq_tsum_dyadicCube k, lintegral_eq_tsum_dyadicCube k]
    exact tsum_le_tsum fun m ↦ setLIntegral_enorm_dyadicExpectation_sq_le le_rfl m f
  have htel (a : ℤ) (n : ℕ) :
      (∑ j ∈ Finset.range n, ∫⁻ x, ‖dyadicDifference (a + j) f x‖ₑ ^ 2) +
        (∫⁻ x, ‖dyadicExpectation (a + n) f x‖ₑ ^ 2) = ∫⁻ x, ‖dyadicExpectation a f x‖ₑ ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, Nat.cast_add, Nat.cast_one, ← add_assoc a n 1,
        hglobal_step (a + n), ih]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  by_cases hs : s.Nonempty
  · let a : ℤ := s.min' hs
    let b : ℤ := s.max' hs
    let n : ℕ := (b - a + 1).toNat
    let φ : ℤ → ℕ := fun k ↦ (k - a).toNat
    have hφ_inj : Set.InjOn φ s := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have := Finset.min'_le s k₁ hk₁; have := Finset.min'_le s k₂ hk₂
      dsimp only [φ] at heq; omega
    have hφ_maps : Set.MapsTo φ s (Finset.range n) := fun k hk ↦ by
      have := Finset.min'_le s k hk; have := Finset.le_max' s k hk
      exact Finset.mem_range.2 (by dsimp only [φ, n]; omega)
    have hsub : ∑ k ∈ s, ∫⁻ x, ‖dyadicDifference k f x‖ₑ ^ 2 ≤
        ∑ j ∈ Finset.range n, ∫⁻ x, ‖dyadicDifference (a + j) f x‖ₑ ^ 2 := by
      calc ∑ k ∈ s, ∫⁻ x, ‖dyadicDifference k f x‖ₑ ^ 2
          = ∑ k ∈ s, ∫⁻ x, ‖dyadicDifference (a + φ k) f x‖ₑ ^ 2 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have h1 : a ≤ k := Finset.min'_le s k hk
            have heq : a + (φ k : ℤ) = k := by dsimp only [φ]; omega
            rw [heq]
        _ = ∑ j ∈ s.image φ, ∫⁻ x, ‖dyadicDifference (a + j) f x‖ₑ ^ 2 :=
            (Finset.sum_image (f := fun j : ℕ ↦
              ∫⁻ x, ‖dyadicDifference (a + j) f x‖ₑ ^ 2) hφ_inj).symm
        _ ≤ ∑ j ∈ Finset.range n, ∫⁻ x, ‖dyadicDifference (a + j) f x‖ₑ ^ 2 :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hφ_maps)
    exact hsub.trans ((le_self_add.trans_eq (htel a n)).trans (hglobal_jensen a))
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.sum_empty]
    exact zero_le

/-- **Carleson packing of `|D_k b|²`.** If `b : (ι → ℝ) → ℂ` is locally integrable and satisfies
`‖b x‖ ≤ M` almost everywhere, then the weights
`a(j, m) = ∫⁻ x in dyadicCube j m, ‖dyadicDifference (j - 1) b x‖ₑ ^ 2` satisfy the dyadic
Carleson packing condition with constant `ENNReal.ofReal M ^ 2`. -/
theorem carleson_lintegral_enorm_dyadicDifference_sq {b : (ι → ℝ) → ℂ}
    (hb_loc : LocallyIntegrable b volume) {M : ℝ} (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    (K : ℤ) (m₀ : ι → ℤ) :
    ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
        ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := by
  -- Group subcubes `q = (j, m)` by their level `j ≤ K`, writing `k = j - 1 < K`.
  let e : {q : ℤ × (ι → ℤ) // q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀} ≃
      Σ k : {k : ℤ // k < K}, {m : ι → ℤ // dyadicCube (k.val + 1) m ⊆ dyadicCube K m₀} :=
    { toFun := fun q ↦ ⟨⟨q.val.1 - 1, by omega⟩, ⟨q.val.2, by
        simpa [sub_add_cancel] using q.property.2⟩⟩
      invFun := fun ⟨k, m⟩ ↦ ⟨(k.val + 1, m.val), by omega, m.property⟩
      left_inv := fun ⟨⟨j, m⟩, hj, hm⟩ ↦ by simp [sub_add_cancel]
      right_inv := fun ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ ↦ by
        refine Sigma.ext (by simp) ?_
        exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2 rfl }
  have hgroup :
      ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
          ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 =
        ∑' k : {k : ℤ // k < K},
          ∫⁻ x in dyadicCube K m₀, ‖dyadicDifference k.val b x‖ₑ ^ 2 := by
    have h1 : ∑' q : {q : ℤ × (ι → ℤ) // q.1 ≤ K ∧ dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
          ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 =
        ∑' p : (Σ k : {k : ℤ // k < K},
            {m : ι → ℤ // dyadicCube (k.val + 1) m ⊆ dyadicCube K m₀}),
          ∫⁻ x in dyadicCube (p.1.val + 1) p.2.val, ‖dyadicDifference p.1.val b x‖ₑ ^ 2 := by
      rw [← e.tsum_eq]
      congr 1; ext q; simp [e, sub_add_cancel]
    rw [h1, tsum_sigma']
    congr 1; ext k
    have hunion : dyadicCube K m₀ =
        ⋃ m ∈ {m : ι → ℤ | dyadicCube (k.val + 1) m ⊆ dyadicCube K m₀},
          dyadicCube (k.val + 1) m :=
      dyadicCube_eq_biUnion_level (Int.add_one_le_iff.2 k.property) m₀
    have hdisj : {m : ι → ℤ | dyadicCube (k.val + 1) m ⊆ dyadicCube K m₀}.PairwiseDisjoint
        fun m ↦ dyadicCube (k.val + 1) m :=
      fun _ _ _ _ hne ↦ disjoint_dyadicCube.2 hne
    conv_rhs => rw [hunion, lintegral_biUnion (Set.to_countable _)
      (fun _ _ ↦ measurableSet_dyadicCube (k.val + 1) _) hdisj]
    rfl
  rw [hgroup]
  have hint_Q : IntegrableOn b (dyadicCube K m₀) volume :=
    (hb_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      (dyadicCube_subset_closedBall K m₀)
  refine (tsum_setLIntegral_enorm_dyadicDifference_sq_le K m₀ hint_Q).trans ?_
  calc ∫⁻ x in dyadicCube K m₀, ‖b x‖ₑ ^ 2
      ≤ ∫⁻ _ in dyadicCube K m₀, ENNReal.ofReal M ^ 2 := by
        refine setLIntegral_mono_ae' (measurableSet_dyadicCube K m₀) ?_
        filter_upwards [hb_norm] with x hx _
        refine pow_le_pow_left ?_ 2
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hx
    _ = ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := setLIntegral_const _ _

end Orthogonality

section AdaptedAverage

/-- The **level-`k` adapted dyadic average** of `f : (ι → ℝ) → ℂ` with respect to `b`:
`E_k^b f = E_k(b f) / E_k b`. -/
noncomputable def adaptedDyadicAverage (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    ℂ :=
  dyadicExpectation k (fun y ↦ b y * f y) x / dyadicExpectation k b x

theorem adaptedDyadicAverage_def (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    adaptedDyadicAverage b k f x =
      dyadicExpectation k (fun y ↦ b y * f y) x / dyadicExpectation k b x :=
  (rfl)

@[simp]
theorem adaptedDyadicAverage_zero (b : (ι → ℝ) → ℂ) (k : ℤ) (x : ι → ℝ) :
    adaptedDyadicAverage b k 0 x = 0 := by
  simp [adaptedDyadicAverage_def]

@[simp]
theorem adaptedDyadicAverage_const {b : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (hb : dyadicExpectation k b x ≠ 0) (c : ℂ) :
    adaptedDyadicAverage b k (fun _ ↦ c) x = c := by
  rw [adaptedDyadicAverage_def,
    -- Rewrite pointwise multiplication by the constant `c` as scalar multiplication.
    show (fun y ↦ b y * c) = fun y ↦ c • b y by ext y; simp [mul_comm],
    dyadicExpectation_smul, smul_eq_mul, mul_div_cancel_right₀ c hb]

/-- The **level-`k` adapted dyadic difference** `D_k^b f = E_k^b f - E_{k+1}^b f`. -/
noncomputable def adaptedDyadicDifference (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    ℂ :=
  adaptedDyadicAverage b k f x - adaptedDyadicAverage b (k + 1) f x

theorem adaptedDyadicDifference_def (b : (ι → ℝ) → ℂ) (k : ℤ) (f : (ι → ℝ) → ℂ) (x : ι → ℝ) :
    adaptedDyadicDifference b k f x =
      adaptedDyadicAverage b k f x - adaptedDyadicAverage b (k + 1) f x :=
  (rfl)

@[simp]
theorem adaptedDyadicDifference_zero (b : (ι → ℝ) → ℂ) (k : ℤ) (x : ι → ℝ) :
    adaptedDyadicDifference b k 0 x = 0 := by
  simp [adaptedDyadicDifference_def]

/-- If `δ ≤ (b x).re` almost everywhere and `b` is locally integrable, then every dyadic average
of `b` satisfies `δ ≤ (dyadicExpectation k b x).re`. -/
theorem le_re_dyadicExpectation_of_accretive {b : (ι → ℝ) → ℂ} (hb_loc : LocallyIntegrable b volume)
    {δ : ℝ} (hb_re : ∀ᵐ x, δ ≤ (b x).re) (k : ℤ) (x : ι → ℝ) :
    δ ≤ (dyadicExpectation k b x).re := by
  let Q := dyadicCube k (dyadicIndex k x)
  have hQ_pos : 0 < volume.real Q :=
    ENNReal.toReal_pos (volume_dyadicCube_pos _ _).ne' (volume_dyadicCube_ne_top _ _)
  have hint : IntegrableOn b Q volume :=
    (hb_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      (dyadicCube_subset_closedBall _ _)
  have hre : (dyadicExpectation k b x).re = ⨍ y in Q, (b y).re ∂volume := by
    rw [dyadicExpectation_def, setAverage_eq, setAverage_eq, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul,
      -- `Complex.reCLM` commutes with Bochner integration.
      show (∫ y in Q, b y).re = ∫ y in Q, (b y).re from
        (Complex.reCLM.integral_comp_comm hint).symm]
  rw [hre, setAverage_eq, smul_eq_mul, Measure.real]
  have hle : volume.real Q * δ ≤ ∫ y in Q, (b y).re := by
    calc volume.real Q * δ = ∫ _ in Q, δ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Q, (b y).re := setIntegral_mono_ae_restrict
          (integrableOn_const (volume_dyadicCube_ne_top _ _)) (Complex.reCLM.integrable_comp hint)
          (ae_restrict_of_ae hb_re)
  exact (le_inv_mul_iff₀ hQ_pos).2 (by simpa [Measure.real] using hle)

/-- Consequently, `δ ≤ ‖dyadicExpectation k b x‖` for an accretive `b`. -/
theorem le_norm_dyadicExpectation_of_accretive {b : (ι → ℝ) → ℂ}
    (hb_loc : LocallyIntegrable b volume)
    {δ : ℝ} (hb_re : ∀ᵐ x, δ ≤ (b x).re) (k : ℤ) (x : ι → ℝ) :
    δ ≤ ‖dyadicExpectation k b x‖ :=
  (le_re_dyadicExpectation_of_accretive hb_loc hb_re k x).trans (Complex.re_le_norm _)

/-- **Algebraic splitting of `D_k^b f`.** Whenever `E_k b x ≠ 0` and `E_{k+1} b x ≠ 0`,
`D_k^b f x = D_k(b f) x / E_k b x - E_{k+1}(b f) x * D_k b x / (E_k b x * E_{k+1} b x)`. -/
theorem adaptedDyadicDifference_eq_sub {b : (ι → ℝ) → ℂ} {k : ℤ} {x : ι → ℝ}
    (h1 : dyadicExpectation k b x ≠ 0) (h2 : dyadicExpectation (k + 1) b x ≠ 0) (f : (ι → ℝ) → ℂ) :
    adaptedDyadicDifference b k f x =
      dyadicDifference k (fun y ↦ b y * f y) x / dyadicExpectation k b x -
        dyadicExpectation (k + 1) (fun y ↦ b y * f y) x * dyadicDifference k b x /
          (dyadicExpectation k b x * dyadicExpectation (k + 1) b x) := by
  simp only [adaptedDyadicDifference_def, adaptedDyadicAverage_def, dyadicDifference_def]
  field_simp [h1, h2]
  ring

/-- Pointwise bound for `‖D_k^b f‖ₑ²` from the algebraic splitting. -/
private theorem enorm_adaptedDyadicDifference_sq_le {b : (ι → ℝ) → ℂ}
    (hb_loc : LocallyIntegrable b volume) {δ : ℝ} (hδ : 0 < δ) (hb_re : ∀ᵐ x, δ ≤ (b x).re)
    (f : (ι → ℝ) → ℂ) (k : ℤ) (x : ι → ℝ) :
    ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal δ⁻¹ ^ 2 * ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2 +
        2 * ENNReal.ofReal δ⁻¹ ^ 4 *
          (‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
            ‖dyadicDifference k b x‖ₑ ^ 2) := by
  have h1 : δ ≤ ‖dyadicExpectation k b x‖ := le_norm_dyadicExpectation_of_accretive hb_loc hb_re k x
  have h2 : δ ≤ ‖dyadicExpectation (k + 1) b x‖ :=
    le_norm_dyadicExpectation_of_accretive hb_loc hb_re (k + 1) x
  rw [adaptedDyadicDifference_eq_sub (norm_pos_iff.1 (hδ.trans_le h1))
    (norm_pos_iff.1 (hδ.trans_le h2)) f]
  set u := dyadicDifference k (fun y ↦ b y * f y) x
  set v := dyadicExpectation (k + 1) (fun y ↦ b y * f y) x * dyadicDifference k b x
  have hu : ‖u / dyadicExpectation k b x‖ ≤ δ⁻¹ * ‖u‖ := by
    rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ h1) (norm_nonneg _)
  have hv : ‖v / (dyadicExpectation k b x * dyadicExpectation (k + 1) b x)‖ ≤ δ⁻¹ ^ 2 * ‖v‖ := by
    rw [norm_div, norm_mul, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [sq, ← mul_inv, norm_mul]
    exact inv_anti₀ (mul_pos hδ hδ) (mul_le_mul h1 h2 hδ.le (norm_nonneg _))
  have hreal : ‖u / dyadicExpectation k b x -
        v / (dyadicExpectation k b x * dyadicExpectation (k + 1) b x)‖ ^ 2 ≤
      2 * δ⁻¹ ^ 2 * ‖u‖ ^ 2 + 2 * δ⁻¹ ^ 4 * ‖v‖ ^ 2 := by
    have htri := (norm_sub_le _ _).trans (add_le_add hu hv)
    calc _ ≤ (δ⁻¹ * ‖u‖ + δ⁻¹ ^ 2 * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * (δ⁻¹ * ‖u‖) ^ 2 + 2 * (δ⁻¹ ^ 2 * ‖v‖) ^ 2 := by
          nlinarith [sq_nonneg (δ⁻¹ * ‖u‖ - δ⁻¹ ^ 2 * ‖v‖)]
      _ = _ := by ring
  have hnorm_enorm (z : ℂ) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
  rw [hnorm_enorm, hnorm_enorm u,
    -- `eNorm` is multiplicative on `ℂ`, so pull out the product square.
    show ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2 =
      ENNReal.ofReal ‖v‖ ^ 2 by
        rw [← mul_pow, ← eNorm_mul, hnorm_enorm],
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (inv_nonneg.2 hδ.le),
    ← ENNReal.ofReal_pow (inv_nonneg.2 hδ.le), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Carleson-embedding bound for the cross term `∑_k ∫⁻ ‖E_{k+1}(b f)‖ₑ² ‖D_k b‖ₑ²`. -/
private theorem lintegral_eNorm_mul_sq_le {b f : (ι → ℝ) → ℂ} {M : ℝ}
    (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M) :
    ∫⁻ x, ‖b x * f x‖ₑ ^ 2 ≤ ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  calc ∫⁻ x, ‖b x * f x‖ₑ ^ 2
      ≤ ∫⁻ x, ENNReal.ofReal M ^ 2 * ‖f x‖ₑ ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hb_norm] with x hx
        rw [eNorm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left (eNorm_le_ofReal_of_norm_le hx) 2) zero_le
    _ = ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := lintegral_const_mul' _ _ (by simp)

private theorem tsum_lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le
    {b f : (ι → ℝ) → ℂ} (hb_loc : LocallyIntegrable b volume)
    (hbf_loc : LocallyIntegrable (fun y ↦ b y * f y) volume)
    {M : ℝ} (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M) :
    ∑' k : ℤ, ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let a : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦
    ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2
  have hcarleson : ∑' q : ℤ × (ι → ℤ),
      a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖b x * f x‖ₑ ∂volume) ^ 2 ≤
      4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖b x * f x‖ₑ ^ 2 :=
    tsum_mul_setLAverage_sq_le (carleson_lintegral_enorm_dyadicDifference_sq hb_loc hb_norm)
      hbf_loc.aestronglyMeasurable.eNorm
  have hlevel (k : ℤ) : ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      ∑' m : ι → ℤ, a (k + 1, m) *
        (⨍⁻ x in dyadicCube (k + 1) m, ‖b x * f x‖ₑ ∂volume) ^ 2 := by
    -- Decompose the integral over level `k + 1` dyadic cubes.
    rw [lintegral_eq_tsum_dyadicCube (k + 1)]
    refine tsum_le_tsum fun m ↦ ?_
    have hfin : ⨍⁻ y in dyadicCube (k + 1) m, ‖b y * f y‖ₑ ∂volume ≠ ∞ := by
      rw [setLAverage_eq]
      exact ENNReal.div_ne_top
        ((hbf_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
          (dyadicCube_subset_closedBall (k + 1) m)).2.ne (volume_dyadicCube_pos _ _).ne'
    calc ∫⁻ x in dyadicCube (k + 1) m,
          ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2
        ≤ ∫⁻ x in dyadicCube (k + 1) m,
            (⨍⁻ y in dyadicCube (k + 1) m, ‖b y * f y‖ₑ ∂volume) ^ 2 *
              ‖dyadicDifference k b x‖ₑ ^ 2 := by
          refine setLIntegral_mono' (measurableSet_dyadicCube (k + 1) m) fun x hx ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left (enorm_dyadicExpectation_le_setLAverage (k + 1) _ hx) 2) zero_le
      _ = (⨍⁻ y in dyadicCube (k + 1) m, ‖b y * f y‖ₑ ∂volume) ^ 2 * a (k + 1, m) := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hfin)]; simp [a]
      _ = a (k + 1, m) * (⨍⁻ y in dyadicCube (k + 1) m, ‖b y * f y‖ₑ ∂volume) ^ 2 :=
          mul_comm _ _
  have hrewrite : ∑' k : ℤ, ∫⁻ x,
        ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      ∑' q : ℤ × (ι → ℤ), a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖b x * f x‖ₑ ∂volume) ^ 2 := by
    calc _ ≤ ∑' k : ℤ, ∑' m : ι → ℤ,
            a (k + 1, m) * (⨍⁻ x in dyadicCube (k + 1) m, ‖b x * f x‖ₑ ∂volume) ^ 2 :=
          tsum_le_tsum hlevel
      _ = ∑' j : ℤ, ∑' m : ι → ℤ,
            a (j, m) * (⨍⁻ x in dyadicCube j m, ‖b x * f x‖ₑ ∂volume) ^ 2 :=
          (Equiv.addRight (1 : ℤ)).tsum_eq fun j ↦
            ∑' m : ι → ℤ, a (j, m) * (⨍⁻ x in dyadicCube j m, ‖b x * f x‖ₑ ∂volume) ^ 2
      _ = ∑' q : ℤ × (ι → ℤ),
            a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖b x * f x‖ₑ ∂volume) ^ 2 :=
          (tsum_prod' (f := fun q : ℤ × (ι → ℤ) ↦
            a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖b x * f x‖ₑ ∂volume) ^ 2)).symm
  have hbf_sq := lintegral_eNorm_mul_sq_le (f := f) hb_norm
  calc _ ≤ 4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖b x * f x‖ₑ ^ 2 := hrewrite.trans hcarleson
    _ ≤ 4 * ENNReal.ofReal M ^ 2 * (ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2) :=
        mul_le_mul_of_nonneg_left hbf_sq zero_le
    _ = 4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by ring

/-- If `b` is locally integrable with `‖b x‖ ≤ M` almost everywhere and `f` is locally integrable,
then `b * f` is locally integrable. -/
private theorem locallyIntegrable_mul_of_ae_norm_le {b f : (ι → ℝ) → ℂ} {M : ℝ}
    (hb_loc : LocallyIntegrable b volume) (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    (hf_loc : LocallyIntegrable f volume) :
    LocallyIntegrable (fun y ↦ b y * f y) volume := fun x ↦ by
  obtain ⟨s, hs, hfs⟩ := hf_loc x
  refine ⟨s, hs, (hfs.norm.const_mul M).mono'
    (hb_loc.aestronglyMeasurable.mul hf_loc.aestronglyMeasurable).restrict ?_⟩
  filter_upwards [ae_restrict_of_ae hb_norm] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- **Adapted dyadic square function bound** (McIntosh–Meyer, 1985). Let `b : (ι → ℝ) → ℂ` be
locally integrable with `δ ≤ (b x).re` and `‖b x‖ ≤ M` almost everywhere, for `0 < δ`. Then for
every locally integrable `f : (ι → ℝ) → ℂ`,
`∑' k : ℤ, ∫⁻ x, ‖D_k^b f x‖ₑ ^ 2 ≤ (2 * (M / δ)² + 8 * (M / δ)⁴) * ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem tsum_lintegral_enorm_adaptedDyadicDifference_sq_le {b : (ι → ℝ) → ℂ}
    (hb_loc : LocallyIntegrable b volume) {δ M : ℝ} (hδ : 0 < δ)
    (hb_re : ∀ᵐ x, δ ≤ (b x).re) (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    {f : (ι → ℝ) → ℂ} (hf_loc : LocallyIntegrable f volume) :
    ∑' k : ℤ, ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (M / δ) ^ 2 + 8 * (M / δ) ^ 4) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  -- Split D_k^b f into a D_k(b f) term and a Carleson term, then sum both square functions.
  have hM : 0 ≤ M := by
    obtain ⟨x, hx1, hx2⟩ := (hb_re.and hb_norm).exists
    exact hδ.le.trans ((hx1.trans (Complex.re_le_norm _)).trans hx2)
  have hbf_loc := locallyIntegrable_mul_of_ae_norm_le hb_loc hb_norm hf_loc
  have hterm1 : ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    refine (tsum_lintegral_enorm_dyadicDifference_sq_le hbf_loc).trans ?_
    calc ∫⁻ x, ‖b x * f x‖ₑ ^ 2
        ≤ ∫⁻ x, ENNReal.ofReal M ^ 2 * ‖f x‖ₑ ^ 2 := by
          refine lintegral_mono_ae ?_
          filter_upwards [hb_norm] with x hx; rw [eNorm_mul, mul_pow]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left ?_ 2) zero_le
          rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := lintegral_const_mul' _ _ (by simp)
  have hterm2 :=
    tsum_lintegral_enorm_dyadicExpectation_mul_dyadicDifference_sq_le hb_loc hbf_loc hb_norm
  have hstep (k : ℤ) : ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      (2 * ENNReal.ofReal δ⁻¹ ^ 2 *
          ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2) +
        (2 * ENNReal.ofReal δ⁻¹ ^ 4 *
          ∫⁻ x, ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
            ‖dyadicDifference k b x‖ₑ ^ 2) := by
    refine (lintegral_mono (enorm_adaptedDyadicDifference_sq_le hb_loc hδ hb_re f k)).trans ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by finiteness),
      lintegral_const_mul' _ _ (by finiteness)]
  calc ∑' k : ℤ, ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2
      ≤ ∑' k : ℤ, ((2 * ENNReal.ofReal δ⁻¹ ^ 2 *
            ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2) +
          (2 * ENNReal.ofReal δ⁻¹ ^ 4 *
            ∫⁻ x, ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
              ‖dyadicDifference k b x‖ₑ ^ 2)) := tsum_le_tsum hstep
    _ = (2 * ENNReal.ofReal δ⁻¹ ^ 2 *
            ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k (fun y ↦ b y * f y) x‖ₑ ^ 2) +
          (2 * ENNReal.ofReal δ⁻¹ ^ 4 *
            ∑' k : ℤ, ∫⁻ x, ‖dyadicExpectation (k + 1) (fun y ↦ b y * f y) x‖ₑ ^ 2 *
              ‖dyadicDifference k b x‖ₑ ^ 2) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ (2 * ENNReal.ofReal δ⁻¹ ^ 2 * (ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2)) +
          (2 * ENNReal.ofReal δ⁻¹ ^ 4 * (4 * ENNReal.ofReal M ^ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 zero_le)
          (mul_le_mul_of_nonneg_left hterm2 zero_le)
    _ = ENNReal.ofReal (2 * (M / δ) ^ 2 + 8 * (M / δ) ^ 4) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (div_nonneg hM hδ.le), ENNReal.ofReal_pow (div_nonneg hM hδ.le),
          div_eq_mul_inv, ENNReal.ofReal_mul hM, mul_pow, mul_pow, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_ofNat]
        ring

end AdaptedAverage

end TauCeti
