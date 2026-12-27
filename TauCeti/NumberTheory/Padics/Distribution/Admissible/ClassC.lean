/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Admissible.Basic
public import TauCeti.NumberTheory.Padics.Distribution.Amice.ClassC

/-!
# Distributions of order `r` are the continuous functionals on `C^r`

Let `K` be a complete ultrametric nontrivially normed field with a contractive `ℤ_p`-algebra
structure, and `r ≥ 0`. Every locally analytic function on `ℤ_p` is of class `C^r`
(`TauCeti.LocallyAnalytic.toClassC`), so a continuous linear functional `L` on the Banach space
`C^r(ℤ_p, K)` restricts to a locally analytic distribution
`TauCeti.LocallyAnalyticDistribution.ofClassCDual r L`. Colmez defines the distributions of order
`r` as those arising in this way, and this file identifies them with the `r`-admissible
distributions `TauCeti.LocallyAnalyticDistribution.admissible p K r`, those whose stage seminorms
grow like `‖μ‖_{LA_h} = O(p ^ (r h))`:

`D_r(ℤ_p, K) = C^r(ℤ_p, K)′`.

The restriction is injective, so a distribution of order `r` extends to `C^r` in exactly one way,
and its image is the space of `r`-admissible distributions. The two inclusions come from the two
estimates on either side:

* the inclusion of the stage `LA_h` into `C^r` has norm `O(p ^ (r h))`, uniformly in `h`
  (`TauCeti.AnalyticStage.exists_norm_toClassC_le`), so a restriction is `r`-admissible;
* the moments `bₙ = μ(x ↦ (x choose n))` of an `r`-admissible distribution satisfy
  `‖bₙ‖ = O(p ^ (r ℓ(n)))`, where `ℓ(n)` is the number of base-`p` digits of `n`, and this is
  exactly what makes `f ↦ ∑ₙ aₙ(f) bₙ` a continuous functional on `C^r`, in the Mahler
  coefficients `aₙ(f)` of `f` (`TauCeti.ClassC.ofMahlerMoments`). Both functionals have the same
  moments, so the distribution is its restriction.

The norm of a functional `L` on `C^r` is read off its moments:
`‖L‖ = supₙ ‖bₙ‖ / p ^ (r ℓ(n))`, which is Colmez's isometry between `D_r` and the power series
`∑ bₙ Tⁿ` with `v_p(bₙ) + r ℓ(n)` bounded below.

## Main definitions

* `TauCeti.LocallyAnalyticDistribution.ofClassCDual r`: the restriction of a continuous linear
  functional on `C^r(ℤ_p, K)` to the locally analytic functions.
* `TauCeti.LocallyAnalyticDistribution.classCDualEquiv r`: the linear equivalence between the
  continuous dual of `C^r(ℤ_p, K)` and the `r`-admissible distributions.

## Main results

* `TauCeti.LocallyAnalyticDistribution.range_ofClassCDual`: the restrictions of the functionals on
  `C^r` are exactly the `r`-admissible distributions.
* `TauCeti.LocallyAnalyticDistribution.mem_admissible_iff_exists_classC_extension`: a distribution
  is `r`-admissible exactly when it extends to a continuous linear functional on `C^r`.
* `TauCeti.LocallyAnalyticDistribution.ofClassCDual_injective`: the extension is unique.
* `TauCeti.LocallyAnalyticDistribution.opNorm_eq_iSup_norm_coeff_amiceTransform_ofClassCDual`: the
  norm of a functional on `C^r` is `supₙ ‖bₙ‖ / p ^ (r ℓ(n))` in its moments `bₙ`.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.3.1,
  Theorem II.3.2(i) and Proposition II.3.3.
-/

public noncomputable section

open scoped NNReal

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace LocallyAnalyticDistribution

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

variable (r : ℝ≥0)

/-- The restriction of a continuous linear functional on `C^r(ℤ_p, K)` to the locally analytic
functions, which are of class `C^r`. It is continuous on every analytic stage `LA_h(K)`, since the
stage embeds continuously into `C^r` (`TauCeti.AnalyticStage.toClassC`). -/
def ofClassCDual : (ClassC p K r →L[K] K) →ₗ[K] LocallyAnalyticDistribution p K where
  toFun L := ⟨(L : ClassC p K r →ₗ[K] K) ∘ₗ LocallyAnalytic.toClassC K r,
    mem_iff.2 fun h ↦ (L ∘L AnalyticStage.toClassC (h := h) K r).continuous.congr fun c ↦ by
      simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {r}

/-- The restriction of a functional on `C^r` takes the value `L f` on a locally analytic `f`. -/
@[simp]
theorem coe_ofClassCDual_apply (L : ClassC p K r →L[K] K) (f : LocallyAnalytic p K K) :
    (ofClassCDual r L : Module.Dual K (LocallyAnalytic p K K)) f =
      L (LocallyAnalytic.toClassC K r f) :=
  (rfl)

/-- On the analytic stage `LA_h(K)`, the restriction of a functional on `C^r` is its composition
with the inclusion `LA_h(K) → C^r(ℤ_p, K)`. -/
@[simp]
theorem stage_ofClassCDual (L : ClassC p K r →L[K] K) (h : ℕ) :
    stage h (ofClassCDual r L) = L ∘L AnalyticStage.toClassC K r := by
  ext c
  simp

/-- The moments of the restriction of a functional `L` on `C^r` are its values on the Mahler terms
`x ↦ (x choose n)`. -/
theorem coeff_amiceTransform_ofClassCDual (L : ClassC p K r →L[K] K) (n : ℕ) :
    (amiceTransform (ofClassCDual r L)).coeff n = L (ClassC.mahlerTerm r 1 n) := by
  simp

/-- **The norm of a functional on `C^r` in its moments.** A continuous linear functional on
`C^r(ℤ_p, K)` has norm `supₙ ‖bₙ‖ / p ^ (r ℓ(n))`, where `bₙ` are the moments of its restriction
to the locally analytic functions and `ℓ(n)` is the number of base-`p` digits of `n`. -/
theorem opNorm_eq_iSup_norm_coeff_amiceTransform_ofClassCDual (L : ClassC p K r →L[K] K) :
    ‖L‖ = ⨆ n, ‖(amiceTransform (ofClassCDual r L)).coeff n‖ / ClassC.weight p r n := by
  simpa using ClassC.opNorm_eq_iSup_norm_apply_mahlerTerm_div_weight L

variable (r) in
/-- **A distribution extends to `C^r` in at most one way.** A continuous linear functional on
`C^r(ℤ_p, K)` is determined by its restriction to the locally analytic functions. -/
theorem ofClassCDual_injective : Function.Injective (ofClassCDual (p := p) (K := K) r) :=
  fun L L' hLL' ↦ ClassC.continuousLinearMap_ext_mahlerTerm fun n ↦ by
    simpa using congr(PowerSeries.coeff n (amiceTransform $hLL'))

/-- **A distribution that extends to `C^r` is `r`-admissible**: its stage seminorms are
`O(p ^ (r h))`, because the inclusion of `LA_h(K)` into `C^r(ℤ_p, K)` has norm `O(p ^ (r h))`. -/
theorem ofClassCDual_mem_admissible (L : ClassC p K r →L[K] K) :
    ofClassCDual r L ∈ admissible p K r := by
  obtain ⟨B, hB⟩ := AnalyticStage.exists_norm_toClassC_le p K K r
  refine mem_admissible_iff.2 ⟨‖L‖ * max B 0, fun h ↦ ?_⟩
  rw [stageSeminorm_apply, stage_ofClassCDual, mul_assoc]
  refine (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ (hB h c).trans ?_
  gcongr
  exact le_max_left B 0

/-- **An `r`-admissible distribution extends to `C^r`.** Its moments `bₙ` satisfy
`‖bₙ‖ = O(p ^ (r ℓ(n)))`, so they are the moments of a continuous linear functional on
`C^r(ℤ_p, K)` (`TauCeti.ClassC.ofMahlerMoments`), whose restriction has the same Amice
transform. -/
theorem exists_ofClassCDual_eq {μ : LocallyAnalyticDistribution p K}
    (hμ : μ ∈ admissible p K r) : ∃ L : ClassC p K r →L[K] K, ofClassCDual r L = μ :=
  ⟨ClassC.ofMahlerMoments r (fun n ↦ (amiceTransform μ).coeff n)
      (by simpa only [ClassC.weight_def] using exists_norm_coeff_amiceTransform_le hμ),
    amiceTransform_injective <| PowerSeries.ext fun n ↦ by simp⟩

variable (r) in
/-- **`D_r = C^r′`.** The restrictions of the continuous linear functionals on `C^r(ℤ_p, K)` to
the locally analytic functions are exactly the `r`-admissible distributions. -/
theorem range_ofClassCDual :
    LinearMap.range (ofClassCDual (p := p) (K := K) r) = admissible p K r :=
  le_antisymm (LinearMap.range_le_iff_comap.2 <| eq_top_iff.2 fun L _ ↦
      ofClassCDual_mem_admissible L)
    fun _ hμ ↦ exists_ofClassCDual_eq hμ

/-- **Distributions of order `r`.** A locally analytic distribution is `r`-admissible, that is,
`‖μ‖_{LA_h} = O(p ^ (r h))`, exactly when it extends to a continuous linear functional on the
Banach space `C^r(ℤ_p, K)` of functions of class `C^r`. -/
theorem mem_admissible_iff_exists_classC_extension {μ : LocallyAnalyticDistribution p K} :
    μ ∈ admissible p K r ↔ ∃ L : ClassC p K r →L[K] K,
      ∀ f, L (LocallyAnalytic.toClassC K r f) = (μ : Module.Dual K (LocallyAnalytic p K K)) f := by
  rw [← range_ofClassCDual, LinearMap.mem_range]
  refine exists_congr fun L ↦ ⟨fun hL f ↦ by rw [← hL, coe_ofClassCDual_apply], fun hL ↦ ?_⟩
  exact Subtype.ext <| LinearMap.ext fun f ↦ by rw [coe_ofClassCDual_apply, hL]

variable (r) in
/-- **The distributions of order `r` are the continuous dual of `C^r`.** Restriction to the
locally analytic functions is a linear equivalence from the continuous linear functionals on
`C^r(ℤ_p, K)` onto the `r`-admissible distributions. -/
def classCDualEquiv : (ClassC p K r →L[K] K) ≃ₗ[K] admissible p K r :=
  (LinearEquiv.ofInjective _ (ofClassCDual_injective r)).trans
    (LinearEquiv.ofEq _ _ (range_ofClassCDual r))

@[simp]
theorem coe_classCDualEquiv_apply (L : ClassC p K r →L[K] K) :
    (classCDualEquiv r L : LocallyAnalyticDistribution p K) = ofClassCDual r L := by
  rw [classCDualEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

/-- The extension to `C^r` of an `r`-admissible distribution restricts to that distribution. -/
@[simp]
theorem ofClassCDual_classCDualEquiv_symm_apply (μ : admissible p K r) :
    ofClassCDual r ((classCDualEquiv r).symm μ) = μ := by
  rw [← coe_classCDualEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The extension to `C^r` of an `r`-admissible distribution takes the value `∑ₙ aₙ(f) bₙ` on `f`,
a convergent series in the Mahler coefficients `aₙ(f)` of `f` and the moments `bₙ` of the
distribution. -/
theorem hasSum_classCDualEquiv_symm_apply (μ : admissible p K r) (f : ClassC p K r) :
    HasSum (fun n ↦ PadicInt.mahlerEquiv K f.toContinuousMap n *
        (amiceTransform (μ : LocallyAnalyticDistribution p K)).coeff n)
      ((classCDualEquiv r).symm μ f) := by
  simpa only [← ofClassCDual_classCDualEquiv_symm_apply μ, coeff_amiceTransform_ofClassCDual,
    smul_eq_mul] using ClassC.hasSum_mahlerEquiv_smul_apply_mahlerTerm (F := K) _ f

end LocallyAnalyticDistribution

end TauCeti
