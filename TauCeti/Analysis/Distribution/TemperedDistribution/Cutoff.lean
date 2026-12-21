/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Cut-off distributions as tempered distributions

Let `T` be a complex distribution on an open subset `Ω` of a finite-dimensional real normed space
`E`, and `φ` a complex test function on `Ω`. The product `φ T` is a compactly supported
distribution, and it extends to the tempered distribution

`Distribution.cutoffTempered T φ : ψ ↦ T (φ ψ)`

on all of `E`: the product of `φ` with a Schwartz function `ψ` is a test function on `Ω`, and
since `T` has finite order on the support of `φ`, the pairing `T (φ ψ)` is bounded by finitely
many Schwartz seminorms of `ψ`. This is the passage from distributions on open sets to the
Fourier analysis of tempered distributions, and in particular to Mathlib's Bessel-potential
spaces `H^s`: `φ T ∈ H^s` is a statement about `Distribution.cutoffTempered T φ`.

The extension is unique: a tempered distribution is determined by its values on real compactly
supported Schwartz functions (`TemperedDistribution.ext_real`), on which it must be `T (φ ψ)`. It
only depends on the cutoff near the support of `T`.

Cutting off commutes with the operations of differential operators up to derivatives of the
cutoff: multiplication by a smooth function moves into the cutoff, derivatives obey the Leibniz
rule `∂_v (φ T) = (∂_v φ) T + φ ∂_v T`, and where a second cutoff `χ` equals one, the derivatives
of `χ T` are those of `T`. These identities let a differential operator acting on a distribution
on `Ω` be replaced by one acting on the tempered distribution `χ T`.

## Main declarations

* `Distribution.cutoffTempered T φ`: the tempered distribution `φ T`.
* `Distribution.cutoffTempered_def`, `Distribution.cutoffTempered_apply`: its value `T (φ ψ)` on
  a Schwartz function `ψ`.
* `Distribution.eq_cutoffTempered_of_forall`: uniqueness of the extension.
* `Distribution.cutoffTempered_apply_congr`: `φ T` only sees the values of a Schwartz function on
  `tsupport φ`.
* `Distribution.cutoffTempered_congr`: independence of the cutoff near the support of `T`.
* `Distribution.cutoffTempered_zero`, `Distribution.cutoffTempered_add`,
  `Distribution.cutoffTempered_smul`, `Distribution.cutoffTempered_sum`: `φ T` is linear in `T`.
* `Distribution.cutoffTempered_mapCLM_conjCLE`: cutting off the complex conjugate of `T` by `φ`
  is conjugating the cut-off of `T` by `conj ∘ φ`.
* `Distribution.cutoffTempered_eq_zero_of_disjoint`: `φ T = 0` when `φ` vanishes near the support
  of `T`.
* `Distribution.cutoffTempered_induction`: a property of tempered distributions that holds for `0`
  and is preserved by sums passes from the cut-off distributions `ψ T` with `ψ` supported near
  each point of the support of `χ` to `χ T`.
* `Distribution.cutoffTempered_smulLeftCLM`: `φ (g T) = (g φ) T` for a smooth real `g`.
* `Distribution.cutoffTempered_restrictCLM`: cutting off the restriction of `T` to an open
  `Ω' ≤ Ω` by `φ` is cutting off `T` by `φ` extended by zero.
* `Distribution.lineDerivOp_cutoffTempered`: the Leibniz rule for `φ T`.
* `Distribution.smulLeftCLM_cutoffTempered`,
  `Distribution.smulLeftCLM_iteratedLineDerivOp_cutoffTempered`: if `χ = 1` on the support of
  `φ`, then `φ (χ T) = φ T` and `φ ∂^m (χ T) = φ ∂^m T`.
* `Distribution.sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered`: cutting off a finite sum of
  iterated derivatives with smooth coefficients.
* `Distribution.smulLeftCLM_cutoffTempered_of_eqOn_one`: if `g = 1` on the support of `φ`, then
  `g (φ T) = φ T`.
* `Distribution.smulLeftCLM_cutoffTempered_of_mul_eq`: if `g φ = χ`, then `g (φ T) = χ T`.
* `Distribution.cutoffTempered_toDistribution`: for a tempered distribution `u`, restricted to `Ω`
  by `TemperedDistribution.toDistribution`, the tempered distribution `φ u` is the product of `u`
  with `φ`.
* `Distribution.isVanishingOn_sub_toDistribution_cutoffTempered`: `χ T` agrees with `T` where
  `χ = 1`.
* `Distribution.restrictCLM_toDistribution_cutoffTempered`: on an open set where `χ = 1`, the
  restriction of `χ T` to any larger open set, for instance to all of `E`, agrees with `T`.
* `Distribution.exists_mem_nhds_forall_cutoffTempered_restrictCLM_iff`,
  `Distribution.exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero` and their companions:
  the basic properties of the local predicate "`P (ψ T)` for every test function `ψ` supported
  near `x`", for a property `P` of tempered distributions, from which local regularity on a scale
  of function spaces is built.
* `Distribution.cutoffTempered_ofFun_apply`, `Distribution.cutoffTempered_ofFun_eq`,
  `Distribution.ae_eq_of_cutoffTempered_ofFun_eq`: for the distribution `T` of a locally
  integrable function `f`, `φ T` is the tempered distribution of the function `φ f`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.3 (the order of a
  compactly supported distribution) and §7.1 (compactly supported distributions are tempered).
-/

public section

noncomputable section

open Complex Filter Set TopologicalSpace TestFunction MeasureTheory
open scoped Distributions Topology SchwartzMap ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-! ### The tempered distribution `φ T` -/

section Cutoff

/-- Since `T` has finite order on the support of `φ`, the pairing `T (φ ψ)` is bounded by finitely
many Schwartz seminorms of `ψ`. -/
private theorem exists_norm_complexPairing_bilinLeftCLM_le (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ ψ : 𝓢(E, ℂ),
      ‖T.complexPairing (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ)‖ ≤
        C * s.sup (schwartzSeminormFamily ℂ E ℂ) ψ := by
  let K : Compacts E := ⟨tsupport φ, φ.hasCompactSupport⟩
  obtain ⟨N, C, -, hC, hT⟩ := T.exists_norm_complexPairing_le (K := K) φ.tsupport_subset
  -- `φ` as a test function supported in `K`, to which the Leibniz bound applies.
  let φK : 𝓓_{K}(E, ℂ) := .of_support_subset φ.contDiff (subset_tsupport φ)
  set A := ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N φK
  set s : Finset (ℕ × ℕ) := (Finset.range (N + 1)).image fun j ↦ (0, j)
  refine ⟨s, C * (2 ^ N * A), by positivity, fun ψ ↦ ?_⟩
  set S := s.sup (schwartzSeminormFamily ℂ E ℂ) ψ
  have hψ (j : ℕ) (hj : j ≤ N) (x : E) : ‖iteratedFDeriv ℝ j ψ x‖ ≤ S :=
    (ψ.norm_iteratedFDeriv_le_seminorm ℂ j x).trans (Seminorm.le_finset_sup_apply
      (p := schwartzSeminormFamily ℂ E ℂ) (x := ψ) (Finset.mem_image_of_mem
        (fun j ↦ ((0 : ℕ), j)) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
  have hφK : ⇑(ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φK) =
      bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ := by
    ext x
    simp [φK]
  have hsupp : tsupport (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ) ⊆ K := by
    simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
    exact tsupport_mul_subset_left
  refine (hT _ hsupp (2 ^ N * A * S) (by positivity) fun i hi x ↦ ?_).trans_eq (by ring)
  rw [← hφK]
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
    (ContDiffMapSupportedIn.seminorm_bilinLeftCLM_mul_le φK (ψ.smooth ⊤) (mod_cast le_top)
      (fun j hj x _ ↦ hψ j hj x) hi)

/-- **The tempered distribution `φ T`.** For a complex distribution `T` on `Ω` and a complex test
function `φ` on `Ω`, the compactly supported distribution `φ T`, extended to the tempered
distribution `ψ ↦ T (φ ψ)` on all of `E`. -/
def cutoffTempered (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) : 𝓢'(E, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ <|
    SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
      (fun ψ ↦ T.complexPairing (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ))
      (fun ψ ψ' ↦ by
        rw [← map_add]
        congr 1
        ext x
        simp [mul_add])
      (fun a ψ ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext x
        simp [mul_left_comm])
      (exists_norm_complexPairing_bilinLeftCLM_le T φ)

/-- The defining equation of `Distribution.cutoffTempered`: the value of `φ T` on a Schwartz
function `ψ` is `T` paired with the product `φ ψ`. -/
theorem cutoffTempered_def (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (ψ : 𝓢(E, ℂ)) :
    T.cutoffTempered φ ψ =
      T.complexPairing (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ) :=
  -- Mathlib has no evaluation lemma for `SchwartzMap.mkCLMtoNormedSpace`; it evaluates by
  -- definition, as in Mathlib's own evaluation lemmas for maps built with it.
  (rfl)

/-- The value of `φ T` on a Schwartz function `ψ` is the pairing of `T` with any test function
equal to `φ ψ`. -/
theorem cutoffTempered_apply (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {ψ : 𝓢(E, ℂ)} {χ : 𝓓(Ω, ℂ)}
    (hχ : ∀ x, χ x = φ x * ψ x) : T.cutoffTempered φ ψ = T.complexPairing χ := by
  rw [cutoffTempered_def]
  congr 1
  ext x
  simp [hχ]

/-- **Locality of the cut-off.** The tempered distribution `φ T` only depends on the values of a
Schwartz function on `tsupport φ`. -/
theorem cutoffTempered_apply_congr (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {ψ ψ' : 𝓢(E, ℂ)}
    (h : EqOn ψ ψ' (tsupport φ)) : T.cutoffTempered φ ψ = T.cutoffTempered φ ψ' := by
  rw [cutoffTempered_def, cutoffTempered_def]
  congr 1
  ext x
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
  by_cases hx : x ∈ tsupport φ
  · rw [h hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Uniqueness of the extension.** A tempered distribution which takes the value `T (φ ψ)` on
every real compactly supported Schwartz function `ψ` is `φ T`. -/
theorem eq_cutoffTempered_of_forall [FiniteDimensional ℝ E] (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ))
    {S : 𝓢'(E, ℂ)}
    (hS : ∀ (ψ : 𝓢(E, ℝ)) (χ : 𝓓(Ω, ℂ)), HasCompactSupport ψ → (∀ x, χ x = φ x * ψ x) →
      S (ψ.postcompCLM Complex.ofRealCLM) = T.complexPairing χ) :
    S = T.cutoffTempered φ :=
  TemperedDistribution.ext_real fun ψ hψ ↦ by
    rw [hS ψ (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
      ((ψ.postcompCLM Complex.ofRealCLM).smooth ⊤) φ) hψ fun x ↦ by simp, cutoffTempered_def]

/-- **Cutoff independence.** The tempered distribution `φ T` only depends on the germ of `φ` along
the support of `T`. -/
theorem cutoffTempered_congr (T : 𝓓'(Ω, ℂ)) {φ φ' : 𝓓(Ω, ℂ)}
    (h : (φ : E → ℂ) =ᶠ[𝓝ˢ (dsupport T)] φ') : T.cutoffTempered φ = T.cutoffTempered φ' := by
  ext ψ
  rw [cutoffTempered_def, cutoffTempered_def]
  exact T.complexPairing_eq_of_eventuallyEq (h.mono fun x hx ↦ by
    simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', hx])

/-- **Cutting off a restriction.** For an open set `Ω'` and a test function `φ` on `Ω'`, the
cut-off `φ T|_{Ω'}` of the restriction of `T` is the cut-off of `T` by `TestFunction.monoCLM φ`,
which is `φ` extended by zero to `Ω` when `Ω' ≤ Ω`. -/
theorem cutoffTempered_restrictCLM {Ω' : Opens E} (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω', ℂ)) :
    (restrictCLM T : 𝓓'(Ω', ℂ)).cutoffTempered φ = T.cutoffTempered (monoCLM ℝ φ) := by
  ext ψ
  rw [cutoffTempered_def, cutoffTempered_def, complexPairing_restrictCLM]
  congr 1
  ext x
  by_cases h : Ω' ≤ Ω <;> simp [h, bilinLeftCLM_apply]

/-- The tempered distribution `φ T` is additive in `T`. -/
@[simp]
theorem cutoffTempered_add (T S : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (T + S).cutoffTempered φ = T.cutoffTempered φ + S.cutoffTempered φ := by
  ext ψ
  simp only [add_apply, cutoffTempered_def, complexPairing_add]

/-- The tempered distribution `φ T` is complex-linear in `T`. -/
@[simp]
theorem cutoffTempered_smul (c : ℂ) (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (c • T).cutoffTempered φ = c • T.cutoffTempered φ := by
  ext ψ
  simp only [smul_apply, cutoffTempered_def, complexPairing_smul, smul_eq_mul]

/-- The cutoff of the zero distribution is zero. -/
@[simp]
theorem cutoffTempered_zero (φ : 𝓓(Ω, ℂ)) : (0 : 𝓓'(Ω, ℂ)).cutoffTempered φ = 0 := by
  ext ψ
  simp [cutoffTempered_def, complexPairing_apply]

/-- The tempered distribution `φ T` is additive in `T` over finite sums. -/
@[simp]
theorem cutoffTempered_sum {ι : Type*} (s : Finset ι) (T : ι → 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (∑ i ∈ s, T i).cutoffTempered φ = ∑ i ∈ s, (T i).cutoffTempered φ :=
  map_sum (AddMonoidHom.mk' (fun S : 𝓓'(Ω, ℂ) ↦ S.cutoffTempered φ)
    fun S S' ↦ cutoffTempered_add S S' φ) T s

/-- The tempered distribution `φ T` is additive in the cutoff `φ`. -/
@[simp]
theorem cutoffTempered_add_cutoff (T : 𝓓'(Ω, ℂ)) (φ φ' : 𝓓(Ω, ℂ)) :
    T.cutoffTempered (φ + φ') = T.cutoffTempered φ + T.cutoffTempered φ' := by
  ext ψ
  simp only [add_apply, cutoffTempered_def, map_add]

/-- The tempered distribution `φ T` is additive in the cutoff `φ`, over finite sums. -/
@[simp]
theorem cutoffTempered_sum_cutoff {ι : Type*} (T : 𝓓'(Ω, ℂ)) (s : Finset ι) (φ : ι → 𝓓(Ω, ℂ)) :
    T.cutoffTempered (∑ i ∈ s, φ i) = ∑ i ∈ s, T.cutoffTempered (φ i) :=
  map_sum (AddMonoidHom.mk' T.cutoffTempered T.cutoffTempered_add_cutoff) φ s

/-- The tempered distribution `φ T` is complex-linear in the cutoff `φ`. -/
@[simp]
theorem cutoffTempered_smul_cutoff (T : 𝓓'(Ω, ℂ)) (c : ℂ) (φ : 𝓓(Ω, ℂ)) :
    T.cutoffTempered (c • φ) = c • T.cutoffTempered φ := by
  ext ψ
  simp only [smul_apply, cutoffTempered_def, map_smul, smul_eq_mul]

/-- **Conjugating a cut-off distribution.** Cutting off the complex conjugate of `T` by `φ` gives
the complex conjugate `ψ ↦ conj (u (conj ψ))` of the tempered distribution `u` obtained by cutting
off `T` by the conjugate test function `conj ∘ φ`. -/
theorem cutoffTempered_mapCLM_conjCLE (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (mapCLM conjCLE.toContinuousLinearMap T).cutoffTempered φ =
      TemperedDistribution.conjPostcompCLM (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
        (T.cutoffTempered (postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap φ)) := by
  ext ψ
  rw [cutoffTempered_def, complexPairing_mapCLM_conjCLE,
    TemperedDistribution.conjPostcompCLM_apply_apply, cutoffTempered_def]
  simp only [ContinuousLinearEquiv.coe_coe, starL_apply, RCLike.star_def]
  congr 2
  ext x
  simp [bilinLeftCLM_apply]

/-- The cut-off `φ T` vanishes when `φ` vanishes near the support of `T`. -/
theorem cutoffTempered_eq_zero_of_disjoint (T : 𝓓'(Ω, ℂ)) {φ : 𝓓(Ω, ℂ)}
    (h : Disjoint (tsupport φ) (dsupport T)) : T.cutoffTempered φ = 0 := by
  -- `φ` vanishes on the open set `(tsupport φ)ᶜ`, a neighbourhood of the support of `T`.
  have h0 : (φ : E → ℂ) =ᶠ[𝓝ˢ (dsupport T)] ((0 : 𝓓(Ω, ℂ)) : E → ℂ) :=
    eventually_nhdsSet_iff_forall.2 fun y hy ↦ by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
        (h.subset_compl_left hy)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  rw [cutoffTempered_congr T h0]
  ext ψ
  simp [cutoffTempered_def]

/-- **From local to global properties of cut-off distributions.** Let `P` be a property of
tempered distributions that holds for `0` and is preserved by sums. If every point of the support
of `χ` has a neighbourhood `U` such that `P (ψ T)` holds for every test function `ψ` supported in
`U`, then `P (χ T)` holds: `χ` is a finite sum of test functions supported in such
neighbourhoods. -/
theorem cutoffTempered_induction (P : 𝓢'(E, ℂ) → Prop) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v)) {T : 𝓓'(Ω, ℂ)} {χ : 𝓓(Ω, ℂ)}
    (h : ∀ x ∈ tsupport χ, ∃ U ∈ 𝓝 x, ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) :
    P (T.cutoffTempered χ) := by
  choose U hU hUP using fun x : tsupport χ ↦ h x x.property
  obtain ⟨t, ψ, hψU, hψχ, -⟩ := χ.exists_sum_subordinate (fun x ↦ interior (U x))
    (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU ⟨x, hx⟩)⟩
  rw [← hψχ, cutoffTempered_sum_cutoff]
  exact Finset.sum_induction _ P add zero fun i _ ↦ hUP i _ ((hψU i).trans interior_subset)

end Cutoff

section Operations

open LineDeriv
open scoped LineDeriv

/-- Multiplying `T` by a smooth real function `g` before cutting off by `φ` is cutting `T` off by
the test function `g φ`. -/
@[simp]
theorem cutoffTempered_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (T : 𝓓'(Ω, ℂ))
    (φ : 𝓓(Ω, ℂ)) :
    (smulLeftCLM Ω ℂ ⊤ g T).cutoffTempered φ =
      T.cutoffTempered (TestFunction.smulLeftCLM _ _ _ g φ) := by
  ext ψ
  rw [cutoffTempered_def, complexPairing_smulLeftCLM g, cutoffTempered_def]
  congr 1
  ext x
  simp [hg, mul_assoc]

/-- **The Leibniz rule for `φ T`**: `∂_v (φ T) = (∂_v φ) T + φ ∂_v T`. -/
theorem lineDerivOp_cutoffTempered (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (v : E) :
    ∂_{v} (T.cutoffTempered φ) = T.cutoffTempered (∂_{v} φ) + (∂_{v} T).cutoffTempered φ := by
  ext ψ
  -- The Leibniz rule for the test function `φ ψ`.
  have hprod : ∂_{v} (bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) φ) =
      bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤) (∂_{v} φ) +
        bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) ((∂_{v} ψ).smooth ⊤) φ := by
    ext x
    have hφ : DifferentiableAt ℝ φ x := (φ.contDiff.differentiable (by simp)).differentiableAt
    simp only [TestFunction.lineDerivOp_apply_eq_fderiv, add_apply, bilinLeftCLM_apply,
      ContinuousLinearMap.mul_apply', SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [← Pi.mul_def, fderiv_mul hφ ψ.differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hneg : bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) ((-∂_{v} ψ).smooth ⊤) φ =
      -bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) ((∂_{v} ψ).smooth ⊤) φ := by
    ext x
    simp
  rw [TemperedDistribution.lineDerivOp_apply_apply, add_apply, cutoffTempered_def,
    cutoffTempered_def, cutoffTempered_def, complexPairing_lineDerivOp, hprod, hneg, map_add,
    map_neg]
  ring

/-- **Changing the cutoff by a multiplier.** If a function `g` of temperate growth satisfies
`g φ = χ`, then `g (φ T) = χ T`. -/
theorem smulLeftCLM_cutoffTempered_of_mul_eq (T : 𝓓'(Ω, ℂ)) {φ χ : 𝓓(Ω, ℂ)} {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (h : ∀ x, g x * φ x = χ x) :
    TemperedDistribution.smulLeftCLM ℂ g (T.cutoffTempered φ) = T.cutoffTempered χ := by
  ext ψ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, cutoffTempered_def, cutoffTempered_def]
  congr 1
  ext x
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
    SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, ← h x]
  ring

/-- **Cutting off a cut-off distribution.** If `χ = 1` on the support of `φ`, then
`φ (χ T) = φ T`. -/
theorem smulLeftCLM_cutoffTempered (T : 𝓓'(Ω, ℂ)) {χ φ : 𝓓(Ω, ℂ)}
    (h : ∀ x ∈ tsupport φ, χ x = 1) :
    TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) (T.cutoffTempered χ) = T.cutoffTempered φ :=
  smulLeftCLM_cutoffTempered_of_mul_eq T (φ.hasCompactSupport.hasTemperateGrowth φ.contDiff)
    fun x ↦ by
      by_cases hx : x ∈ tsupport φ
      · rw [h x hx, mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Multiplying a cut-off distribution by a function equal to one on the cutoff.** If a function
`g` of temperate growth equals `1` on the support of `φ`, then `g (φ T) = φ T`. -/
theorem smulLeftCLM_cutoffTempered_of_eqOn_one (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (h : EqOn g 1 (tsupport φ)) :
    TemperedDistribution.smulLeftCLM ℂ g (T.cutoffTempered φ) = T.cutoffTempered φ := by
  ext ψ
  rw [TemperedDistribution.smulLeftCLM_apply_apply]
  exact T.cutoffTempered_apply_congr φ fun x hx ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, h hx, Pi.one_apply, one_smul]

/-- **Derivatives of a cut-off distribution where the cutoff is one.** If `χ = 1` on the support
of `φ`, then cutting the derivative `∂^m (χ T)` off by `φ` gives `φ ∂^m T`. -/
theorem smulLeftCLM_iteratedLineDerivOp_cutoffTempered (T : 𝓓'(Ω, ℂ)) {χ φ : 𝓓(Ω, ℂ)}
    (h : ∀ x ∈ tsupport φ, χ x = 1) {k : ℕ} (m : Fin k → E) :
    TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) (∂^{m} (T.cutoffTempered χ)) =
      (∂^{m} T).cutoffTempered φ := by
  induction k generalizing φ with
  | zero => exact smulLeftCLM_cutoffTempered T h
  | succ k ih =>
    -- `φ ∂_v R = ∂_v (φ R) - (∂_v φ) R`, and both cutoffs `φ` and `∂_v φ` are supported where
    -- `χ = 1`.
    set v := m 0
    set R := ∂^{Fin.tail m} (T.cutoffTempered χ)
    have hfd : (fun x ↦ fderiv ℝ φ x v) = ⇑(∂_{v} φ : 𝓓(Ω, ℂ)) :=
      (TestFunction.coe_lineDerivOp_eq_fderiv φ v).symm
    have hL : TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) (∂_{v} R) =
        ∂_{v} (TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) R) -
          TemperedDistribution.smulLeftCLM ℂ ⇑(∂_{v} φ : 𝓓(Ω, ℂ)) R := by
      rw [TemperedDistribution.lineDerivOp_smulLeftCLM
        (φ.hasCompactSupport.hasTemperateGrowth φ.contDiff), hfd]
      abel
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, hL, ih h,
      ih fun x hx ↦ h x (TestFunction.tsupport_lineDerivOp_subset φ v hx),
      lineDerivOp_cutoffTempered]
    abel

/-- Cutting off a differential operator: if `χ = 1` on the support of `ψ`, the operator
`∑ i ∈ t, c i (g i ψ) ∂^(m i)`, whose coefficients are cut off by `ψ`, applied to `χ T` is `ψ P T`
for `P = ∑ i ∈ t, c i g i ∂^(m i)`. -/
theorem sum_smulLeftCLM_iteratedLineDerivOp_cutoffTempered {ι : Type*} {t : Finset ι} {c : ι → ℂ}
    {g : ι → E → ℝ} {k : ι → ℕ} {m : ∀ i, Fin (k i) → E} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (T : 𝓓'(Ω, ℂ))
    {χ ψ : 𝓓(Ω, ℂ)} (h : ∀ x ∈ tsupport ψ, χ x = 1) :
    ∑ i ∈ t, TemperedDistribution.smulLeftCLM ℂ
        (fun x ↦ c i * TestFunction.smulLeftCLM _ _ _ (g i) ψ x) (∂^{m i} (T.cutoffTempered χ)) =
      (∑ i ∈ t, c i • smulLeftCLM Ω ℂ ⊤ (g i) (∂^{m i} T)).cutoffTempered ψ := by
  rw [cutoffTempered_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set ψi := TestFunction.smulLeftCLM _ _ _ (g i) ψ
  have hψi : tsupport ψi ⊆ tsupport ψ :=
    (TestFunction.tsupport_smulLeftCLM_subset _ ψ).trans inter_subset_right
  rw [show (fun x ↦ c i * ψi x) = c i • (ψi : E → ℂ) from
      funext fun x ↦ (smul_eq_mul _ _).symm,
    TemperedDistribution.smulLeftCLM_smul (ψi.hasCompactSupport.hasTemperateGrowth ψi.contDiff),
    smul_apply,
    smulLeftCLM_iteratedLineDerivOp_cutoffTempered T fun x hx ↦ h x (hψi hx)]
  simp [ψi, cutoffTempered_smulLeftCLM (hg i)]

end Operations

/-! ### Restrictions of tempered distributions -/

section ToDistribution

/-- The complex-linear extension of the restriction of a tempered distribution `u` to `Ω` is `u`
itself on complex test functions. -/
@[simp]
theorem complexPairing_toDistribution (u : 𝓢'(E, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (TemperedDistribution.toDistribution Ω u).complexPairing φ = u (toSchwartzMapCLM ℝ φ) := by
  rw [complexPairing_apply, TemperedDistribution.toDistribution_apply,
    TemperedDistribution.toDistribution_apply, ← smul_eq_mul,
    ← map_smul, ← map_add]
  congr 1
  ext x
  simpa [postcompCLM_apply, mul_comm] using re_add_im (φ x)

/-- **Cutting off a tempered distribution.** For a tempered distribution `u` restricted to `Ω`
and a test function `φ` on `Ω`, the tempered distribution `φ u` of `Distribution.cutoffTempered`
is the product of `u` with `φ`. -/
@[simp]
theorem cutoffTempered_toDistribution (u : 𝓢'(E, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (TemperedDistribution.toDistribution Ω u).cutoffTempered φ =
      TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) u := by
  ext ψ
  rw [cutoffTempered_def, complexPairing_toDistribution,
    TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply (φ.hasCompactSupport.hasTemperateGrowth φ.contDiff)]

/-- **A distribution agrees with its cut-off where the cutoff is one.** If `χ = 1` on a set `V`,
then `T` and the restriction to `Ω` of the tempered distribution `χ T` agree on the test functions
supported in `V`. -/
theorem isVanishingOn_sub_toDistribution_cutoffTempered (T : 𝓓'(Ω, ℂ)) {χ : 𝓓(Ω, ℂ)} {V : Set E}
    (hχ : ∀ x ∈ V, χ x = 1) :
    IsVanishingOn ⇑(T - TemperedDistribution.toDistribution Ω (T.cutoffTempered χ)) V := by
  intro φ hφ
  rw [sub_apply, TemperedDistribution.toDistribution_apply, sub_eq_zero,
    ← complexPairing_postcompCLM_ofRealCLM T φ, cutoffTempered_apply T χ fun x ↦ ?_]
  by_cases hx : x ∈ tsupport φ
  · simp [hχ x (hφ hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **A distribution agrees with its cut-off where the cutoff is one.** If `χ = 1` on an open set
`B ≤ Ω`, then `T` and the tempered distribution `χ T`, restricted to any open set `Ω' ≥ B`, have
the same restriction to `B`. For `Ω' = E` this extends `T` from a neighbourhood of a point to a
distribution on all of `E`. -/
theorem restrictCLM_toDistribution_cutoffTempered (T : 𝓓'(Ω, ℂ)) {χ : 𝓓(Ω, ℂ)}
    {Ω' B : Opens E} (hBΩ : B ≤ Ω) (hBΩ' : B ≤ Ω') (hχ : ∀ x ∈ B, χ x = 1) :
    (restrictCLM (TemperedDistribution.toDistribution Ω' (T.cutoffTempered χ)) : 𝓓'(B, ℂ)) =
      restrictCLM T := by
  ext φ
  rw [restrictCLM_apply, restrictCLM_apply, TemperedDistribution.toDistribution_apply,
    cutoffTempered_apply T χ (χ := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (TestFunction.monoCLM ℝ φ)) fun x ↦ ?_, complexPairing_postcompCLM_ofRealCLM]
  by_cases hx : x ∈ tsupport φ
  · simp [TestFunction.monoCLM_apply, hBΩ, hBΩ', hχ x (φ.tsupport_subset hx)]
  · simp [TestFunction.monoCLM_apply, hBΩ, hBΩ', image_eq_zero_of_notMem_tsupport hx]

end ToDistribution

/-! ### Local properties of cut-off distributions

A property `P` of tempered distributions gives a local property of a distribution `T` on `Ω` at a
point `x`: some neighbourhood `U ⊆ Ω` of `x` has `P (ψ T)` for every test function `ψ` supported
in `U`. Local regularity on a scale of function spaces, such as `Distribution.IsLocallyMemBesovAt`,
is of this form; the lemmas below state its basic properties once, under the closure properties of
`P` that each of them needs. -/

section LocalProperty

variable (P : 𝓢'(E, ℂ) → Prop) {T : 𝓓'(Ω, ℂ)} {x : E}

/-- The points near which every cut-off distribution `ψ T` satisfies `P` form an open set. -/
theorem isOpen_setOf_exists_mem_nhds_forall_cutoffTempered (T : 𝓓'(Ω, ℂ)) :
    IsOpen {x : E | ∃ U ∈ 𝓝 x, U ⊆ Ω ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨U, hU, hUΩ, hT⟩ ↦ ?_
  filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, hUΩ, hT⟩

variable {P}

/-- Near `x`, the cut-off distributions `ψ T` satisfy any consequence `Q` of `P` they satisfy. -/
theorem exists_mem_nhds_forall_cutoffTempered_mono {Q : 𝓢'(E, ℂ) → Prop}
    (h : ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ))
    (hPQ : ∀ u, P u → Q u) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → Q (T.cutoffTempered ψ) :=
  let ⟨U, hU, hUΩ, hT⟩ := h
  ⟨U, hU, hUΩ, fun ψ hψ ↦ hPQ _ (hT ψ hψ)⟩

/-- If `P 0` holds, every cut-off of the zero distribution satisfies `P` near each point of
`Ω`. -/
theorem exists_mem_nhds_forall_cutoffTempered_zero (hP : P 0) (hx : x ∈ Ω) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P ((0 : 𝓓'(Ω, ℂ)).cutoffTempered ψ) :=
  ⟨Ω, Ω.isOpen.mem_nhds hx, subset_rfl, fun ψ _ ↦ by rwa [cutoffTempered_zero]⟩

/-- If `P` is preserved by complex scalar multiplication, then so is the property that the
cut-off distributions near `x` satisfy `P`. -/
theorem exists_mem_nhds_forall_cutoffTempered_smul (hP : ∀ (c : ℂ) u, P u → P (c • u))
    (h : ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) (c : ℂ) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P ((c • T).cutoffTempered ψ) :=
  let ⟨U, hU, hUΩ, hT⟩ := h
  ⟨U, hU, hUΩ, fun ψ hψ ↦ by rw [cutoffTempered_smul]; exact hP c _ (hT ψ hψ)⟩

/-- If `P` is preserved by sums, then so is the property that the cut-off distributions near `x`
satisfy `P`. -/
theorem exists_mem_nhds_forall_cutoffTempered_add (hP : ∀ u v, P u → P v → P (u + v))
    {S : 𝓓'(Ω, ℂ)}
    (hS : ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (S.cutoffTempered ψ))
    (hT : ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P ((S + T).cutoffTempered ψ) :=
  let ⟨U, hU, hUΩ, hSU⟩ := hS
  let ⟨V, hV, _, hTV⟩ := hT
  ⟨U ∩ V, inter_mem hU hV, inter_subset_left.trans hUΩ, fun ψ hψ ↦ by
    rw [cutoffTempered_add]
    exact hP _ _ (hSU ψ (hψ.trans inter_subset_left)) (hTV ψ (hψ.trans inter_subset_right))⟩

/-- At a point of an open subset `Ω' ≤ Ω`, the cut-off distributions of the restriction `T|_{Ω'}`
satisfy `P` near `x` exactly when those of `T` do. -/
theorem exists_mem_nhds_forall_cutoffTempered_restrictCLM_iff {Ω' : Opens E} (h : Ω' ≤ Ω)
    (hx : x ∈ Ω') :
    (∃ U ∈ 𝓝 x, U ⊆ Ω' ∧ ∀ ψ : 𝓓(Ω', ℂ), tsupport ψ ⊆ U →
        P ((restrictCLM T : 𝓓'(Ω', ℂ)).cutoffTempered ψ)) ↔
      ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ) := by
  constructor
  · rintro ⟨U, hU, hUΩ', hT⟩
    refine ⟨U, hU, hUΩ'.trans h, fun ψ hψ ↦ ?_⟩
    obtain ⟨ψ', rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset ℝ h (hψ.trans hUΩ')
    rw [← cutoffTempered_restrictCLM]
    exact hT ψ' (by rwa [TestFunction.coe_monoCLM_of_le le_rfl h] at hψ)
  · rintro ⟨U, hU, -, hT⟩
    refine ⟨U ∩ Ω', inter_mem hU (Ω'.isOpen.mem_nhds hx), inter_subset_right, fun ψ hψ ↦ ?_⟩
    rw [cutoffTempered_restrictCLM]
    exact hT _ (by rw [TestFunction.coe_monoCLM_of_le le_rfl h]; exact hψ.trans inter_subset_left)

/-- If the cut-off distributions of `T` near `x` satisfy `P`, so do those of a smooth multiple
`g T`. -/
theorem exists_mem_nhds_forall_cutoffTempered_smulLeftCLM
    (h : ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ))
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧
      ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P ((smulLeftCLM Ω ℂ ⊤ g T).cutoffTempered ψ) :=
  let ⟨U, hU, hUΩ, hT⟩ := h
  ⟨U, hU, hUΩ, fun ψ hψ ↦ by
    rw [cutoffTempered_smulLeftCLM hg]
    exact hT _ ((TestFunction.tsupport_smulLeftCLM_subset _ ψ).trans
      (inter_subset_right.trans hψ))⟩

/-- **Testing with one cutoff.** If `P` is preserved by multiplication with test functions, the
cut-off distributions of `T` near `x` satisfy `P` exactly when `χ T` does for some test function
`χ` equal to one near `x`. -/
theorem exists_mem_nhds_forall_cutoffTempered_iff_exists_eventually_eq_one
    [FiniteDimensional ℝ E]
    (hP : ∀ u (ψ : 𝓓(Ω, ℂ)), P u → P (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) u)) :
    (∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) ↔
      ∃ χ : 𝓓(Ω, ℂ), (∀ᶠ y in 𝓝 x, χ y = 1) ∧ P (T.cutoffTempered χ) := by
  refine ⟨fun ⟨U, hU, hUΩ, hT⟩ ↦ ?_, fun ⟨χ, hχ, hT⟩ ↦ ?_⟩
  · obtain ⟨χ, hχ1, hχU⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
      isCompact_singleton (by rwa [nhdsSet_singleton])
      (singleton_subset_iff.2 (hUΩ (mem_of_mem_nhds hU)))
    exact ⟨χ, by rwa [nhdsSet_singleton] at hχ1, hT χ hχU⟩
  · -- On the set where `χ = 1`, every cut-off distribution `ψ T` is the smooth multiple `ψ (χ T)`.
    have hxΩ : x ∈ Ω := χ.tsupport_subset (subset_tsupport _ (by simp [hχ.self_of_nhds]))
    refine ⟨{y | χ y = 1} ∩ Ω, inter_mem hχ (Ω.isOpen.mem_nhds hxΩ), inter_subset_right,
      fun ψ hψ ↦ ?_⟩
    rw [← smulLeftCLM_cutoffTempered T fun y hy ↦ (hψ hy).1]
    exact hP _ ψ hT

/-- **Testing with one nonvanishing cutoff.** If `P` is preserved by multiplication with test
functions, the cut-off distributions of `T` near `x` satisfy `P` exactly when `χ T` does for some
test function `χ` with `χ x ≠ 0`. -/
theorem exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero
    [FiniteDimensional ℝ E]
    (hP : ∀ u (ψ : 𝓓(Ω, ℂ)), P u → P (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) u)) :
    (∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) ↔
      ∃ χ : 𝓓(Ω, ℂ), χ x ≠ 0 ∧ P (T.cutoffTempered χ) := by
  rw [exists_mem_nhds_forall_cutoffTempered_iff_exists_eventually_eq_one hP]
  refine ⟨fun ⟨χ, hχ, hT⟩ ↦ ⟨χ, by simp [hχ.self_of_nhds], hT⟩, fun ⟨χ, hχx, hT⟩ ↦ ?_⟩
  -- A cutoff `ρ` equal to one near `x` is a test-function multiple `h χ`, so `ρ T = h (χ T)`.
  obtain ⟨ρ, h, hρ1, hhχ⟩ := TestFunction.exists_eventually_eq_one_and_mul_eq hχx
  refine ⟨ρ, hρ1, ?_⟩
  rw [← smulLeftCLM_cutoffTempered_of_mul_eq T
    (h.hasCompactSupport.hasTemperateGrowth h.contDiff) hhχ]
  exact hP _ h hT

/-- If `P` is preserved by multiplication with test functions, then where a smooth function `g`
does not vanish, the cut-off distributions of the smooth multiple `g T` satisfy `P` near `x`
exactly when those of `T` do. -/
theorem exists_mem_nhds_forall_cutoffTempered_smulLeftCLM_iff [FiniteDimensional ℝ E]
    (hP : ∀ u (ψ : 𝓓(Ω, ℂ)), P u → P (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) u))
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hx : g x ≠ 0) :
    (∃ U ∈ 𝓝 x, U ⊆ Ω ∧
        ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P ((smulLeftCLM Ω ℂ ⊤ g T).cutoffTempered ψ)) ↔
      ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ exists_mem_nhds_forall_cutoffTempered_smulLeftCLM h hg⟩
  -- A cutoff `χ` for `g T` gives the cutoff `g χ` for `T`, which does not vanish at `x`.
  obtain ⟨χ, hχx, hχ⟩ := (exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero hP).1 h
  refine (exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero hP).2
    ⟨TestFunction.smulLeftCLM _ _ _ g χ, by simp [hg, hx, hχx], ?_⟩
  rwa [← cutoffTempered_smulLeftCLM hg]

/-- If `P` holds for a tempered distribution `u` and is preserved by multiplication with test
functions, then the cut-off distributions of `u`, as a distribution on `Ω`, satisfy `P` near every
point of `Ω`. -/
theorem exists_mem_nhds_forall_cutoffTempered_toDistribution
    (hP : ∀ u (ψ : 𝓓(Ω, ℂ)), P u → P (TemperedDistribution.smulLeftCLM ℂ (ψ : E → ℂ) u))
    {u : 𝓢'(E, ℂ)} (hu : P u) (hx : x ∈ Ω) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U →
      P ((TemperedDistribution.toDistribution Ω u).cutoffTempered ψ) :=
  ⟨Ω, Ω.isOpen.mem_nhds hx, subset_rfl, fun ψ _ ↦ by
    rw [cutoffTempered_toDistribution]
    exact hP u ψ hu⟩

/-- If `P 0` holds, the cut-off distributions of `T` satisfy `P` near every point of `Ω` outside
the support of `T`, since they vanish there. -/
theorem exists_mem_nhds_forall_cutoffTempered_of_notMem_dsupport (hP : P 0) (hx : x ∈ Ω)
    (hxT : x ∉ dsupport T) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ) :=
  ⟨Ω ∩ (dsupport T)ᶜ, (Ω.isOpen.inter isClosed_dsupport.isOpen_compl).mem_nhds ⟨hx, hxT⟩,
    inter_subset_left, fun ψ hψ ↦ by
      rwa [cutoffTempered_eq_zero_of_disjoint T
        (Set.subset_compl_iff_disjoint_right.1 (hψ.trans inter_subset_right))]⟩

/-- If `P` is preserved by complex conjugation of tempered distributions, then so is the property
that the cut-off distributions near `x` satisfy `P`. -/
theorem exists_mem_nhds_forall_cutoffTempered_mapCLM_conjCLE
    (hP : ∀ u, P u →
      P (TemperedDistribution.conjPostcompCLM (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap u))
    (h : ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U → P (T.cutoffTempered ψ)) :
    ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∀ ψ : 𝓓(Ω, ℂ), tsupport ψ ⊆ U →
      P ((mapCLM conjCLE.toContinuousLinearMap T).cutoffTempered ψ) :=
  let ⟨U, hU, hUΩ, hT⟩ := h
  ⟨U, hU, hUΩ, fun ψ hψ ↦ by
    rw [cutoffTempered_mapCLM_conjCLE]
    exact hP _ (hT _ ((tsupport_postcompCLM_subset _ ψ).trans hψ))⟩

end LocalProperty

end Distribution

/-! ### Cut-offs of functions -/

open scoped ENNReal

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

variable {f : E → ℂ}

/-- The cut-off `φ T` of the distribution `T` of a locally integrable function `f`, evaluated on a
Schwartz function `ψ`, is the integral of `ψ φ f`. -/
theorem cutoffTempered_ofFun_apply (hf : LocallyIntegrableOn f Ω) (φ : 𝓓(Ω, ℂ)) (ψ : 𝓢(E, ℂ)) :
    (ofFun Ω f volume ⊤).cutoffTempered φ ψ = ∫ x, ψ x * (φ x * f x) := by
  rw [cutoffTempered_def, complexPairing_ofFun hf]
  congr 1
  ext x
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
  ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The cut-off `φ T` of the distribution `T` of a locally integrable function `f` is the tempered
distribution of any `Lᵖ` function agreeing almost everywhere with `φ f`. -/
theorem cutoffTempered_ofFun_eq (hf : LocallyIntegrableOn f Ω) (φ : 𝓓(Ω, ℂ))
    {g : Lp ℂ p (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ φ x * f x) :
    (ofFun Ω f volume ⊤).cutoffTempered φ = (g : 𝓢'(E, ℂ)) := by
  ext ψ
  rw [cutoffTempered_ofFun_apply hf, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx, smul_eq_mul]

/-- An `Lᵖ` function whose tempered distribution is the cut-off `φ T` of the distribution `T` of a
locally integrable function `f` agrees almost everywhere with `φ f`. -/
theorem ae_eq_of_cutoffTempered_ofFun_eq (hf : LocallyIntegrableOn f Ω) (φ : 𝓓(Ω, ℂ))
    {g : Lp ℂ p (volume : Measure E)}
    (hg : (ofFun Ω f volume ⊤).cutoffTempered φ = (g : 𝓢'(E, ℂ))) :
    g =ᵐ[volume] fun x ↦ φ x * f x := by
  have hφf : Integrable (fun x ↦ φ x * f x) volume :=
    hf.integrable_smul_left_of_hasCompactSupport φ.continuous.continuousOn φ.hasCompactSupport
      φ.tsupport_subset
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable Fact.out)
    hφf.locallyIntegrable fun χ hχ hχc ↦ ?_
  -- Test both sides against the complexification of `χ`, a Schwartz function.
  have hχ' : ContDiff ℝ ∞ fun x ↦ (χ x : ℂ) := ofRealCLM.contDiff.comp hχ
  have h := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ((hχc.comp_left ofReal_zero).toSchwartzMap hχ')) hg
  simp only [cutoffTempered_ofFun_apply hf, Lp.toTemperedDistribution_apply,
    HasCompactSupport.toSchwartzMap_toFun] at h
  simp only [real_smul]
  exact h.symm

end Distribution
