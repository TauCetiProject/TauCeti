/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Mass
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Geometry.Symplectic.Manifold.Taming

/-!
# Positive currents on an almost complex manifold

Let `M` be a manifold with a smooth almost complex structure `J`. A `2`-current `T` on `M` is
**positive** (`TauCeti.Current.IsPositive J T`) when `T ζ ≥ 0` for every test two-form `ζ` that is
nonnegative on the complex lines of `J`, `ζ(v, J v) ≥ 0` for every tangent vector `v`. These are
the positive currents of bidimension `(1,1)`; the current of integration over a closed
`J`-holomorphic curve is one. The counterpart on an open subset of a vector space is
`Distribution.IsPositiveCurrent`.

**Weak limits.** Positivity is a closed condition for convergence on each test form, so weak
cluster points of positive currents are positive (`TauCeti.Current.IsPositive.of_mapClusterPt`).

**Mass control.** Fix a continuous Riemannian metric on `M`, not assumed compatible with `J`. If a
test two-form `θ` is nonnegative on complex lines, and on a set `U` satisfies
`θ(v, J v) ≥ c₀ |v|²` and `|J v| ≤ K |v|`, then for every test two-form `φ` of comass at most one
supported in `U` the forms `(K / c₀) θ ± φ` are nonnegative on complex lines. So the local mass of
a positive current `T` on `U` is at most `(K / c₀) T θ` (`TauCeti.Current.IsPositive.localMass_le`).
A two-form `σ` taming `J` satisfies such bounds uniformly over compact sets
(`TauCeti.SmoothTwoForm.Tames.exists_mul_norm_sq_le_and_norm_le`). On a σ-compact Hausdorff
manifold some two-form, not necessarily closed, tames `J`
(`TauCeti.SmoothAlmostComplexStructure.exists_compatible`), so positive currents have locally finite
mass (`TauCeti.Current.IsPositive.hasLocallyFiniteMass`). On a compact manifold the mass of a
positive current is at most a constant times its pairing with a given taming form
(`TauCeti.SmoothTwoForm.Tames.exists_mass_le`).

## Main definitions

* `TauCeti.Current.IsPositive J T`: `T` is nonnegative on the test two-forms that are nonnegative
  on the complex lines of `J`.

## Main results

* `TauCeti.Current.IsPositive.of_mapClusterPt`: weak limits of positive currents are positive.
* `TauCeti.Current.IsPositive.apply_mono` and `TauCeti.Current.IsPositive.abs_apply_le`: positive
  currents are monotone on complex lines.
* `TauCeti.Current.IsPositive.sum_apply_smulLeftCLM_le`: the values of a positive current on
  cutoffs `f i θ` with `∑ i, f i ≤ 1` add up to at most its value on `θ`.
* `TauCeti.Current.IsPositive.localMass_le`: mass control by a taming test form.
* `TauCeti.Current.IsPositive.hasLocallyFiniteMass`: positive currents have locally finite mass.
* `TauCeti.SmoothTwoForm.Tames.exists_mass_le`: on a compact manifold, the mass of a positive
  current is bounded by its pairing with a taming form.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter III, §1 (positive forms
  and positive currents, and their order zero).
* H. Federer, *Geometric Measure Theory*, §4.1.7.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M}

/-! ### Positive currents -/

namespace Current

variable (J) in
/-- A `2`-current `T` on an almost complex manifold `(M, J)` is **positive** when `T ζ ≥ 0` for
every test two-form `ζ` that is nonnegative on the complex lines of `J`: `ζ(v, J v) ≥ 0` for every
tangent vector `v`. These are the positive currents of bidimension `(1,1)`. -/
def IsPositive (T : Current I M 2) : Prop :=
  ∀ ζ : TestForm I M 2, (∀ x v, 0 ≤ TestForm.formEquiv ζ x ![v, J x v]) → 0 ≤ T ζ

variable {T S : Current I M 2}

/-- A current is positive if and only if it is nonnegative on every test two-form that is
nonnegative on complex lines. -/
theorem isPositive_iff : IsPositive J T ↔
    ∀ ζ : TestForm I M 2, (∀ x v, 0 ≤ TestForm.formEquiv ζ x ![v, J x v]) → 0 ≤ T ζ :=
  Iff.rfl

/-- A positive current is nonnegative on every test two-form that is nonnegative on complex
lines. -/
theorem IsPositive.apply_nonneg (hT : IsPositive J T) {ζ : TestForm I M 2}
    (hζ : ∀ x v, 0 ≤ TestForm.formEquiv ζ x ![v, J x v]) : 0 ≤ T ζ :=
  isPositive_iff.1 hT ζ hζ

/-- The zero current is positive. -/
theorem isPositive_zero : IsPositive J (0 : Current I M 2) :=
  isPositive_iff.2 fun _ _ ↦ by rw [_root_.zero_apply]

/-- A sum of positive currents is positive. -/
theorem IsPositive.add (hT : IsPositive J T) (hS : IsPositive J S) : IsPositive J (T + S) :=
  isPositive_iff.2 fun _ hζ ↦ by
    rw [_root_.add_apply]
    exact add_nonneg (hT.apply_nonneg hζ) (hS.apply_nonneg hζ)

/-- A nonnegative multiple of a positive current is positive. -/
theorem IsPositive.smul (hT : IsPositive J T) {c : ℝ} (hc : 0 ≤ c) : IsPositive J (c • T) :=
  isPositive_iff.2 fun _ hζ ↦ by
    rw [_root_.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hT.apply_nonneg hζ)

/-- **Weak limits of positive currents are positive**: a current which is a cluster point, for
convergence on each test form, of a family of currents that are eventually positive is positive. -/
theorem IsPositive.of_mapClusterPt {ι : Type*} {l : Filter ι} {u : ι → Current I M 2}
    (hT : MapClusterPt (⇑T) l fun i ↦ ⇑(u i)) (hu : ∀ᶠ i in l, IsPositive J (u i)) :
    IsPositive J T := by
  refine isPositive_iff.2 fun ζ hζ ↦ ?_
  have hclosed : IsClosed {t : TestForm I M 2 → ℝ | 0 ≤ t ζ} :=
    isClosed_le continuous_const (continuous_apply ζ)
  exact hclosed.mem_of_mapClusterPt hT (hu.mono fun _ hi ↦ hi.apply_nonneg hζ)

/-- **A positive current is monotone on complex lines**: if `|φ(v, J v)| ≤ C θ(v, J v)` for every
tangent vector `v`, then `|T φ| ≤ C T θ`. -/
theorem IsPositive.abs_apply_le (hT : IsPositive J T) {φ θ : TestForm I M 2} {C : ℝ}
    (h : ∀ x v, |TestForm.formEquiv φ x ![v, J x v]| ≤
      C * TestForm.formEquiv θ x ![v, J x v]) : |T φ| ≤ C * T θ := by
  -- `C θ + a φ` is nonnegative on complex lines for `a = ± 1`.
  have hpair (a : ℝ) (ha : |a| ≤ 1) : 0 ≤ C * T θ + a * T φ := by
    have hnonneg : 0 ≤ T (C • θ + a • φ) := hT.apply_nonneg fun x v ↦ by
      have h₁ : |a * TestForm.formEquiv φ x ![v, J x v]| ≤
          C * TestForm.formEquiv θ x ![v, J x v] := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (h x v)
      rw [TestForm.formEquiv.map_add, TestForm.formEquiv.map_smul, TestForm.formEquiv.map_smul]
      simp only [BundleTest.add_apply, BundleTest.smul_apply, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul]
      linarith [neg_le_of_abs_le h₁]
    rwa [map_add, map_smul, map_smul] at hnonneg
  exact abs_le.2 ⟨by linarith [hpair 1 (by simp)], by linarith [hpair (-1) (by simp)]⟩

/-- **A positive current is monotone on complex lines**: if `φ(v, J v) ≤ θ(v, J v)` for every
tangent vector `v`, then `T φ ≤ T θ`. -/
theorem IsPositive.apply_mono (hT : IsPositive J T) {φ θ : TestForm I M 2}
    (h : ∀ x v, TestForm.formEquiv φ x ![v, J x v] ≤ TestForm.formEquiv θ x ![v, J x v]) :
    T φ ≤ T θ := by
  have hnonneg : 0 ≤ T (θ - φ) := hT.apply_nonneg fun x v ↦ by
    rw [TestForm.formEquiv_sub_apply, _root_.sub_apply]
    exact sub_nonneg.2 (h x v)
  rwa [map_sub, sub_nonneg] at hnonneg

/-- **The values of a positive current on cutoffs of a form add up to at most its value on the
form.** Let `θ` be a test two-form which is nonnegative on complex lines, and let `f i` be finitely
many smooth functions with `∑ i, f i ≤ 1`. Then `∑ i, T (f i θ) ≤ T θ`: by linearity the left side
is `T ((∑ i, f i) θ)`, and by positivity this is at most `T θ`. -/
theorem IsPositive.sum_apply_smulLeftCLM_le (hT : IsPositive J T) {κ : Type*} (t : Finset κ)
    {f : κ → C^∞⟮I, M; ℝ⟯} (hf : ∀ x, ∑ i ∈ t, f i x ≤ 1) {θ : TestForm I M 2}
    (hθ : ∀ x v, 0 ≤ TestForm.formEquiv θ x ![v, J x v]) :
    ∑ i ∈ t, T (BundleTest.smulLeftCLM (f i) θ) ≤ T θ := by
  rw [← map_sum]
  refine hT.apply_mono fun x v ↦ ?_
  rw [TestForm.formEquiv_sum_smulLeftCLM_apply, ← Finset.sum_smul, _root_.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left (hθ x v) (hf x)

section Mass

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The mass of a positive current is controlled by its pairing with a taming form.** Let `θ` be
a test two-form that is nonnegative on the complex lines of `J` and tames `J` on a set `U`:
`θ(v, J v) ≥ c₀ |v|²` with `c₀ > 0`, and `|J v| ≤ K |v|` with `K ≥ 0`, for `v` tangent at a point
of `U`. Then the local mass of a positive current `T` on `U` is at most `(K / c₀) T θ`. -/
theorem IsPositive.localMass_le (hT : IsPositive J T) {U : Set M} {θ : TestForm I M 2}
    {c₀ K : ℝ} (hc₀ : 0 < c₀) (hK : 0 ≤ K) (hθ : ∀ x v, 0 ≤ TestForm.formEquiv θ x ![v, J x v])
    (hθU : ∀ x ∈ U, ∀ v, c₀ * ‖v‖ ^ 2 ≤ TestForm.formEquiv θ x ![v, J x v])
    (hJ : ∀ x ∈ U, ∀ v : TangentSpace I x, ‖J x v‖ ≤ K * ‖v‖) :
    localMass T U ≤ ENNReal.ofReal (K / c₀ * T θ) := by
  refine localMass_le_iff.2 fun φ hφU hφ ↦ ?_
  have hKc : 0 ≤ K / c₀ := div_nonneg hK hc₀.le
  -- On complex lines, `|φ(v, J v)| ≤ (K / c₀) θ(v, J v)` at every point.
  have hline (x : M) (v : TangentSpace I x) : |TestForm.formEquiv φ x ![v, J x v]| ≤
      K / c₀ * TestForm.formEquiv θ x ![v, J x v] := by
    by_cases hxφ : x ∈ closure {x | φ x ≠ 0}
    · have hxU := hφU hxφ
      calc |TestForm.formEquiv φ x ![v, J x v]|
          ≤ ‖TestForm.formEquiv φ x‖ * (‖v‖ * ‖J x v‖) := by
            refine (Real.norm_eq_abs _).symm.trans_le
              ((ContinuousAlternatingMap.le_opNorm _ _).trans_eq ?_)
            rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        _ ≤ 1 * (‖v‖ * (K * ‖v‖)) := by
            gcongr
            exacts [hφ x, hJ x hxU v]
        _ = K / c₀ * (c₀ * ‖v‖ ^ 2) := by field_simp
        _ ≤ K / c₀ * TestForm.formEquiv θ x ![v, J x v] :=
            mul_le_mul_of_nonneg_left (hθU x hxU v) hKc
    · rw [TestForm.formEquiv_eq_zero_of_notMem_tsupport hxφ]
      simpa using mul_nonneg hKc (hθ x v)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hT.abs_apply_le hline)

end Mass

end Current

/-! ### Taming forms -/

section Tames

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {σ : SmoothTwoForm I M}

/-- **Positive currents have locally finite mass** on a σ-compact Hausdorff manifold, for any
continuous Riemannian metric. -/
theorem Current.IsPositive.hasLocallyFiniteMass [T2Space M] [SigmaCompactSpace M]
    {T : Current I M 2} (hT : Current.IsPositive J T) : T.HasLocallyFiniteMass := by
  -- Some smooth two-form `σ` tames `J`.
  obtain ⟨σ, hσJ⟩ := J.exists_compatible
  have hσ : σ.Tames J := hσJ.tames
  refine Current.hasLocallyFiniteMass_iff_localMass_ne_top.2 fun A hA ↦ ?_
  obtain ⟨c₀, hc₀, K, hK, h⟩ := hσ.exists_mul_norm_sq_le_and_norm_le hA
  -- Cut `σ` off by a compactly supported function with values in `[0, 1]`, equal to one on `A`.
  obtain ⟨χ, hχ, hχ₁, hχc, -, hχ₀₁⟩ :=
    hA.exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ _)
  let g : C^∞⟮I, M; ℝ⟯ := ⟨χ, hχ⟩
  have hval : (SmoothForm.funSMulₗ g σ).val = fun x ↦ χ x • σ.val x := SmoothForm.coe_funSMulₗ g σ
  let θ : TestForm I M 2 := TestForm.ofSmoothForm (SmoothForm.funSMulₗ g σ)
    (hχc.of_isClosed_subset (isClosed_tsupport _) (by
      rw [hval]
      exact tsupport_smul_subset_left _ _))
  have hθ (x : M) (v : TangentSpace I x) :
      TestForm.formEquiv θ x ![v, J x v] = χ x * σ.eval₂ x v (J x v) := by
    rw [TestForm.coe_formEquiv_ofSmoothForm, hval, _root_.smul_apply, smul_eq_mul,
      SmoothBundleForm.eval₂_apply]
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hT.localMass_le (θ := θ) hc₀ hK
    (fun x v ↦ ?_) (fun x hx v ↦ ?_) fun x hx v ↦ (h x hx v).2)
  · rw [hθ]
    exact mul_nonneg (hχ₀₁ x).1 (hσ.eval₂_nonneg x v)
  · rw [hθ, hχ₁.self_of_nhdsSet x hx, one_mul]
    exact (h x hx v).1

/-- **On a compact manifold the mass of a positive current is controlled by its pairing with a
taming form.** For a two-form `σ` taming `J` and a continuous Riemannian metric on a compact
manifold, there is a constant `C` with `mass T ≤ C T(σ)` for every positive current `T`. -/
theorem SmoothTwoForm.Tames.exists_mass_le [CompactSpace M] (hσ : σ.Tames J) :
    ∃ C : ℝ≥0, ∀ T : Current I M 2, Current.IsPositive J T → Current.mass T ≤
      C * ENNReal.ofReal (T (TestForm.ofSmoothForm σ (isClosed_tsupport _).isCompact)) := by
  obtain ⟨c₀, hc₀, K, hK, h⟩ := hσ.exists_mul_norm_sq_le_and_norm_le isCompact_univ
  refine ⟨(K / c₀).toNNReal, fun T hT ↦ ?_⟩
  rw [← Current.localMass_univ]
  refine (hT.localMass_le hc₀ hK (fun x v ↦ ?_) (fun x hx v ↦ ?_)
    fun x hx v ↦ (h x hx v).2).trans_eq (ENNReal.ofReal_mul (by positivity))
  · rw [TestForm.coe_formEquiv_ofSmoothForm]
    exact (hσ.eval₂_nonneg x v).trans_eq (SmoothBundleForm.eval₂_apply σ x v (J x v))
  · rw [TestForm.coe_formEquiv_ofSmoothForm]
    exact (h x hx v).1.trans_eq (SmoothBundleForm.eval₂_apply σ x v (J x v))

end Tames

end TauCeti
