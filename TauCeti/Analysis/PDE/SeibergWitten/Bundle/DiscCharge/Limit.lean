/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Continuous
public import TauCeti.Geometry.Manifold.Current.FormCurrent
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge
import TauCeti.Geometry.Manifold.Current.Coefficients
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.Circle.Normalize
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.VectorBundle.Contractible
import TauCeti.Topology.VectorBundle.Smul

/-!
# The framing sections of Hermitian lines with converging cutoff currents

Let `(V, J, ∇ₖ)` be Hermitian lines on one bundle `V` over a finite-dimensional boundaryless
manifold `M`, along a filter `l`, with smooth sections `αₖ` and cutoff currents
`Θₖ = d(χ(|αₖ|²) τₖ) - fₖ` (`CovariantDerivative.cutoffCurrent`). Suppose that

* the cutoff currents converge as distributions in the preferred charts, and
* every point off a set `Z ⊆ M` has a neighbourhood that eventually lies in the vacuum region
  `{χ(|αₖ|²) = 1}`.

When `V` is the complex line bundle whose multiplication by `i` is `J`, the sections `αₖ` are then
a section zero-charge limit with support `Z`
(`CovariantDerivative.IsHermitianLine.isSectionZeroChargeLimit_of_tendsto`, see
`TauCeti.IsSectionZeroChargeLimit`): on every compact set missing `Z` they eventually vanish
nowhere, and the zero charges `ContinuousMap.sectionZeroCharge` of every disc `σ ∘ D_ρ` cut off at
radius `ρ < 1` are eventually constant, when `σ` sends no point of norm at least `ρ₀ < ρ` into `Z`.
On an oriented four-manifold the first hypothesis follows from the weak convergence of the currents
`∫ Θₖ ∧ ·`, and the second from eventual vacuum on the compact sets missing a closed set `Z`
(`CovariantDerivative.IsHermitianLine.isSectionZeroChargeLimit_of_tendsto_formCurrent`).

The framed charges of Taubes's reconstruction are degrees of boundary loops of `αₖ` in a unit frame
`(e, J e)` of `V`, and they stabilize for continuous discs
(`CovariantDerivative.IsHermitianLine.exists_int_eventually_degree_toBasedLoop_eq`). They are the
zero charges: along a disc, `V` has a complex frame `φ`, in which `αₖ` has a coordinate `c`, and
the zero charge is the winding number of `c` along a circle enclosing its zeros
(`ContinuousMap.zeroCharge_eq_degree_toBasedLoop`). In the unit frame `e = φ(1) / |φ(1)|` the
frame coordinates of `αₖ / |αₖ|` are `c / |c|`, since frame coordinates are complex coordinates
when `J` is multiplication by `i` (`TauCeti.frameCoord_complex_smul_right`).

So the limit zero charges `TauCeti.limitSectionZeroCharge l α Z` obey the vacuum, homotopy, degree
and additivity laws of a positive cohomology assignment to `Z`
(`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_eq_zero`,
`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_eq_of_homotopy`,
`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_comp`,
`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_eq_sum_of_isOpenEmbedding`), and the
relations of `TauCeti.IsSectionZeroChargeLimit` with the first Chern class of `V` apply. Positivity
on pseudoholomorphic discs is neither used nor asserted. This is the manifold form of
`TauCeti.SeibergWitten.isZeroChargeLimit_of_tendsto`, for abelian Higgs pairs on a vector space.

## Main results

* `CovariantDerivative.IsHermitianLine.isSectionZeroChargeLimit_of_tendsto`: Hermitian lines whose
  cutoff currents converge as distributions, with vacuum off `Z`, have framing sections forming a
  section zero-charge limit with support `Z`.
* `CovariantDerivative.IsHermitianLine.isSectionZeroChargeLimit_of_tendsto_formCurrent`: the same
  when the currents of the cutoff currents converge weakly and `Z` is closed.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti
open Metric Topology TopologicalSpace
open TauCeti.Complex.UnitDisc
open scoped ContDiff Manifold Real Topology Complex.UnitDisc

noncomputable section

namespace CovariantDerivative.IsHermitianLine

/-! ### The vacuum region -/

section Vacuum

variable {M : Type*} [TopologicalSpace M] {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]

/-- If every point off `Z` has a neighbourhood eventually in the vacuum region
`{χ(|αₖ|²) = 1}`, then so does every compact set `K` missing `Z`, and there the sections `αₖ`
eventually vanish nowhere. -/
private theorem exists_isOpen_eventually_vacuum {ι : Type*} {l : Filter ι} {α : ι → Π x : M, V x}
    {χ : ℝ → ℝ} (hχ₀ : χ =ᶠ[𝓝 0] 0) {Z : Set M}
    (hvac : ∀ y ∉ Z, ∃ U ∈ 𝓝 y, ∀ᶠ k in l, ∀ x ∈ U, χ (‖α k x‖ ^ 2) = 1) {K : Set M}
    (hK : IsCompact K) (hKZ : Disjoint K Z) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ᶠ k in l, ∀ x ∈ O, α k x ≠ 0 ∧ χ (‖α k x‖ ^ 2) = 1 := by
  obtain ⟨O, hO, hKO, hOvac⟩ :=
    hK.exists_isOpen_eventually_forall fun y hy ↦ hvac y (Set.disjoint_left.1 hKZ hy)
  refine ⟨O, hO, hKO, hOvac.mono fun k hk x hx ↦ ⟨fun h0 ↦ ?_, hk x hx⟩⟩
  have h := hk x hx
  rw [h0, norm_zero, sq, zero_mul, hχ₀.eq_of_nhds] at h
  exact zero_ne_one h

end Vacuum

/-! ### Framed charges and zero charges -/


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  [IsContMDiffRiemannianBundle I ∞ ℂ V]
  {J : Π x : M, V x →L[ℝ] V x}

omit [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ ℂ V] in
/-- In a fibre of a Hermitian line whose complex structure `J` is multiplication by `i`, the
coordinates of the direction of `u • b` in the unit frame `b / |b|` are `u / |u|`. -/
private theorem frameCoord_inv_norm_smul_smul {cov : CovariantDerivative I ℂ V}
    (hL : cov.IsHermitianLine J) (hJ : ∀ x (v : V x), J x v = Complex.I • v) {x : M} {b : V x}
    (hb : b ≠ 0) (u : ℂ) :
    frameCoord (J x) (‖b‖⁻¹ • b) (‖u • b‖⁻¹ • (u • b)) = u / ‖u‖ := by
  set e₀ := ‖b‖⁻¹ • b
  have he₁ : ‖e₀‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hb
  have hbe : frameCoord (J x) e₀ b = ‖b‖ := by
    conv_lhs => rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hb) b]
    rw [frameCoord_smul_right, frameCoord_self (hL.inner_apply_left x), he₁]
    simp
  have hae : frameCoord (J x) e₀ (u • b) = u * ‖b‖ := by
    rw [frameCoord_complex_smul_right (hL.inner_apply_left x) (hJ x), hbe]
  have hna : ‖u • b‖ = ‖u‖ * ‖b‖ := by
    rw [← one_mul ‖u • b‖, ← he₁, ← hL.norm_frameCoord, hae, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
  rw [frameCoord_smul_right, hae, hna]
  push_cast
  field_simp

/-- The zero charge of a disc `τ` for a continuous section `a` of a Hermitian line whose complex
structure `J` is multiplication by `i` is the degree of a boundary loop of `a / |a|` in a unit
frame `e`, along a circle of radius `r` enclosing the zeros of `a ∘ τ`. The frame is defined on
all of `ℂ`, along `τ` composed with the radial retraction onto the closed disc of radius `r`. -/
private theorem exists_frame_sectionZeroCharge_eq_degree {cov : CovariantDerivative I ℂ V}
    (hL : cov.IsHermitianLine J) (hJ : ∀ x (v : V x), J x v = Complex.I • v) {a : Π x, V x}
    (ha : Continuous fun x ↦ TotalSpace.mk' ℂ (E := V) x (a x)) {τ : C(𝔻, M)} {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hzero : ∀ z : 𝔻, a (τ z) = 0 → ‖(z : ℂ)‖ < r) :
    ∃ e : Π w : ℂ, V (τ (radialRetractionToUnitDisc r hr.le hr₁ w)),
      Continuous (fun w ↦ TotalSpace.mk' ℂ (E := V) _ (e w)) ∧ (∀ w, ‖e w‖ = 1) ∧
      ∃ d : C(Circle, Circle), (∀ ζ : Circle, (d ζ : ℂ) =
        frameCoord (J (τ (radialRetractionToUnitDisc r hr.le hr₁ (r * ζ)))) (e (r * ζ))
          (‖a (τ (radialRetractionToUnitDisc r hr.le hr₁ (r * ζ)))‖⁻¹ •
            a (τ (radialRetractionToUnitDisc r hr.le hr₁ (r * ζ))))) ∧
        (⟨fun x ↦ TotalSpace.mk' ℂ x (a x), ha⟩ : C(M, TotalSpace ℂ V)).sectionZeroCharge τ =
          Circle.degree d.toBasedLoop := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := ℂ)
    (V := V)
  set s : C(M, TotalSpace ℂ V) := ⟨fun x ↦ TotalSpace.mk' ℂ x (a x), ha⟩
  set R := radialRetractionToUnitDisc r hr.le hr₁
  -- A complex frame `φ` of `V` along `τ`, in which `a ∘ τ` has the coordinate `c`.
  obtain ⟨φ, c, hφ, hc⟩ := exists_continuous_frame_coordinate (𝕜 := ℂ) (s.comp τ)
  have hzc : s.sectionZeroCharge τ = (ContinuousMap.id ℂ).zeroCharge c :=
    s.sectionZeroCharge_eq_zeroCharge hφ hc
  have hac (z : 𝔻) : a (τ z) = c z • φ z 1 := by
    rw [← (φ z).map_smul, smul_eq_mul, mul_one]
    exact (TotalSpace.mk_inj.1 (hc z)).symm
  -- The unit frame `e₀ = φ(1) / |φ(1)|` along `τ`.
  have hb : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (τ z) (φ z 1) :=
    hφ.comp (continuous_id.prodMk continuous_const)
  have hb₀ (z : 𝔻) : φ z 1 ≠ 0 := (φ z).map_ne_zero_iff.2 one_ne_zero
  have he₀ : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (τ z) (‖φ z 1‖⁻¹ • φ z 1) :=
    (hb.norm_bundle.inv₀ fun z ↦ norm_ne_zero_iff.2 (hb₀ z)).smul_totalSpace hb
  have he₁ (z : 𝔻) : ‖‖φ z 1‖⁻¹ • φ z 1‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (hb₀ z)
  -- In the frame `e₀`, the coordinates of `a / |a|` are `c / |c|`.
  have hcoord (z : 𝔻) : frameCoord (J (τ z)) (‖φ z 1‖⁻¹ • φ z 1) (‖a (τ z)‖⁻¹ • a (τ z)) =
      c z / ‖c z‖ := by
    rw [hac]
    exact frameCoord_inv_norm_smul_smul hL hJ (hb₀ z) (c z)
  -- On the circle of radius `r`, the coordinate `c` has no zero.
  have hc₀ (ζ : Circle) : c (R (r * ζ)) ≠ 0 := fun h0 ↦ by
    have h := hzero _ (by rw [hac, h0, zero_smul])
    rw [norm_coe_radialRetractionToUnitDisc_apply] at h
    simp [abs_of_pos hr] at h
  let f : C(Circle, ℂ) := ⟨fun ζ ↦ c (R (r * ζ)), by fun_prop⟩
  refine ⟨fun w ↦ ‖φ (R w) 1‖⁻¹ • φ (R w) 1, he₀.comp R.continuous, fun w ↦ he₁ (R w),
    f.normalizeToCircle hc₀, fun ζ ↦ ?_, ?_⟩
  · rw [ContinuousMap.coe_normalizeToCircle_apply, hcoord]
    simp only [f, ContinuousMap.coe_mk]
  · rw [hzc]
    refine ContinuousMap.zeroCharge_eq_degree_toBasedLoop (f := ContinuousMap.id ℂ) (z₀ := 0) hr
      (closedBall_subset_ball hr₁) (fun z hz ↦ mem_ball_zero_iff.2 (hzero z ?_)) fun ζ hζ ↦ ?_
    · rw [hac]
      simpa using hz
    -- On the circle of radius `r`, the radial retraction is the identity.
    have hmk : Complex.UnitDisc.mk _ hζ = R (r * ζ) := by
      rw [← Complex.UnitDisc.coe_inj, Complex.UnitDisc.coe_mk,
        coe_radialRetractionToUnitDisc_apply_of_norm_le (by simp [abs_of_pos hr]), zero_add]
    rw [ContinuousMap.coe_normalizeToCircle_apply, hmk]
    simp only [f, ContinuousMap.coe_mk, ContinuousMap.id_apply]

/-- **Framing sections with converging cutoff currents are a section zero-charge limit.** Let
`(V, J, ∇ₖ)` be Hermitian lines on one complex line bundle `V` over a finite-dimensional
boundaryless manifold `M`, along a filter `l`, with `J` the multiplication by `i`, smooth sections
`αₖ` and a smooth cutoff `χ` vanishing near `0`, whose cutoff currents `Θₖ` converge as
distributions in the preferred charts. Let every point off `Z` have a neighbourhood that
eventually lies in the vacuum region `{χ(|αₖ|²) = 1}`. Then the sections `αₖ` form a section
zero-charge limit with support `Z`: they eventually vanish nowhere on every compact set missing
`Z`, and the zero charges of every disc `σ` cut off at radius `ρ < 1` are eventually constant,
when `σ` sends no point of norm at least `ρ₀ < ρ` into `Z`. -/
theorem isSectionZeroChargeLimit_of_tendsto [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι}
    {cov : ι → CovariantDerivative I ℂ V} [∀ k, ContMDiffCovariantDerivative (cov k) ∞]
    (hL : ∀ k, (cov k).IsHermitianLine J) (hJ : ∀ x (v : V x), J x v = Complex.I • v)
    {α : ι → Π x : M, V x}
    (hα : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ (E := V) x (α k x))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {ν : Measure E} [ν.IsAddHaarMeasure]
    (hlim : ∀ (y : M) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E, ∃ L, Tendsto
        (fun k ↦ ∫ v, φ v * ((cov k).cutoffCurrent J χ (α k)).inChartAt y v m ∂ν) l (𝓝 L))
    {Z : Set M} (hvac : ∀ y ∉ Z, ∃ U ∈ 𝓝 y, ∀ᶠ k in l, ∀ x ∈ U, χ (‖α k x‖ ^ 2) = 1) :
    IsSectionZeroChargeLimit l
      (fun k ↦ ⟨fun x ↦ TotalSpace.mk' ℂ x (α k x), (hα k).continuous⟩) Z := by
  have hneK ⦃K : Set M⦄ (hK : IsCompact K) (hKZ : Disjoint K Z) :
      ∀ᶠ k in l, ∀ y ∈ K, α k y ≠ 0 := by
    obtain ⟨O, -, hKO, hO⟩ := exists_isOpen_eventually_vacuum hχ₀ hvac hK hKZ
    filter_upwards [hO] with k hk y hy using (hk y (hKO hy)).1
  refine ⟨hneK, fun σ ρ₀ ρ hρ hρ₁ hρ₀ hσ ↦ ?_⟩
  set τ := σ.comp (discRetraction ρ hρ hρ₁)
  have hconf := eventually_forall_mem_of_apply_discRetraction_eq_zero hneK hρ hρ₁
    (N := {z : 𝔻 | ‖(z : ℂ)‖ < ρ₀}) (Complex.UnitDisc.isOpen_setOf_norm_lt ρ₀)
    (fun z hz ↦ hz.trans hρ₀) hσ
  -- A circle of radius `r` between `ρ₀` and `1`, whose image under `τ` misses `Z`.
  obtain ⟨r, hr₀, hr₁⟩ := exists_between (max_lt (hρ₀.trans hρ₁) one_pos)
  have hr : 0 < r := (le_max_right _ _).trans_lt hr₀
  have hρ₀r : ρ₀ < r := (le_max_left _ _).trans_lt hr₀
  set R := radialRetractionToUnitDisc r hr.le hr₁
  have hKZ : Disjoint ((fun w ↦ τ (R w)) '' sphere 0 r) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hwZ
    have h := hσ _ hwZ
    rw [discRetraction_apply, norm_coe_radialRetractionToUnitDisc_apply,
      norm_coe_radialRetractionToUnitDisc_apply, mem_sphere_zero_iff_norm.1 hw, min_self] at h
    exact (lt_min hρ₀r hρ₀).not_ge h.le
  obtain ⟨O, hO, hKO, hOvac⟩ := exists_isOpen_eventually_vacuum hχ₀ hvac
    ((isCompact_sphere 0 r).image (τ.continuous.comp R.continuous)) hKZ
  -- The framed charges of `τ ∘ R` along the circle of radius `r` stabilize.
  obtain ⟨m, hm⟩ := exists_int_eventually_degree_toBasedLoop_eq hL hα hχ hχ₀ hlim
    (σ := fun w ↦ τ (R w)) hr (τ.continuous.comp R.continuous).continuousOn hO
    (fun w hw ↦ hKO ⟨w, hw, rfl⟩) hOvac
  refine ⟨m, ?_⟩
  -- They are the zero charges of `τ`.
  filter_upwards [hm, hconf] with k hk hkc
  obtain ⟨e, he, he₁, d, hd, hz⟩ := exists_frame_sectionZeroCharge_eq_degree (hL k) hJ
    (hα k).continuous (τ := τ) hr hr₁ (fun z hz ↦ (hkc z hz).trans hρ₀r)
  rw [hz]
  exact hk e he.continuousOn (fun w _ ↦ he₁ w) d hd

/-- **Framing sections whose cutoff currents converge weakly are a section zero-charge limit.** Let
`(V, J, ∇ₖ)` be Hermitian lines as in
`CovariantDerivative.IsHermitianLine.isSectionZeroChargeLimit_of_tendsto`, over an oriented
four-manifold, and let the currents `∫ Θₖ ∧ ·` of the cutoff currents converge on every test form.
If the sections are eventually in the vacuum region `{χ(|αₖ|²) = 1}` on every compact set missing
a closed set `Z`, then they form a section zero-charge limit with support `Z`. -/
theorem isSectionZeroChargeLimit_of_tendsto_formCurrent [FiniteDimensional ℝ E] [T2Space M]
    [I.Boundaryless] [SigmaCompactSpace M] {ι : Type*} {l : Filter ι}
    {cov : ι → CovariantDerivative I ℂ V} [∀ k, ContMDiffCovariantDerivative (cov k) ∞]
    (hL : ∀ k, (cov k).IsHermitianLine J) (hJ : ∀ x (v : V x), J x v = Complex.I • v)
    {α : ι → Π x : M, V x}
    (hα : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ (E := V) x (α k x))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {Z : Set M} (hZ : IsClosed Z)
    (hvac : ∀ K, IsCompact K → Disjoint K Z → ∀ᶠ k in l, ∀ y ∈ K, χ (‖α k y‖ ^ 2) = 1)
    {o : Manifold.Orientation I M (Fin (2 + 2))} {T : Current I M 2}
    (hT : ∀ ζ, Tendsto (fun k ↦ o.formCurrent (j := 2) (l := 2)
      ((cov k).cutoffCurrent J χ (α k)) ζ) l (𝓝 (T ζ))) :
    IsSectionZeroChargeLimit l
      (fun k ↦ ⟨fun x ↦ TotalSpace.mk' ℂ (E := V) x (α k x), (hα k).continuous⟩) Z := by
  borelize E
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  refine isSectionZeroChargeLimit_of_tendsto hL hJ hα hχ hχ₀ (ν := Measure.addHaar)
    (fun y φ hφ hφc hφs m ↦ o.exists_tendsto_integral_mul_inChartAt (fun k ↦
      ((isSmoothForm_def ∞ _).1 ((hL k).isSmoothForm_cutoffCurrent (hα k) hχ hχ₀)).continuous)
      (fun ζ ↦ ⟨_, hT ζ⟩) _ y hφ hφc hφs m) fun y hy ↦ ?_
  obtain ⟨K, hK, hyK, hKZ⟩ := exists_compact_subset hZ.isOpen_compl hy
  exact ⟨K, mem_interior_iff_mem_nhds.1 hyK, hvac K hK (subset_compl_iff_disjoint_right.1 hKZ)⟩

end CovariantDerivative.IsHermitianLine
