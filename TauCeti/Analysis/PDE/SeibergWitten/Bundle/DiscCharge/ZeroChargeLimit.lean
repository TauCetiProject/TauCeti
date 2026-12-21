/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Continuous
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.Circle.Normalize
import TauCeti.Topology.VectorBundle.Contractible
import TauCeti.Topology.VectorBundle.Smul

/-!
# The framing sections of Hermitian lines form a section zero-charge limit

Let `(V, J, ∇ₖ)` be Hermitian lines on one bundle `V` over a finite-dimensional boundaryless
manifold `M`, along a filter `l`, with smooth sections `αₖ` and cutoff currents
`Θₖ = d(χ(|αₖ|²) τₖ) - fₖ` (`CovariantDerivative.cutoffCurrent`) converging as distributions. In
Taubes's reconstruction of a pseudoholomorphic curve from Seiberg–Witten solutions at large
parameter, `V` is the twisting line `E` and `αₖ` its framing sections. Two kinds of integers are
attached to a disc `σ`:

* the **framed charge**, the degree of the boundary loop `⟪e, αₖ / |αₖ|⟫ + i ⟪J e, αₖ / |αₖ|⟫`
  of the coordinates of `αₖ / |αₖ|` in a unit frame `(e, J e)` along `σ` (`TauCeti.frameCoord`),
  for a boundary circle in the vacuum region; these stabilize along `l`
  (`CovariantDerivative.IsHermitianLine.exists_int_eventually_degree_toBasedLoop_eq`);
* the **zero charge** `ContinuousMap.sectionZeroCharge`, the number of zeros of `αₖ ∘ σ` counted
  with their topological multiplicities, defined for sections of a complex line bundle; its
  eventual values along a section zero-charge limit (`TauCeti.IsSectionZeroChargeLimit`) obey the
  vacuum, homotopy, degree and additivity laws of a positive cohomology assignment other than
  positivity.

This file identifies the two, when the complex structure of the bundle is multiplication by `i`,
`J v = i v`, so that `(V, J)` is the complex line underlying the Hermitian line.

* **Framed charges are zero charges.** On a complex line bundle with fibre inner products for which
  multiplication by `i` is skew-adjoint, if every zero of `α ∘ σ` lies in the open disc of radius
  `r < 1`, the zero charge of `σ` for `α` is the degree of the boundary loop at radius `r` in any
  continuous unit frame `e` along `σ` (`ContinuousMap.sectionZeroCharge_eq_degree_toBasedLoop`).
  In the complex-linear frame `t ↦ t e` the coordinate of `α` is `⟪e, α⟫ + i ⟪J e, α⟫`
  (`TauCeti.frameCoord_smul_eq_of_norm_eq_one`), so the zero charge is the winding number of this
  coordinate (`ContinuousMap.zeroCharge_eq_degree_toBasedLoop`). No connection is involved.
* **The framing sections form a section zero-charge limit.** Let `Z` be closed, and suppose that on
  every compact set missing `Z` the sections are eventually in the vacuum, `αₖ ≠ 0` and
  `χ(|αₖ|²) = 1`. Then the sections `αₖ` form a section zero-charge limit with support `Z`
  (`CovariantDerivative.IsHermitianLine.isSectionZeroChargeLimit`). For a disc `σ` with `σ⁻¹(Z)` in
  the open disc of radius `ρ₀`, cut off at radius `ρ > ρ₀`, the zeros of `αₖ ∘ σ` eventually lie in
  a disc of radius `r < 1` whose boundary circle is mapped into the vacuum, so its zero charges are
  framed charges at radius `r`, which stabilize.

So the limit zero charges `TauCeti.limitSectionZeroCharge` of the framing sections are the stable
framed charges, and the laws of `TauCeti.IsSectionZeroChargeLimit`
(`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_comp`,
`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_eq_of_homotopy`,
`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_eq_sum_of_isOpenEmbedding`) are the
proper-degree, homotopy and additivity laws of the framed charges on the manifold.

## Main results

* `ContinuousMap.sectionZeroCharge_eq_degree_toBasedLoop`: the zero charge of a disc is the degree
  of a boundary loop of the section in a unit frame.
* `CovariantDerivative.IsHermitianLine.isSectionZeroChargeLimit`: the framing sections of Hermitian
  lines with converging cutoff currents form a section zero-charge limit.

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

/-! ### Framed charges are zero charges -/

namespace ContinuousMap

variable {Y : Type*} [TopologicalSpace Y] {V : Y → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [IsContinuousRiemannianBundle ℂ V]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℂ ℂ V] {J : Π x : Y, V x →L[ℝ] V x}

/-- The complex-linear frame `t ↦ t e` of a complex line `V x` whose complex structure `J x` is
multiplication by `i`, for a unit vector `e`; its inverse takes the coordinates in the frame
`(e, J e)`. -/
private def unitFrame (hJ : ∀ x (v : V x), J x v = Complex.I • v)
    (hJs : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b)) {x : Y} {e : V x}
    (he : ‖e‖ = 1) :
    ℂ ≃L[ℂ] V x where
  toFun t := t • e
  map_add' s t := add_smul s t e
  map_smul' s t := smul_assoc s t e
  invFun v := frameCoord (J x) e v
  left_inv t := by
    simp [frameCoord_smul_self (hJ x) (hJs x), he]
  right_inv v := frameCoord_smul_eq_of_norm_eq_one (hJ x) (hJs x)
    ((VectorBundle.finrank_eq ℝ ℂ V x).trans Complex.finrank_real_complex) he v
  continuous_toFun := continuous_id.smul continuous_const
  continuous_invFun := by
    simp only [frameCoord_def]
    exact (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).add
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
        continuous_const)

/-- **Framed charges are zero charges.** Let `V` be a complex line bundle with fibre inner products
for which multiplication by `i`, written `J`, is skew-adjoint, `α` a continuous section and `σ` a
disc. If every zero of `α ∘ σ` lies in the open disc of radius `r < 1`, then the zero charge of
`σ` for `α` is the degree of the loop `ζ ↦ ⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` at `σ(r ζ)`, for every
continuous unit section `e` of `V` along `σ`. -/
theorem sectionZeroCharge_eq_degree_toBasedLoop (hJ : ∀ x (v : V x), J x v = Complex.I • v)
    (hJs : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b)) {α : Π x : Y, V x}
    (hα : Continuous fun x ↦ TotalSpace.mk' ℂ (E := V) x (α x)) {σ : C(𝔻, Y)}
    {e : Π z : 𝔻, V (σ z)} (he : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (σ z) (e z))
    (he₁ : ∀ z, ‖e z‖ = 1) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hzero : ∀ z : 𝔻, α (σ z) = 0 → ‖(z : ℂ)‖ < r) {d : C(Circle, Circle)}
    (hd : ∀ (ζ : Circle) (hζ : ‖(r : ℂ) * ζ‖ < 1), (d ζ : ℂ) =
      frameCoord (J (σ (Complex.UnitDisc.mk _ hζ))) (e (Complex.UnitDisc.mk _ hζ))
        (‖α (σ (Complex.UnitDisc.mk _ hζ))‖⁻¹ • α (σ (Complex.UnitDisc.mk _ hζ)))) :
    sectionZeroCharge ⟨_, hα⟩ σ = Circle.degree d.toBasedLoop := by
  have hJJ (x : Y) (v : V x) : J x (J x v) = -v := by simp [hJ, smul_smul]
  have hV (x : Y) : Module.finrank ℝ (V x) = 2 :=
    (VectorBundle.finrank_eq ℝ ℂ V x).trans Complex.finrank_real_complex
  -- In the complex-linear frame `t ↦ t e`, the coordinate of `α` is its frame coordinate `c`.
  have hJe : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (σ z) (J (σ z) (e z)) := by
    simpa only [hJ] using Continuous.smul_totalSpace (𝕜 := ℂ) continuous_const he
  have hασ : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (σ z) (α (σ z)) := hα.comp σ.continuous
  let c : C(𝔻, ℂ) := ⟨fun z ↦ frameCoord (J (σ z)) (e z) (α (σ z)), by
    simp only [frameCoord_def]
    exact (Complex.continuous_ofReal.comp (he.inner_bundle hασ)).add
      ((Complex.continuous_ofReal.comp (hJe.inner_bundle hασ)).mul continuous_const)⟩
  have hφ : Continuous fun q : 𝔻 × ℂ ↦
      TotalSpace.mk' ℂ (E := V) (σ q.1) (unitFrame hJ hJs (he₁ q.1) q.2) :=
    Continuous.smul_totalSpace (𝕜 := ℂ) continuous_snd (he.comp continuous_fst)
  have hc (z : 𝔻) : TotalSpace.mk' ℂ (E := V) (σ z) (unitFrame hJ hJs (he₁ z) (c z)) =
      (⟨_, hα⟩ : C(Y, TotalSpace ℂ V)) (σ z) :=
    congrArg (TotalSpace.mk' ℂ (σ z)) ((unitFrame hJ hJs (he₁ z)).apply_symm_apply (α (σ z)))
  rw [sectionZeroCharge_eq_zeroCharge _ hφ hc]
  refine zeroCharge_eq_degree_toBasedLoop (z₀ := 0) hr (closedBall_subset_ball hr₁)
    (fun z hz ↦ mem_ball_zero_iff.2 (hzero z ?_)) fun ζ hζ ↦ ?_
  · by_contra hα₀
    exact frameCoord_ne_zero (hJs _) (hJJ _) (hV _) (fun h ↦ by simpa [h] using he₁ z) hα₀ hz
  · have hζ' : ‖(r : ℂ) * ζ‖ < 1 := by simpa using hζ
    have hmk : Complex.UnitDisc.mk _ hζ = Complex.UnitDisc.mk _ hζ' := by
      congr 1
      exact zero_add _
    rw [hmk, hd ζ hζ']
    simp only [c, coe_mk, id_apply, frameCoord_smul_right, norm_frameCoord (hJs _) (hJJ _) (hV _),
      he₁, one_mul, div_eq_inv_mul, Complex.ofReal_inv]

/-- A framed charge read through a disc in `ℂ`: if every zero of `α ∘ G` on `𝔻` lies in the open
disc of radius `r < 1`, and every boundary loop at radius `r` in the unit frame `e` has degree `n`,
then the zero charge of `G` on `𝔻` is `n`. -/
private theorem sectionZeroCharge_comp_coe_eq (hJ : ∀ x (v : V x), J x v = Complex.I • v)
    (hJs : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b)) {α : Π x : Y, V x}
    (hα : Continuous fun x ↦ TotalSpace.mk' ℂ (E := V) x (α x)) (G : C(ℂ, Y))
    {e : Π z, V (G z)} (he : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (G z) (e z))
    (he₁ : ∀ z, ‖e z‖ = 1) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hzero : ∀ z : 𝔻, α (G z) = 0 → ‖(z : ℂ)‖ < r) {n : ℤ}
    (hn : ∀ d : C(Circle, Circle), (∀ ζ : Circle, (d ζ : ℂ) =
      frameCoord (J (G (r * ζ))) (e (r * ζ)) (‖α (G (r * ζ))‖⁻¹ • α (G (r * ζ)))) →
      Circle.degree d.toBasedLoop = n) :
    sectionZeroCharge ⟨_, hα⟩ (G.comp ⟨(↑), Complex.UnitDisc.continuous_coe⟩) = n := by
  have hJJ (x : Y) (v : V x) : J x (J x v) = -v := by simp [hJ, smul_smul]
  have hV (x : Y) : Module.finrank ℝ (V x) = 2 :=
    (VectorBundle.finrank_eq ℝ ℂ V x).trans Complex.finrank_real_complex
  have hcirc : Continuous fun ζ : Circle ↦ (r : ℂ) * ζ := continuous_const.mul continuous_subtypeVal
  -- The section has no zero on the circle of radius `r`.
  have hne (ζ : Circle) : α (G (r * ζ)) ≠ 0 := fun h ↦ by
    have hζ : ‖(r : ℂ) * ζ‖ < 1 := by simpa [abs_of_pos hr] using hr₁
    have := hzero (Complex.UnitDisc.mk _ hζ) (by rwa [Complex.UnitDisc.coe_mk])
    simp [abs_of_pos hr] at this
  -- The boundary loop of `α` at radius `r` in the frame `e`.
  have hJe : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (G z) (J (G z) (e z)) := by
    simpa only [hJ] using Continuous.smul_totalSpace (𝕜 := ℂ) continuous_const he
  have hαG : Continuous fun ζ : Circle ↦ TotalSpace.mk' ℂ (E := V) (G (r * ζ)) (α (G (r * ζ))) :=
    hα.comp (G.continuous.comp hcirc)
  let f : C(Circle, ℂ) := ⟨fun ζ ↦ frameCoord (J (G (r * ζ))) (e (r * ζ)) (α (G (r * ζ))), by
    simp only [frameCoord_def]
    exact (Complex.continuous_ofReal.comp ((he.comp hcirc).inner_bundle hαG)).add
      ((Complex.continuous_ofReal.comp ((hJe.comp hcirc).inner_bundle hαG)).mul continuous_const)⟩
  have hf (ζ : Circle) : f ζ ≠ 0 :=
    frameCoord_ne_zero (hJs _) (hJJ _) (hV _) (fun h ↦ by simpa [h] using he₁ (r * ζ)) (hne ζ)
  have hd (ζ : Circle) : ((f.normalizeToCircle hf ζ : Circle) : ℂ) =
      frameCoord (J (G (r * ζ))) (e (r * ζ)) (‖α (G (r * ζ))‖⁻¹ • α (G (r * ζ))) := by
    simp only [coe_normalizeToCircle_apply, f, coe_mk, frameCoord_smul_right,
      norm_frameCoord (hJs _) (hJJ _) (hV _), he₁, one_mul, div_eq_inv_mul, Complex.ofReal_inv]
  rw [← hn _ hd]
  exact sectionZeroCharge_eq_degree_toBasedLoop hJ hJs hα
    (σ := G.comp ⟨(↑), Complex.UnitDisc.continuous_coe⟩) (e := fun z : 𝔻 ↦ e z)
    (he.comp Complex.UnitDisc.continuous_coe) (fun z ↦ he₁ z) hr hr₁ hzero fun ζ _ ↦ hd ζ

end ContinuousMap

/-! ### The framing sections form a section zero-charge limit -/

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  [IsContMDiffRiemannianBundle I ∞ ℂ V]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℂ ℂ V] {J : Π x : M, V x →L[ℝ] V x}

/-- **The framing sections of Hermitian lines form a section zero-charge limit.** Let `(V, J, ∇ₖ)`
be Hermitian lines on one bundle over a finite-dimensional boundaryless manifold `M`, along a
filter `l`, whose complex structure is multiplication by `i`, with smooth sections `αₖ` and a
smooth cutoff `χ` vanishing near `0`, whose cutoff currents `Θₖ` converge as distributions in the
preferred charts. Let `Z` be a closed set such that on every compact set missing `Z` the sections
are eventually in the vacuum, `αₖ ≠ 0` and `χ(|αₖ|²) = 1`. Then the sections `αₖ` form a section
zero-charge limit with support `Z`: the zero charges of every disc whose preimage of `Z` stays off
its boundary stabilize. -/
theorem isSectionZeroChargeLimit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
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
    {Z : Set M} (hZ : IsClosed Z)
    (hvac : ∀ K, IsCompact K → Disjoint K Z →
      ∀ᶠ k in l, ∀ y ∈ K, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1) :
    IsSectionZeroChargeLimit l
      (fun k ↦ ⟨fun x ↦ TotalSpace.mk' ℂ (E := V) x (α k x), (hα k).continuous⟩) Z := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := ℂ)
    (V := V)
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine ⟨fun K hK hKZ ↦ (hvac K hK hKZ).mono fun k hk y hy ↦ (hk y hy).1, ?_⟩
  intro σ ρ₀ ρ hρ hρ₁ hρ₀ hσ
  -- Read the zero charges at a radius `r` between `ρ₀` and `1`.
  obtain ⟨r, hr, hr₁, hρ₀r⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ρ₀ < r := by
    have hmax : max ρ₀ 0 < 1 := max_lt (hρ₀.trans hρ₁) one_pos
    exact ⟨(max ρ₀ 0 + 1) / 2, by linarith [le_max_right ρ₀ 0], by linarith,
      by linarith [le_max_left ρ₀ 0]⟩
  -- The cut-off disc `σ ∘ D_ρ` is the restriction to `𝔻` of `G = σ ∘ R_ρ` on `ℂ`.
  let G : C(ℂ, M) := σ.comp (radialRetractionToUnitDisc ρ hρ hρ₁)
  -- Off the disc of radius `r`, `G` misses `Z`; there the sections are eventually in the vacuum.
  have hA : IsCompact (G '' (closedBall 0 1 \ ball 0 r)) :=
    ((isCompact_closedBall 0 1).diff isOpen_ball).image G.continuous
  have hAZ : G '' (closedBall 0 1 \ ball 0 r) ⊆ Zᶜ := by
    rintro _ ⟨w, ⟨-, hw⟩, rfl⟩ hwZ
    exact hw (mem_ball_zero_iff.2
      ((norm_lt_of_norm_coe_radialRetractionToUnitDisc_apply_lt (hσ _ hwZ) hρ₀.le).trans hρ₀r))
  obtain ⟨K, hK, hAK, hKZ⟩ := exists_compact_between hA hZ.isOpen_compl hAZ
  have hvacK := hvac K hK (subset_compl_iff_disjoint_right.1 hKZ)
  have hsphere : MapsTo G (sphere 0 r) (interior K) := fun w hw ↦ hAK ⟨w,
    ⟨closedBall_subset_closedBall hr₁.le (sphere_subset_closedBall hw),
      fun h ↦ (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 hw)⟩, rfl⟩
  -- The framed charges at radius `r` stabilize.
  obtain ⟨n, hn⟩ := exists_int_eventually_degree_toBasedLoop_eq hL hα hχ hχ₀ hlim hr
    G.continuous.continuousOn isOpen_interior hsphere
    (hvacK.mono fun k hk y hy ↦ hk y (interior_subset hy))
  -- A continuous unit section `e` of `V` along `G`.
  obtain ⟨w, hw, hw₀⟩ := TauCeti.exists_continuous_ne_zero_along (𝕜 := ℝ) (F := ℂ) (E := V)
    G.continuous
  let e : Π z, V (G z) := fun z ↦ ‖w z‖⁻¹ • w z
  have he : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (G z) (e z) :=
    Continuous.smul_totalSpace (𝕜 := ℝ)
      (hw.norm_bundle.inv₀ fun z ↦ norm_ne_zero_iff.2 (hw₀ z)) hw
  have he₁ (z : ℂ) : ‖e z‖ = 1 := norm_smul_inv_norm (hw₀ z)
  -- Eventually the zero charge of the cut-off disc is the framed charge at radius `r`.
  refine ⟨n, ?_⟩
  filter_upwards [hn, hvacK] with k hkn hkv
  have hτ : σ.comp (discRetraction ρ hρ hρ₁) = G.comp ⟨(↑), Complex.UnitDisc.continuous_coe⟩ :=
    ContinuousMap.ext fun z ↦ by simp [G]
  rw [hτ]
  refine ContinuousMap.sectionZeroCharge_comp_coe_eq hJ (hL k).inner_apply_left
    (hα k).continuous G he he₁ hr hr₁ (fun z hz ↦ ?_)
    (hkn e he.continuousOn fun z _ ↦ he₁ z)
  -- The zeros of `αₖ ∘ G` on `𝔻` lie in the disc of radius `r`.
  by_contra hzr
  refine (hkv _ (interior_subset
    (hAK ⟨z, ⟨mem_closedBall_zero_iff.2 z.norm_lt_one.le, fun h ↦ hzr ?_⟩, rfl⟩))).1 hz
  exact mem_ball_zero_iff.1 h

end CovariantDerivative.IsHermitianLine
