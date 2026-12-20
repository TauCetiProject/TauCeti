/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Stabilization
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.ClosedBall
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Degree
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection.Contractible
import TauCeti.Topology.Circle.Normalize
import TauCeti.Topology.VectorBundle.Contractible

/-!
# Framed charges of continuous discs for Hermitian lines

Let `(V, J, ∇ₖ)` be Hermitian lines on one bundle `V` over a finite-dimensional boundaryless
manifold `M`, along a filter `l`, with smooth sections `αₖ` and cutoff currents
`Θₖ = d(χ(|αₖ|²) τₖ) - fₖ` (`CovariantDerivative.cutoffCurrent`). In Taubes's reconstruction of a
pseudoholomorphic curve from Seiberg–Witten solutions at large parameter, the integers attached to
discs are the *framed charges*: for a disc `σ` whose boundary circle of radius `r` lies in the
vacuum region, where `αₖ ≠ 0` and `χ(|αₖ|²) = 1`, the degree of the boundary loop

`d ζ = ⟪e, αₖ / |αₖ|⟫ + i ⟪J e, αₖ / |αₖ|⟫`  at `σ(r ζ)`,

the coordinates of `αₖ / |αₖ|` in a unit frame `(e, J e)` of `V` along the disc. For a smooth disc
this degree is the charge `(2π)⁻¹ ∫ ψ σ^*Θₖ`
(`CovariantDerivative.IsHermitianLine.`
`integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree`),
and these charges are eventually constant when the cutoff currents converge as distributions
(`CovariantDerivative.IsHermitianLine.`
`exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq`).
The integers are needed for continuous discs as well, and this file extends the stabilization to
them: if the boundary circle of a disc `σ`, continuous on the closed disc, lies in an open set
that is eventually in the vacuum region, its framed charges are eventually one integer, in every
continuous unit frame along `σ`
(`CovariantDerivative.IsHermitianLine.exists_int_eventually_degree_toBasedLoop_eq`). This is the
manifold form of `TauCeti.SeibergWitten.exists_int_eventually_degree_toBasedLoop_eq`, for abelian
Higgs pairs on a vector space, where a frame is not needed.

The proof compares `σ` with a smooth disc in three steps.

* **The frame does not matter.** In a fibre, the coordinates `c_a(v) = ⟪a, v⟫ + i ⟪J a, v⟫`
  (`TauCeti.frameCoord`) of a vector `v` in the frames `(a, J a)` and `(b, J b)` satisfy
  `‖a‖² c_b(v) = conj (c_a(b)) c_a(v)`
  (`CovariantDerivative.IsHermitianLine.conj_frameCoord_mul_frameCoord`). Along a disc the factor
  `conj (c_a(b))` has no zero, and the boundary circle is nullhomotopic in the closed disc, so the
  boundary loops of a section in two frames have the same degree
  (`CovariantDerivative.IsHermitianLine.degree_toBasedLoop_eq_of_nullhomotopic`).
* **Relative approximation.** The disc `σ` is homotopic on the closed disc to a smooth disc `g`
  by a homotopy `H` that keeps the boundary circle in the vacuum region, and `g` maps the
  complement of the open disc there (`ContinuousOn.exists_contMDiff_homotopy_of_mapsTo_sphere`).
* **A boundary-avoiding homotopy.** Over the contractible space `[0, 1] × D` of the closed disc
  `D`, `V` has a continuous frame along `H` (`TauCeti.exists_continuous_frame`). In it the boundary
  loops of `αₖ` along `H` form a homotopy of loops avoiding zero, so their degrees at the two ends
  agree (`CovariantDerivative.IsHermitianLine.degree_toBasedLoop_eq_of_homotopy`).

For the smooth disc `g`, the degree in a smooth unit frame is the charge divided by `2π`, which
stabilizes; by the three steps so does the degree of `σ`.

## Main results

* `CovariantDerivative.IsHermitianLine.exists_int_eventually_degree_toBasedLoop_eq`: the framed
  charges of a continuous disc whose boundary circle lies eventually in the vacuum region are
  eventually one integer, in every continuous unit frame along the disc.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti
open Metric Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology ComplexConjugate

noncomputable section

namespace CovariantDerivative.IsHermitianLine

/-! ### Transport between fibres over equal points -/

section Fibre

variable {M : Type*} {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] {J : Π x : M, V x →L[ℝ] V x}

/-- Transporting both vectors to an equal base point does not change frame coordinates. -/
private theorem frameCoord_cast {x x' : M} (h : x = x') (a v : V x) :
    frameCoord (J x') (cast (congr_arg V h) a) (cast (congr_arg V h) v) = frameCoord (J x) a v := by
  subst h; rfl

omit [∀ x, InnerProductSpace ℝ (V x)] in
private theorem cast_ne_zero {x x' : M} (h : x = x') {a : V x} (ha : a ≠ 0) :
    cast (congr_arg V h) a ≠ 0 := by
  subst h; exact ha

omit [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] in
private theorem apply_eq_cast (α : Π x : M, V x) {x x' : M} (h : x = x') :
    α x' = cast (congr_arg V h) (α x) := by
  subst h; rfl

end Fibre

/-! ### Boundary circles of closed discs -/

/-- The boundary circle `ζ ↦ r ζ` of the closed disc of radius `r`. -/
private def circleLoop {r : ℝ} (hr : 0 < r) : C(Circle, closedBall (0 : ℂ) r) :=
  ⟨fun ζ ↦ ⟨r * ζ, by simp [abs_of_pos hr]⟩,
    (continuous_const.mul continuous_subtypeVal).subtype_mk _⟩

@[simp]
private theorem coe_circleLoop {r : ℝ} (hr : 0 < r) (ζ : Circle) :
    (circleLoop hr ζ : ℂ) = r * ζ :=
  rfl

/-! ### Framed degrees along a homotopy of discs -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

/-- Along a homotopy `Ψ : [0, 1] × D → M` of discs, `V` has a continuous nowhere-zero section,
since `[0, 1] × D` is contractible. -/
private theorem exists_continuous_ne_zero_along (hL : cov.IsHermitianLine J) {r : ℝ} (hr : 0 < r)
    (Ψ : C(unitInterval × closedBall (0 : ℂ) r, M)) :
    ∃ w : Π p, V (Ψ p), (Continuous fun p ↦ TotalSpace.mk' F (E := V) (Ψ p) (w p)) ∧
      ∀ p, w p ≠ 0 := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : ContractibleSpace (closedBall (0 : ℂ) r) :=
    (convex_closedBall 0 _).contractibleSpace ⟨0, mem_closedBall_self hr.le⟩
  obtain ⟨φ, hφ⟩ := TauCeti.exists_continuous_frame (𝕜 := ℝ) (F := F) (E := V) Ψ.continuous
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (by rw [hL.finrank_eq_two]; norm_num)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  exact ⟨fun p ↦ φ p v₀, hφ.comp (continuous_id.prodMk continuous_const),
    fun p h ↦ hv₀ ((φ p).map_eq_zero_iff.1 h)⟩

/-- **Framed degrees along a homotopy of discs.** Let `Ψ : [0, 1] × D → M` be a homotopy from a
disc `σ` to a disc `g` on the closed disc `D` of radius `r`, and `α` a continuous section of `V`
with no zero on the images of the boundary circle. In continuous nowhere-zero frames `e` along `σ`
and `e'` along `g`, the boundary loops of the directions of `α` have the same degree. -/
private theorem degree_toBasedLoop_eq_of_homotopy_of_frames [IsContinuousRiemannianBundle F V]
    (hL : cov.IsHermitianLine J) {r : ℝ}
    (hr : 0 < r) (Ψ : C(unitInterval × closedBall (0 : ℂ) r, M)) {σ g : ℂ → M}
    (h0 : ∀ z : closedBall (0 : ℂ) r, Ψ (0, z) = σ z)
    (h1 : ∀ z : closedBall (0 : ℂ) r, Ψ (1, z) = g z) {α : Π x : M, V x}
    (hα : Continuous fun x ↦ TotalSpace.mk' F (E := V) x (α x))
    (hΨα : ∀ t (ζ : Circle), α (Ψ (t, circleLoop hr ζ)) ≠ 0)
    {e : Π z, V (σ z)} (he : ContinuousOn (fun z ↦ TotalSpace.mk' F (E := V) (σ z) (e z))
      (closedBall 0 r)) (he₀ : ∀ z ∈ closedBall (0 : ℂ) r, e z ≠ 0)
    {e' : Π z, V (g z)} (he' : ContinuousOn (fun z ↦ TotalSpace.mk' F (E := V) (g z) (e' z))
      (closedBall 0 r)) (he'₀ : ∀ z ∈ closedBall (0 : ℂ) r, e' z ≠ 0)
    {d d' : C(Circle, Circle)}
    (hd : ∀ ζ, (d ζ : ℂ) =
      frameCoord (J (σ (circleLoop hr ζ))) (e (circleLoop hr ζ)) (α (σ (circleLoop hr ζ))) /
        ‖frameCoord (J (σ (circleLoop hr ζ))) (e (circleLoop hr ζ)) (α (σ (circleLoop hr ζ)))‖)
    (hd' : ∀ ζ, (d' ζ : ℂ) =
      frameCoord (J (g (circleLoop hr ζ))) (e' (circleLoop hr ζ)) (α (g (circleLoop hr ζ))) /
        ‖frameCoord (J (g (circleLoop hr ζ))) (e' (circleLoop hr ζ)) (α (g (circleLoop hr ζ)))‖) :
    Circle.degree d.toBasedLoop = Circle.degree d'.toBasedLoop := by
  obtain ⟨w, hw, hw₀⟩ := exists_continuous_ne_zero_along hL hr Ψ
  have hαΨ : Continuous fun p ↦ TotalSpace.mk' F (E := V) (Ψ p) (α (Ψ p)) :=
    hα.comp Ψ.continuous
  -- The boundary loops of `α ∘ Ψ` in the frame `w` at the times `t` have one degree.
  have hc : Continuous fun p : unitInterval × Circle ↦ (p.1, circleLoop hr p.2) :=
    continuous_fst.prodMk ((circleLoop hr).continuous.comp continuous_snd)
  have hct (t : unitInterval) : Continuous fun ζ : Circle ↦ (t, circleLoop hr ζ) :=
    continuous_const.prodMk (circleLoop hr).continuous
  let L (t : unitInterval) : C(Circle, Circle) :=
    (⟨fun ζ ↦ frameCoord (J (Ψ (t, circleLoop hr ζ))) (w (t, circleLoop hr ζ))
        (α (Ψ (t, circleLoop hr ζ))),
      hL.continuous_frameCoord (Ψ.continuous.comp (hct t)) (hw.comp (hct t))
        (hαΨ.comp (hct t))⟩ : C(Circle, ℂ)).normalizeToCircle
      fun ζ ↦ hL.frameCoord_ne_zero (hw₀ _) (hΨα t ζ)
  have hL01 : Circle.degree (L 0).toBasedLoop = Circle.degree (L 1).toBasedLoop :=
    hL.degree_toBasedLoop_eq_of_homotopy (Ψ := fun p ↦ Ψ (p.1, circleLoop hr p.2))
      (Ψ.continuous.comp hc) (w := fun p ↦ w (p.1, circleLoop hr p.2))
      (s := fun p ↦ α (Ψ (p.1, circleLoop hr p.2))) (hw.comp hc) (hαΨ.comp hc)
      (fun _ ↦ hw₀ _) (fun p ↦ hΨα p.1 p.2)
      (fun ζ ↦ ContinuousMap.coe_normalizeToCircle_apply _ _ ζ)
      (fun ζ ↦ ContinuousMap.coe_normalizeToCircle_apply _ _ ζ)
  -- The boundary circle is nullhomotopic in the closed disc.
  have hγ : (circleLoop hr).Nullhomotopic := by
    have : ContractibleSpace (closedBall (0 : ℂ) r) :=
      (convex_closedBall 0 _).contractibleSpace ⟨0, mem_closedBall_self hr.le⟩
    have := (id_nullhomotopic (closedBall (0 : ℂ) r)).comp_left (circleLoop hr)
    rwa [ContinuousMap.id_comp] at this
  -- At either end, `w` is a frame along `σ`, respectively `g`, once moved to the same base point.
  have hend (t : unitInterval) {u : ℂ → M} (hu : ∀ z : closedBall (0 : ℂ) r, Ψ (t, z) = u z)
      {a : Π z, V (u z)} (ha : ContinuousOn (fun z ↦ TotalSpace.mk' F (E := V) (u z) (a z))
        (closedBall 0 r)) (ha₀ : ∀ z ∈ closedBall (0 : ℂ) r, a z ≠ 0) {da : C(Circle, Circle)}
      (hda : ∀ ζ, (da ζ : ℂ) =
        frameCoord (J (u (circleLoop hr ζ))) (a (circleLoop hr ζ)) (α (u (circleLoop hr ζ))) /
          ‖frameCoord (J (u (circleLoop hr ζ))) (a (circleLoop hr ζ)) (α (u (circleLoop hr ζ)))‖) :
      Circle.degree da.toBasedLoop = Circle.degree (L t).toBasedLoop := by
    have hcont : Continuous fun z : closedBall (0 : ℂ) r ↦
        TotalSpace.mk' F (E := V) (Ψ (t, z)) (w (t, z)) :=
      hw.comp (continuous_const.prodMk continuous_id)
    refine hL.degree_toBasedLoop_eq_of_nullhomotopic (u := fun z : closedBall (0 : ℂ) r ↦ u z)
      ((Ψ.continuous.comp (continuous_const.prodMk continuous_id)).congr hu)
      (a := fun z : closedBall (0 : ℂ) r ↦ a z) (b := fun z ↦ cast (congr_arg V (hu z)) (w (t, z)))
      ha.domRestrict
      (hcont.congr fun z ↦ (TotalSpace.mk_cast (hu z) _).symm) (fun z ↦ ha₀ z z.property)
      (fun z ↦ cast_ne_zero (hu z) (hw₀ _)) hγ (s := fun ζ ↦ α (u (circleLoop hr ζ))) hda fun ζ ↦ ?_
    simp only [L, ContinuousMap.coe_normalizeToCircle_apply, ContinuousMap.coe_mk]
    rw [apply_eq_cast α (hu (circleLoop hr ζ)), frameCoord_cast (hu (circleLoop hr ζ))]
  rw [hend 0 h0 he he₀ hd, hL01, hend 1 h1 he' he'₀ hd']

/-! ### Stabilization -/

/-- **Stabilization of the framed charges of a continuous disc.** Let `(V, J, ∇ₖ)` be Hermitian
lines on one bundle over a finite-dimensional boundaryless manifold `M`, along a filter `l`, with
smooth sections `αₖ` and a smooth cutoff `χ` vanishing near `0`, whose cutoff currents `Θₖ` converge
as distributions in the preferred charts. Let `σ : ℂ → M` be continuous on the closed disc of radius
`r > 0`, with boundary circle in an open set `O` that is eventually in the vacuum region, where
`αₖ ≠ 0` and `χ(|αₖ|²) = 1`. Then the framed charges of `σ` are eventually one integer `n`:
eventually along `l`, for every continuous unit section `e` of `V` along `σ` on the closed disc,
the boundary loop `d ζ = ⟪e, αₖ / |αₖ|⟫ + i ⟪J e, αₖ / |αₖ|⟫` at `σ(r ζ)` (`TauCeti.frameCoord`)
has degree `n`. -/
theorem exists_int_eventually_degree_toBasedLoop_eq [FiniteDimensional ℝ E] [T2Space M]
    [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι}
    {cov : ι → CovariantDerivative I F V} [∀ k, ContMDiffCovariantDerivative (cov k) ∞]
    (hL : ∀ k, (cov k).IsHermitianLine J) {α : ι → Π x : M, V x}
    (hα : ∀ k, CMDiff ∞ (T% (α k))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    {ν : Measure E} [ν.IsAddHaarMeasure]
    (hlim : ∀ (y : M) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E, ∃ L, Tendsto
        (fun k ↦ ∫ v, φ v * ((cov k).cutoffCurrent J χ (α k)).inChartAt y v m ∂ν) l (𝓝 L))
    {σ : ℂ → M} {r : ℝ} (hr : 0 < r) (hσ : ContinuousOn σ (closedBall 0 r)) {O : Set M}
    (hO : IsOpen O)
    (hσO : MapsTo σ (sphere 0 r) O)
    (hvac : ∀ᶠ k in l, ∀ y ∈ O, α k y ≠ 0 ∧ χ (‖α k y‖ ^ 2) = 1) :
    ∃ n : ℤ, ∀ᶠ k in l, ∀ e : Π z : ℂ, V (σ z),
      ContinuousOn (fun z ↦ TotalSpace.mk' F (E := V) (σ z) (e z)) (closedBall 0 r) →
      (∀ z ∈ closedBall (0 : ℂ) r, ‖e z‖ = 1) →
      ∀ d : C(Circle, Circle), (∀ ζ : Circle, (d ζ : ℂ) =
        frameCoord (J (σ (r * ζ))) (e (r * ζ)) (‖α k (σ (r * ζ))‖⁻¹ • α k (σ (r * ζ)))) →
      Circle.degree d.toBasedLoop = n := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  -- A smooth disc `g` homotopic to `σ` by a homotopy `Ψ` keeping the boundary circle in `O`.
  obtain ⟨g, hg, hgO, Ψ, h0, h1, hΨO⟩ :=
    hσ.exists_contMDiff_homotopy_of_mapsTo_sphere (J := I) ⊤ hr.le hO hσO
  -- The charges of `g`, against a cutoff equal to `1` on the closed disc, stabilize.
  let β : ContDiffBump (0 : ℂ) := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hψr : ∀ z ∈ closedBall (0 : ℂ) r, β z = 1 := fun z hz ↦ β.one_of_mem_closedBall hz
  have hψb : tsupport β ⊆ ball 0 (2 * r) := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (by simp only [β]; linarith)
  obtain ⟨n, hn⟩ := exists_int_eventually_integral_mul_cutoffCurrent_apply_mfderiv_eq hL hα hχ hχ₀
    hlim hg hr β.contDiff hψr hψb hO (fun z _ hz ↦ hgO z hz) hvac
  refine ⟨n, ?_⟩
  filter_upwards [hn, hvac] with k hkn hkv e he he₁ d hd
  -- In a smooth unit frame `e'` along `g`, the charge of `g` is `2π` times the degree of its
  -- boundary loop `d'`, so that degree is `n`.
  have hF : 0 < Module.finrank ℝ F := by rw [(hL k).finrank_eq_two]; norm_num
  have : ContractibleSpace (closedBall (0 : ℂ) (2 * r)) :=
    (convex_closedBall 0 _).contractibleSpace ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨e', he', W, hW, hbW, he'₁⟩ :=
    TauCeti.VectorBundle.exists_contMDiff_along_norm_eq_one_of_isCompact_of_contractibleSpace
      (V := V) hF hg (isCompact_closedBall 0 (2 * r))
  have hmem (ζ : Circle) : (r : ℂ) * ζ ∈ closedBall (0 : ℂ) (2 * r) ∧ r ≤ ‖(r : ℂ) * ζ‖ := by
    simp only [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hr.le]
    exact ⟨by linarith, le_rfl⟩
  obtain ⟨d', hd'⟩ := exists_continuousMap_frameCoordinate (hL k) (hα k) hg he'
    (γ := fun ζ : Circle ↦ (r : ℂ) * ζ) (continuous_const.mul continuous_subtypeVal)
    (fun ζ ↦ (hkv _ (hgO _ (hmem ζ).2)).1) fun ζ ↦ he'₁ _ (hbW (hmem ζ).1)
  have hcharge := integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree (hL k) hg hr
    β.contDiff hψr hψb (hα k) hχ hχ₀ (fun z _ hzr ↦ hkv _ (hgO z hzr)) he' hW hbW he'₁ d' hd'
  rw [hkn, mul_right_inj' (by positivity : (2 * π : ℝ) ≠ 0)] at hcharge
  -- The homotopy `Ψ` carries the boundary loop of `σ` in the frame `e` to that of `g` in `e'`.
  have hball : closedBall (0 : ℂ) r ⊆ W := (closedBall_subset_closedBall (by linarith)).trans hbW
  have hne {x : M} {a : V x} (ha : ‖a‖ = 1) : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hmemr (ζ : Circle) : (r : ℂ) * ζ ∈ closedBall (0 : ℂ) r := by
    rw [← coe_circleLoop hr]
    exact (circleLoop hr ζ).property
  have hdeg := degree_toBasedLoop_eq_of_homotopy_of_frames (hL k) hr Ψ h0 h1 (hα k).continuous
    (fun t ζ ↦ (hkv _ (hΨO t _ (by simp [abs_of_pos hr]))).1) he (fun z hz ↦ hne (he₁ z hz))
    he'.continuous.continuousOn (fun z hz ↦ hne (he'₁ z (hball hz))) (d := d) (d' := d')
    (fun ζ ↦ by
      rw [coe_circleLoop, hd ζ, (hL k).frameCoord_inv_norm_smul (he₁ _ (hmemr ζ))])
    (fun ζ ↦ (hd' ζ).trans <| by
      rw [coe_circleLoop, ← frameCoord_def,
        (hL k).frameCoord_inv_norm_smul (he'₁ _ (hbW (hmem ζ).1))])
  have hd'n : Circle.degree d'.toBasedLoop = n := by exact_mod_cast hcharge.symm
  exact hdeg.trans hd'n

end CovariantDerivative.IsHermitianLine
