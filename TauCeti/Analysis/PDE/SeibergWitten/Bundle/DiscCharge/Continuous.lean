/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Stabilization
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection.Contractible
import TauCeti.Topology.Circle.Degree.Disc
import TauCeti.Topology.Circle.FreeLoop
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

* **The frame does not matter.** In a fibre, the coordinates `c_a(v) = ⟪a, v⟫ + i ⟪J a, v⟫` of a
  vector `v` in the frames `(a, J a)` and `(b, J b)` satisfy `‖a‖² c_b(v) = conj (c_a(b)) c_a(v)`.
  Along a disc the factor `conj (c_a(b))` is continuous and has no zero on the closed disc, so its
  boundary loop has degree zero (`Circle.degree_toBasedLoop_eq_zero_of_forall_ne_zero`), and the
  boundary loops of a section in two frames have the same degree.
* **Relative approximation.** Composed with the radial retraction onto the closed disc
  (`TauCeti.radialRetractionToClosedBall`), `σ` has compact image and is constant along the rays
  outside the disc. Whitney approximation with control near the diagonal
  (`ContinuousMap.exists_contMDiff_homotopyRel_of_isCompact_closure_range`) joins it to a smooth
  disc `g` by a homotopy `H` that keeps those rays, the boundary circle among them, in the vacuum
  region.
* **A boundary-avoiding homotopy.** Over the contractible space `[0, 1] × D` of the closed disc
  `D`, `V` has a continuous frame along `H` (`TauCeti.exists_continuous_frame`). In it the boundary
  loops of `αₖ` along `H` form a homotopy of loops avoiding zero, so their degrees at the two ends
  agree (`Circle.degree_toBasedLoop_eq_of_homotopy_div_norm`).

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

/-! ### Frame coordinates in a fibre -/

section Fibre

variable {M : Type*} {F : Type*} {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] {J : Π x : M, V x →L[ℝ] V x}

/-- The coordinate `⟪a, v⟫ + i ⟪J a, v⟫` of `v` in the frame `(a, J a)` of a fibre. -/
private def frameCoord (J : Π x : M, V x →L[ℝ] V x) {x : M} (a v : V x) : ℂ :=
  (inner ℝ a v : ℂ) + (inner ℝ (J x a) v : ℂ) * Complex.I

private theorem frameCoord_def {x : M} (a v : V x) :
    frameCoord J a v = (inner ℝ a v : ℂ) + (inner ℝ (J x a) v : ℂ) * Complex.I :=
  rfl

private theorem frameCoord_smul {x : M} (a v : V x) (t : ℝ) :
    frameCoord J a (t • v) = t * frameCoord J a v := by
  simp only [frameCoord, inner_smul_right]
  push_cast
  ring

/-- Transporting both vectors to an equal base point does not change frame coordinates. -/
private theorem frameCoord_cast {x x' : M} (h : x = x') (a v : V x) :
    frameCoord J (h ▸ a : V x') (h ▸ v) = frameCoord J a v := by
  subst h; rfl

omit [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] in
private theorem totalSpaceMk_cast {x x' : M} (h : x = x') (a : V x) :
    TotalSpace.mk' F (E := V) x' (h ▸ a) = TotalSpace.mk' F x a := by
  subst h; rfl

omit [∀ x, InnerProductSpace ℝ (V x)] in
private theorem cast_ne_zero {x x' : M} (h : x = x') {a : V x} (ha : a ≠ 0) :
    (h ▸ a : V x') ≠ 0 := by
  subst h; exact ha

omit [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] in
private theorem apply_eq_cast (α : Π x : M, V x) {x x' : M} (h : x = x') :
    α x' = h ▸ α x := by
  subst h; rfl

end Fibre

/-- The direction of `X Y / t`, `t > 0`, is the product of the directions of `X` and `Y`. -/
private theorem div_norm_mul_div {X Y : ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) {t : ℝ} (ht : 0 < t) :
    X * Y / t / ‖X * Y / t‖ = X / ‖X‖ * (Y / ‖Y‖) := by
  have hXn : (‖X‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hX
  have hYn : (‖Y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hY
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  push_cast
  field_simp

/-! ### Boundary circles of closed discs -/

/-- The point `r ζ` of the closed disc of radius `r`, for `ζ` on the unit circle. -/
private def circlePt {r : ℝ} (hr : 0 < r) (ζ : Circle) : closedBall (0 : ℂ) r :=
  ⟨r * ζ, by simp [abs_of_pos hr]⟩

private theorem continuous_circlePt {r : ℝ} (hr : 0 < r) : Continuous (circlePt hr) :=
  (continuous_const.mul continuous_subtypeVal).subtype_mk _

private theorem norm_circlePt {r : ℝ} (hr : 0 < r) (ζ : Circle) :
    ‖(circlePt hr ζ : ℂ)‖ = r := by
  simp [circlePt, abs_of_pos hr]

private theorem radialRetractionToClosedBall_circlePt {r : ℝ} (hr : 0 < r) (ζ : Circle) :
    radialRetractionToClosedBall hr.le ((r : ℂ) * ζ) = circlePt hr ζ :=
  radialRetractionToClosedBall_of_norm_le hr.le (norm_circlePt hr ζ).le

/-! ### Frame coordinates in a Hermitian line -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

/-- **Change of frame.** In a fibre of a Hermitian line, the coordinates of `v` in the frames
`(a, J a)` and `(b, J b)` satisfy `‖a‖² c_b(v) = conj (c_a(b)) c_a(v)`. -/
private theorem norm_sq_mul_frameCoord (hL : cov.IsHermitianLine J) {x : M} (a b v : V x) :
    (‖a‖ ^ 2 : ℂ) * frameCoord J b v = conj (frameCoord J a b) * frameCoord J a v := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [frameCoord]
  -- Write `b` and `v` in the orthonormal frame `(â, J â)` of the unit vector `â = a / ‖a‖`.
  set n := ‖a‖
  have hn0 : n ≠ 0 := norm_ne_zero_iff.2 ha
  obtain ⟨â, hâ1, ha'⟩ : ∃ â : V x, ‖â‖ = 1 ∧ a = n • â :=
    ⟨n⁻¹ • a, norm_smul_inv_norm ha, by rw [smul_inv_smul₀ hn0]⟩
  have hON := orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x)
    (hL.apply_apply x) hâ1
  have hb := hON.eq_inner_smul_add_inner_smul (hL.finrank_fiber x) b
  have hv := hON.eq_inner_smul_add_inner_smul (hL.finrank_fiber x) v
  have h00 : inner ℝ â â = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hâ1]; norm_num
  have h11 : inner ℝ (J x â) (J x â) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hL.norm_apply, hâ1]; norm_num
  have h01 : inner ℝ â (J x â) = (0 : ℝ) := by
    simpa using hON.2 (show (0 : Fin 2) ≠ 1 by decide)
  have h10 : inner ℝ (J x â) â = (0 : ℝ) := by rw [real_inner_comm, h01]
  have hJJ : J x (J x â) = -â := hL.apply_apply x â
  set p := inner ℝ â b
  set q := inner ℝ (J x â) b
  set s := inner ℝ â v
  set u := inner ℝ (J x â) v
  have hbv : inner ℝ b v = p * s + q * u := by
    rw [hb, hv]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h00, h11, h01,
      h10, RCLike.conj_to_real]
    ring
  have hJbv : inner ℝ (J x b) v = p * u - q * s := by
    rw [hb, map_add, map_smul, map_smul, hJJ, hv]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_neg_left,
      h00, h11, h01, h10, RCLike.conj_to_real]
    ring
  have hab : inner ℝ a b = n * p := by rw [ha', inner_smul_left, RCLike.conj_to_real]
  have hJab : inner ℝ (J x a) b = n * q := by
    rw [ha', map_smul, inner_smul_left, RCLike.conj_to_real]
  have hav : inner ℝ a v = n * s := by rw [ha', inner_smul_left, RCLike.conj_to_real]
  have hJav : inner ℝ (J x a) v = n * u := by
    rw [ha', map_smul, inner_smul_left, RCLike.conj_to_real]
  simp only [frameCoord, hbv, hJbv, hab, hJab, hav, hJav]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- The coordinates of `v` in the frame `(a, J a)` have norm `‖a‖ ‖v‖`. -/
private theorem norm_frameCoord (hL : cov.IsHermitianLine J) {x : M} (a v : V x) :
    ‖frameCoord J a v‖ = ‖a‖ * ‖v‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [frameCoord]
  set n := ‖a‖
  have hn0 : n ≠ 0 := norm_ne_zero_iff.2 ha
  obtain ⟨â, hâ1, ha'⟩ : ∃ â : V x, ‖â‖ = 1 ∧ a = n • â :=
    ⟨n⁻¹ • a, norm_smul_inv_norm ha, by rw [smul_inv_smul₀ hn0]⟩
  have h := hL.inner_sq_add_inner_apply_sq_eq_norm_sq hâ1 v
  rw [frameCoord, ha', map_smul, real_inner_smul_left, real_inner_smul_left, Complex.norm_add_mul_I,
    mul_pow, mul_pow, ← mul_add, h, ← mul_pow, Real.sqrt_sq (by positivity)]

private theorem frameCoord_ne_zero (hL : cov.IsHermitianLine J) {x : M} {a v : V x} (ha : a ≠ 0)
    (hv : v ≠ 0) : frameCoord J a v ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_frameCoord hL]
  exact mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hv)

/-- The boundary loop `d` of a section `σ` in a unit frame `(e, J e)` is the direction of the
frame coordinate `c_e(σ)`. -/
private theorem frameCoord_inv_norm_smul (hL : cov.IsHermitianLine J) {x : M} {e v : V x}
    (he : ‖e‖ = 1) :
    (inner ℝ e (‖v‖⁻¹ • v) : ℂ) + (inner ℝ (J x e) (‖v‖⁻¹ • v) : ℂ) * Complex.I =
      frameCoord J e v / ‖frameCoord J e v‖ := by
  rw [← frameCoord_def, frameCoord_smul, norm_frameCoord hL, he, one_mul, div_eq_inv_mul]
  push_cast
  rfl

/-- Frame coordinates along a continuous map are continuous. -/
private theorem continuous_frameCoord (hL : cov.IsHermitianLine J)
    [IsContinuousRiemannianBundle F V] {Y : Type*} [TopologicalSpace Y] {u : Y → M}
    (hu : Continuous u) {a v : Π y, V (u y)}
    (ha : Continuous fun y ↦ TotalSpace.mk' F (E := V) (u y) (a y))
    (hv : Continuous fun y ↦ TotalSpace.mk' F (E := V) (u y) (v y)) :
    Continuous fun y ↦ frameCoord J (a y) (v y) := by
  have hJ : Continuous fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x : M ↦ V x →L[ℝ] V x) (u y) (J (u y)) := hL.contMDiff.continuous.comp hu
  have hJa := hJ.clm_bundle_apply ha
  exact (Complex.continuous_ofReal.comp (ha.inner_bundle hv)).add
    ((Complex.continuous_ofReal.comp (hJa.inner_bundle hv)).mul continuous_const)

/-! ### Boundary degrees in different frames -/

section Frames

variable [IsContinuousRiemannianBundle F V]

/-- **The boundary degree does not depend on the frame.** Let `u` be a continuous map of the
closed disc of radius `r` into `M`, `a` and `b` continuous nowhere-zero sections of `V` along `u`,
and `s` a section along `u` with no zero on the boundary circle. The boundary loops of
the directions of `s` read in the frames `(a, J a)` and `(b, J b)` have the same degree: the two
readings differ by the direction of `conj (c_a(b))`, which extends over the disc without zero. -/
private theorem circleDegree_eq_of_frames (hL : cov.IsHermitianLine J) {r : ℝ} (hr : 0 < r)
    {u : closedBall (0 : ℂ) r → M} (hu : Continuous u) {a b s : Π z, V (u z)}
    (ha : Continuous fun z ↦ TotalSpace.mk' F (E := V) (u z) (a z))
    (hb : Continuous fun z ↦ TotalSpace.mk' F (E := V) (u z) (b z))
    (ha₀ : ∀ z, a z ≠ 0) (hb₀ : ∀ z, b z ≠ 0) (hs₀ : ∀ ζ : Circle, s (circlePt hr ζ) ≠ 0)
    {da db : C(Circle, Circle)}
    (hda : ∀ ζ, (da ζ : ℂ) = frameCoord J (a (circlePt hr ζ)) (s (circlePt hr ζ)) /
      ‖frameCoord J (a (circlePt hr ζ)) (s (circlePt hr ζ))‖)
    (hdb : ∀ ζ, (db ζ : ℂ) = frameCoord J (b (circlePt hr ζ)) (s (circlePt hr ζ)) /
      ‖frameCoord J (b (circlePt hr ζ)) (s (circlePt hr ζ))‖) :
    da.circleDegree = db.circleDegree := by
  -- The change of frame `q = conj (c_a(b))`, a nowhere-zero function on the closed disc.
  set q : closedBall (0 : ℂ) r → ℂ := fun z ↦ conj (frameCoord J (a z) (b z))
  have hq : Continuous q := Complex.continuous_conj.comp (continuous_frameCoord hL hu ha hb)
  have hq₀ (z) : q z ≠ 0 := (map_ne_zero _).2 (frameCoord_ne_zero hL (ha₀ z) (hb₀ z))
  let Qc : C(Circle, ℂ) := ⟨fun ζ ↦ q (circlePt hr ζ), hq.comp (continuous_circlePt hr)⟩
  let dq := Qc.normalizeToCircle fun ζ ↦ hq₀ _
  -- Its boundary loop has degree zero.
  have hdq : dq.circleDegree = 0 := by
    rw [← Circle.degree_toBasedLoop]
    refine Circle.degree_toBasedLoop_eq_zero_of_forall_ne_zero
      (f := q ∘ radialRetractionToClosedBall hr.le) (c := 0) hr.le
      (hq.comp (continuous_radialRetractionToClosedBall hr.le)).continuousOn (fun z _ ↦ hq₀ _)
      fun ζ ↦ ?_
    simp only [dq, Qc, ContinuousMap.coe_normalizeToCircle_apply, ContinuousMap.coe_mk,
      Function.comp_apply, zero_add]
    rw [radialRetractionToClosedBall_circlePt hr ζ]
  -- In the frame `b` the direction of `s` is that in the frame `a` times the direction of `q`.
  have hmul : db = dq * da := by
    ext ζ
    set z := circlePt hr ζ
    have hpos : 0 < ‖a z‖ ^ 2 := by have := norm_pos_iff.2 (ha₀ z); positivity
    have hcb : frameCoord J (b z) (s z) = q z * frameCoord J (a z) (s z) / (‖a z‖ ^ 2 : ℝ) := by
      rw [eq_div_iff (by exact_mod_cast hpos.ne'), mul_comm]
      push_cast
      exact norm_sq_mul_frameCoord hL (a z) (b z) (s z)
    rw [hdb, hcb, div_norm_mul_div (hq₀ z) (frameCoord_ne_zero hL (ha₀ z) (hs₀ ζ)) hpos,
      mul_apply, Circle.coe_mul, hda]
    simp only [dq, Qc, ContinuousMap.coe_normalizeToCircle_apply, ContinuousMap.coe_mk, z]
  rw [hmul, ContinuousMap.circleDegree_mul, hdq, zero_add]

/-- **The boundary degree along a homotopy.** Let `Ψ : [0, 1] × D → M` be a continuous family of
maps of the closed disc of radius `r`, `w` a continuous nowhere-zero section of `V` along `Ψ`, and
`s` a continuous section along `Ψ` with no zero on the boundary circles. The boundary loops of the
directions of `s` in the frame `(w, J w)` at the two ends have the same degree. -/
private theorem circleDegree_eq_of_homotopy (hL : cov.IsHermitianLine J) {r : ℝ} (hr : 0 < r)
    {Ψ : unitInterval × closedBall (0 : ℂ) r → M} (hΨ : Continuous Ψ) {w s : Π p, V (Ψ p)}
    (hw : Continuous fun p ↦ TotalSpace.mk' F (E := V) (Ψ p) (w p))
    (hs : Continuous fun p ↦ TotalSpace.mk' F (E := V) (Ψ p) (s p))
    (hw₀ : ∀ p, w p ≠ 0) (hs₀ : ∀ t (ζ : Circle), s (t, circlePt hr ζ) ≠ 0)
    {d₀ d₁ : C(Circle, Circle)}
    (hd₀ : ∀ ζ, (d₀ ζ : ℂ) = frameCoord J (w (0, circlePt hr ζ)) (s (0, circlePt hr ζ)) /
      ‖frameCoord J (w (0, circlePt hr ζ)) (s (0, circlePt hr ζ))‖)
    (hd₁ : ∀ ζ, (d₁ ζ : ℂ) = frameCoord J (w (1, circlePt hr ζ)) (s (1, circlePt hr ζ)) /
      ‖frameCoord J (w (1, circlePt hr ζ)) (s (1, circlePt hr ζ))‖) :
    d₀.circleDegree = d₁.circleDegree := by
  have hφ : Continuous fun p : unitInterval × Circle ↦ (p.1, circlePt hr p.2) :=
    continuous_fst.prodMk ((continuous_circlePt hr).comp continuous_snd)
  let G : C(unitInterval × Circle, ℂ) :=
    ⟨fun p ↦ frameCoord J (w (p.1, circlePt hr p.2)) (s (p.1, circlePt hr p.2)),
      continuous_frameCoord hL (hΨ.comp hφ) (hw.comp hφ) (hs.comp hφ)⟩
  rw [← Circle.degree_toBasedLoop, ← Circle.degree_toBasedLoop]
  exact Circle.degree_toBasedLoop_eq_of_homotopy_div_norm G
    (fun p ↦ frameCoord_ne_zero hL (hw₀ _) (hs₀ _ _)) hd₀ hd₁

/-- **Framed degrees along a homotopy of discs.** Let `Ψ : [0, 1] × D → M` be a homotopy from a
disc `σ` to a disc `g` on the closed disc `D` of radius `r`, and `α` a continuous section of `V`
with no zero on the images of the boundary circle. In continuous nowhere-zero frames `e` along `σ`
and `e'` along `g`, the boundary loops of the directions of `α` have the same degree. -/
private theorem circleDegree_eq_of_homotopy_of_frames (hL : cov.IsHermitianLine J) {r : ℝ}
    (hr : 0 < r) (Ψ : C(unitInterval × closedBall (0 : ℂ) r, M)) {σ g : ℂ → M}
    (h0 : ∀ z : closedBall (0 : ℂ) r, Ψ (0, z) = σ z)
    (h1 : ∀ z : closedBall (0 : ℂ) r, Ψ (1, z) = g z) {α : Π x : M, V x}
    (hα : Continuous fun x ↦ TotalSpace.mk' F (E := V) x (α x))
    (hΨα : ∀ t (ζ : Circle), α (Ψ (t, circlePt hr ζ)) ≠ 0)
    {e : Π z, V (σ z)} (he : ContinuousOn (fun z ↦ TotalSpace.mk' F (E := V) (σ z) (e z))
      (closedBall 0 r)) (he₀ : ∀ z ∈ closedBall (0 : ℂ) r, e z ≠ 0)
    {e' : Π z, V (g z)} (he' : ContinuousOn (fun z ↦ TotalSpace.mk' F (E := V) (g z) (e' z))
      (closedBall 0 r)) (he'₀ : ∀ z ∈ closedBall (0 : ℂ) r, e' z ≠ 0)
    {d d' : C(Circle, Circle)}
    (hd : ∀ ζ, (d ζ : ℂ) = frameCoord J (e (circlePt hr ζ)) (α (σ (circlePt hr ζ))) /
      ‖frameCoord J (e (circlePt hr ζ)) (α (σ (circlePt hr ζ)))‖)
    (hd' : ∀ ζ, (d' ζ : ℂ) = frameCoord J (e' (circlePt hr ζ)) (α (g (circlePt hr ζ))) /
      ‖frameCoord J (e' (circlePt hr ζ)) (α (g (circlePt hr ζ)))‖) :
    d.circleDegree = d'.circleDegree := by
  -- A nowhere-zero frame `w` along `Ψ`, over the contractible space `[0, 1] × D`.
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : ContractibleSpace (closedBall (0 : ℂ) r) :=
    (convex_closedBall 0 _).contractibleSpace ⟨0, mem_closedBall_self hr.le⟩
  obtain ⟨φ, hφ⟩ := TauCeti.exists_continuous_frame (𝕜 := ℝ) (F := F) (E := V) Ψ.continuous
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (by rw [hL.finrank_eq_two]; norm_num)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let w : Π p, V (Ψ p) := fun p ↦ φ p v₀
  have hw : Continuous fun p ↦ TotalSpace.mk' F (E := V) (Ψ p) (w p) :=
    hφ.comp (continuous_id.prodMk continuous_const)
  have hw₀ (p) : w p ≠ 0 := fun h ↦ hv₀ ((φ p).map_eq_zero_iff.1 h)
  have hαΨ : Continuous fun p ↦ TotalSpace.mk' F (E := V) (Ψ p) (α (Ψ p)) :=
    hα.comp Ψ.continuous
  -- The boundary loops of `α ∘ Ψ` in the frame `w` at the times `t` have one degree.
  have hc (t : unitInterval) : Continuous fun ζ : Circle ↦ (t, circlePt hr ζ) :=
    continuous_const.prodMk (continuous_circlePt hr)
  let L (t : unitInterval) : C(Circle, Circle) :=
    (⟨fun ζ ↦ frameCoord J (w (t, circlePt hr ζ)) (α (Ψ (t, circlePt hr ζ))),
      continuous_frameCoord hL (Ψ.continuous.comp (hc t)) (hw.comp (hc t)) (hαΨ.comp (hc t))⟩ :
        C(Circle, ℂ)).normalizeToCircle fun ζ ↦ frameCoord_ne_zero hL (hw₀ _) (hΨα t ζ)
  have hL01 : (L 0).circleDegree = (L 1).circleDegree :=
    circleDegree_eq_of_homotopy hL hr Ψ.continuous hw hαΨ hw₀ hΨα
      (fun ζ ↦ ContinuousMap.coe_normalizeToCircle_apply _ _ ζ)
      (fun ζ ↦ ContinuousMap.coe_normalizeToCircle_apply _ _ ζ)
  -- At either end, `w` is a frame along `σ`, respectively `g`, once moved to the same base point.
  have hend (t : unitInterval) {u : ℂ → M} (hu : ∀ z : closedBall (0 : ℂ) r, Ψ (t, z) = u z)
      {a : Π z, V (u z)} (ha : ContinuousOn (fun z ↦ TotalSpace.mk' F (E := V) (u z) (a z))
        (closedBall 0 r)) (ha₀ : ∀ z ∈ closedBall (0 : ℂ) r, a z ≠ 0) {da : C(Circle, Circle)}
      (hda : ∀ ζ, (da ζ : ℂ) = frameCoord J (a (circlePt hr ζ)) (α (u (circlePt hr ζ))) /
        ‖frameCoord J (a (circlePt hr ζ)) (α (u (circlePt hr ζ)))‖) :
      da.circleDegree = (L t).circleDegree := by
    have hcont : Continuous fun z : closedBall (0 : ℂ) r ↦
        TotalSpace.mk' F (E := V) (Ψ (t, z)) (w (t, z)) :=
      hw.comp (continuous_const.prodMk continuous_id)
    refine circleDegree_eq_of_frames hL hr (u := fun z ↦ u z)
      ((Ψ.continuous.comp (continuous_const.prodMk continuous_id)).congr hu)
      (a := fun z ↦ a z) (b := fun z ↦ hu z ▸ w (t, z)) (s := fun z ↦ α (u z)) ha.domRestrict
      (hcont.congr fun z ↦ (totalSpaceMk_cast (hu z) _).symm) (fun z ↦ ha₀ z z.property)
      (fun z ↦ cast_ne_zero _ (hw₀ _)) (fun ζ ↦ hu (circlePt hr ζ) ▸ hΨα t ζ) hda fun ζ ↦ ?_
    simp only [L, ContinuousMap.coe_normalizeToCircle_apply, ContinuousMap.coe_mk]
    rw [apply_eq_cast α (hu (circlePt hr ζ)), frameCoord_cast]
  rw [hend 0 h0 he he₀ hd, hL01, hend 1 h1 he' he'₀ hd']

end Frames

/-! ### Relative approximation of a disc -/

/-- **A smooth disc homotopic to a continuous one, near its boundary.** Let `σ` be continuous on the
closed disc `D` of radius `r > 0`, with boundary circle in an open set `O` of a boundaryless
manifold. There are a smooth disc `g`, mapping every `z` with `‖z‖ ≥ r` into `O`, and a homotopy
`Ψ : [0, 1] × D → M` from `σ` to `g` keeping the boundary circle in `O`. -/
private theorem exists_contMDiff_homotopy_mapsTo [FiniteDimensional ℝ E] [T2Space M]
    [I.Boundaryless] {σ : ℂ → M} {r : ℝ} (hr : 0 < r) (hσ : ContinuousOn σ (closedBall 0 r))
    {O : Set M} (hO : IsOpen O) (hσO : MapsTo σ (sphere 0 r) O) :
    ∃ g : C(ℂ, M), ContMDiff 𝓘(ℝ, ℂ) I ∞ g ∧ (∀ z : ℂ, r ≤ ‖z‖ → g z ∈ O) ∧
      ∃ Ψ : C(unitInterval × closedBall (0 : ℂ) r, M), (∀ z, Ψ (0, z) = σ z) ∧
        (∀ z, Ψ (1, z) = g z) ∧ ∀ t (ζ : Circle), Ψ (t, circlePt hr ζ) ∈ O := by
  -- The disc `f = σ ∘ ρ`, constant along the rays outside the closed disc, has compact image.
  let ρ := radialRetractionToClosedBall (E := ℂ) hr.le
  let f : C(ℂ, M) := ⟨fun z ↦ σ (ρ z),
    hσ.comp_continuous (continuous_subtypeVal.comp (continuous_radialRetractionToClosedBall hr.le))
      fun z ↦ (ρ z).property⟩
  set K := σ '' sphere (0 : ℂ) r
  have hK : IsCompact K :=
    (isCompact_sphere 0 r).image_of_continuousOn (hσ.mono sphere_subset_closedBall)
  have hKO : K ⊆ O := image_subset_iff.2 hσO
  have hfK (z : ℂ) (hz : r ≤ ‖z‖) : f z ∈ K :=
    ⟨ρ z, mem_sphere_zero_iff_norm.2 (by rw [norm_radialRetractionToClosedBall, min_eq_right hz]),
      rfl⟩
  have hcl : IsCompact (closure (range f)) := by
    have hc := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hσ
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
    rintro _ ⟨z, rfl⟩
    exact ⟨ρ z, (ρ z).property, rfl⟩
  -- Whitney approximation by a homotopy `H` staying, at the points sent to `K`, in `O`.
  set D : Set (M × M) := O ×ˢ O ∪ Kᶜ ×ˢ Kᶜ
  have hD : D ∈ 𝓝ˢ (diagonal M) := by
    refine ((hO.prod hO).union (hK.isClosed.isOpen_compl.prod
      hK.isClosed.isOpen_compl)).mem_nhdsSet.2 fun p hp ↦ ?_
    obtain ⟨y, y'⟩ := p
    obtain rfl : y = y' := hp
    by_cases hy : y ∈ K
    · exact Or.inl ⟨hKO hy, hKO hy⟩
    · exact Or.inr ⟨hy, hy⟩
  obtain ⟨g, hg, H, hH⟩ := f.exists_contMDiff_homotopyRel_of_isCompact_closure_range
    (I := 𝓘(ℝ, ℂ)) (J := I) ⊤ hcl isClosed_empty (U := ∅) (by simp) contMDiffOn_empty hD
  have hHO (t : unitInterval) (z : ℂ) (hz : r ≤ ‖z‖) : H (t, z) ∈ O := by
    rcases hH t z with h | h
    · exact h.1
    · exact absurd (hfK z hz) h.2
  refine ⟨g, hg, fun z hz ↦ H.apply_one z ▸ hHO 1 z hz,
    ⟨fun p ↦ H (p.1, p.2), H.continuous.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))⟩, fun z ↦ ?_, fun z ↦ H.apply_one z,
    fun t ζ ↦ hHO t _ (norm_circlePt hr ζ).ge⟩
  simp only [ContinuousMap.coe_mk, H.apply_zero, f, ρ,
    radialRetractionToClosedBall_of_norm_le hr.le (mem_closedBall_zero_iff.1 z.property)]

/-! ### Stabilization -/

/-- **Stabilization of the framed charges of a continuous disc.** Let `(V, J, ∇ₖ)` be Hermitian
lines on one bundle over a finite-dimensional boundaryless manifold `M`, along a filter `l`, with
smooth sections `αₖ` and a smooth cutoff `χ` vanishing near `0`, whose cutoff currents `Θₖ` converge
as distributions in the preferred charts. Let `σ : ℂ → M` be continuous on the closed disc of radius
`r > 0`, with boundary circle in an open set `O` that is eventually in the vacuum region, where
`αₖ ≠ 0` and `χ(|αₖ|²) = 1`. Then the framed charges of `σ` are eventually one integer `n`:
eventually along `l`, for every continuous unit section `e` of `V` along `σ` on the closed disc,
the boundary loop `d ζ = ⟪e, αₖ / |αₖ|⟫ + i ⟪J e, αₖ / |αₖ|⟫` at `σ(r ζ)` has degree `n`. -/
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
        inner ℝ (e (r * ζ)) (‖α k (σ (r * ζ))‖⁻¹ • α k (σ (r * ζ))) +
          inner ℝ (J (σ (r * ζ)) (e (r * ζ))) (‖α k (σ (r * ζ))‖⁻¹ • α k (σ (r * ζ))) *
            Complex.I) →
      Circle.degree d.toBasedLoop = n := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  -- A smooth disc `g` homotopic to `σ` by a homotopy `Ψ` keeping the boundary circle in `O`.
  obtain ⟨g, hg, hgO, Ψ, h0, h1, hΨO⟩ := exists_contMDiff_homotopy_mapsTo (I := I) hr hσ hO hσO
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
  have hdeg := circleDegree_eq_of_homotopy_of_frames (hL k) hr Ψ h0 h1 (hα k).continuous
    (fun t ζ ↦ (hkv _ (hΨO t ζ)).1) he (fun z hz ↦ hne (he₁ z hz))
    he'.continuous.continuousOn (fun z hz ↦ hne (he'₁ z (hball hz))) (d := d) (d' := d')
    (fun ζ ↦ (hd ζ).trans (frameCoord_inv_norm_smul (hL k) (he₁ _ (circlePt hr ζ).property)))
    (fun ζ ↦ (hd' ζ).trans (frameCoord_inv_norm_smul (hL k) (he'₁ _ (hbW (hmem ζ).1))))
  have hd'n : Circle.degree d'.toBasedLoop = n := by exact_mod_cast hcharge.symm
  -- `d'` carries the subtype topology on its source circle, so the degrees are compared as terms.
  exact (Circle.degree_toBasedLoop d).trans
    (hdeg.trans ((Circle.degree_toBasedLoop d').symm.trans hd'n))

end CovariantDerivative.IsHermitianLine
