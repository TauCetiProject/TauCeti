/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cutoff
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Winding
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Circle.FreeLoop
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Topology.Circle.Degree.Disc
import TauCeti.Topology.Circle.Normalize
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection
import TauCeti.Topology.Algebra.Support

/-!
# The curvature integral of a Hermitian line over a surface and local degrees

Let `(V, J, ∇)` be a Hermitian line over an oriented boundaryless surface `M`
(`CovariantDerivative.IsHermitianLine`), with real curvature form `f`, so that `i F_∇ = -f`. This
file carries out Chern's computation of `∫ f`, the rank-one Chern–Weil integral, through the zeros
of a section.

* **Change of unit section.** If `e` and `u` are sections of unit length and
  `u = z₀ e + z₁ J e`, the phase forms `θ = ⟪J e, ∇e⟫` and `η = ⟪J u, ∇u⟫` differ by the angle form
  of `(z₀, z₁)`: `η = θ + z₀ dz₁ - z₁ dz₀`
  (`CovariantDerivative.IsHermitianLine.phaseForm_apply_eq_add`, in the base file on Hermitian
  lines).
* **Stokes' theorem in a unit frame.** Where `e` has unit length, `f = dθ`, so
  `∫ dφ ∧ θ = -∫ φ f` for a cutoff `φ` supported there
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_smul_lineCurvatureForm`).
* **The contribution of a zero.** Around an isolated point `p` where `u` is undefined, take a unit
  frame `e` on a disc about `p` and a cutoff `ψ` equal to `1` near `p`. The two facts above and
  the cutoff integral of an angle form
  (`TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_two_pi_mul_degree`) give
  `∫ dψ ∧ η = -∫ ψ f - 2π deg d`, where `d` is the loop of coordinates of `u` in the frame
  `(e, J e)` along a small circle about `p`
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree`).
* **The curvature integral.** On a closed surface, let `σ` be a smooth section with finitely many
  zeros, and `u = σ / ‖σ‖` off them. Away from the zeros `f = dη`, and Stokes' theorem against
  `1 - ∑ ψ_p` for cutoffs `ψ_p` at the zeros (`TauCeti.integralTopForm_one_sub_sum_smul_eq_sum`)
  reduces `∫ f` to the contributions of the zeros, in which the terms `∫ ψ_p f` cancel. So
  `∫ f = -2π ∑_p deg d_p`, that is, `∫_M i F_∇ / 2π` is the sum of the local degrees of `σ`
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_sum_degree`).
  No error term appears: the frames, cutoffs and discs at the zeros are arbitrary.

The local degrees are read in frame coordinates. The coordinates
`c_a(v) = ⟪a, v⟫ + i ⟪J a, v⟫` of a vector `v` in the frame `(a, J a)` of a fibre
(`TauCeti.frameCoord`) are the Kähler form of the orientation whose quarter turn is `J`
(`CovariantDerivative.IsHermitianLine.exists_orientation_frameCoord_eq_kahler`), so a change of
frame multiplies them by `conj (c_a(b)) / ‖a‖²`
(`CovariantDerivative.IsHermitianLine.conj_frameCoord_mul_frameCoord`). Consequently the degree of
the loop of directions of a section in a frame is the same in any two frames along a nullhomotopic
loop (`CovariantDerivative.IsHermitianLine.degree_toBasedLoop_eq_of_nullhomotopic`), and it is
constant along a homotopy of loops on which the section has no zero
(`CovariantDerivative.IsHermitianLine.degree_toBasedLoop_eq_of_homotopy`).

The local degree `deg d_p` is the degree of the boundary loop of `σ` in a unit frame
(`CovariantDerivative.IsHermitianLine.exists_continuousMap_frameCoordinate`). Its
identification with the local index of `σ` at `p`, which would identify `∑_p deg d_p` with the
Euler number `⟨e(V), [M]⟩ = c₁(V)[M]`, is not made here.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §11 (the global angular form and the Euler class).
-/

public section

open Bundle FiberBundle Filter Set TauCeti
open Metric Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology ComplexConjugate

noncomputable section

/-! ### Frame coordinates -/

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The coordinate `⟪a, v⟫ + i ⟪j a, v⟫` of a vector `v` in the frame `(a, j a)` of a real inner
product space. For `j` the complex structure of a Hermitian line and `a` of unit length, it is the
complex coordinate of `v` in the unitary frame `a`. -/
def frameCoord (j : W →L[ℝ] W) (a v : W) : ℂ :=
  (inner ℝ a v : ℂ) + (inner ℝ (j a) v : ℂ) * Complex.I

theorem frameCoord_def (j : W →L[ℝ] W) (a v : W) :
    frameCoord j a v = (inner ℝ a v : ℂ) + (inner ℝ (j a) v : ℂ) * Complex.I :=
  (rfl)

theorem frameCoord_smul_right (j : W →L[ℝ] W) (a v : W) (t : ℝ) :
    frameCoord j a (t • v) = t * frameCoord j a v := by
  simp only [frameCoord_def, inner_smul_right]
  push_cast
  ring

end TauCeti

namespace CovariantDerivative.IsHermitianLine

section FrameCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

/-- **Frame coordinates are a Kähler form.** A fibre of a Hermitian line has an orientation whose
quarter turn is `J`, and the frame coordinates `⟪a, v⟫ + i ⟪J a, v⟫` are its Kähler form. -/
theorem exists_orientation_frameCoord_eq_kahler (hL : cov.IsHermitianLine J) (x : M)
    [Fact (Module.finrank ℝ (V x) = 2)] :
    ∃ o : Orientation ℝ (V x) (Fin 2), ∀ a v, frameCoord (J x) a v = o.kahler a v := by
  -- Orient the fibre by the orthonormal basis `(â, J â)` of a unit vector `â`.
  have : Nontrivial (V x) := Module.nontrivial_of_finrank_pos (by rw [hL.finrank_fiber x]; norm_num)
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : V x)
  have hON := orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x)
    (hL.apply_apply x) (norm_smul_inv_norm (𝕜 := ℝ) ha₀)
  let b := (basisOfOrthonormalOfCardEqFinrank hON (by simp [hL.finrank_fiber x])).toOrthonormalBasis
    (by simpa using hON)
  let o := b.toBasis.orientation
  have hb0 : b 0 = ‖a₀‖⁻¹ • a₀ := by simp [b]
  have hb1 : b 1 = J x (‖a₀‖⁻¹ • a₀) := by simp [b]
  -- The quarter turn of `o` agrees with `J` on this basis, hence everywhere.
  have hJ : (o.rightAngleRotation : V x →ₗ[ℝ] V x) = (J x : V x →ₗ[ℝ] V x) := by
    refine b.toBasis.ext fun i ↦ ?_
    fin_cases i
    · simpa [hb0, hb1] using o.rightAngleRotation_basis_zero (b := b) rfl
    · simpa [hb0, hb1, hL.apply_apply] using o.rightAngleRotation_basis_one (b := b) rfl
  refine ⟨o, fun a v ↦ ?_⟩
  have hJa : o.rightAngleRotation a = J x a := congr($hJ a)
  rw [frameCoord_def, o.kahler_apply_apply, ← o.inner_rightAngleRotation_left, hJa,
    Complex.real_smul]

/-- **Change of frame.** In a fibre of a Hermitian line, the coordinates `c_a` and `c_b` in the
frames `(a, J a)` and `(b, J b)` satisfy `conj (c_a(b)) c_a(v) = ‖a‖² c_b(v)`. -/
theorem conj_frameCoord_mul_frameCoord (hL : cov.IsHermitianLine J) {x : M} (a b v : V x) :
    conj (frameCoord (J x) a b) * frameCoord (J x) a v = ‖a‖ ^ 2 * frameCoord (J x) b v := by
  have : Fact (Module.finrank ℝ (V x) = 2) := ⟨hL.finrank_fiber x⟩
  obtain ⟨o, ho⟩ := hL.exists_orientation_frameCoord_eq_kahler x
  simp only [ho]
  rw [← o.kahler_swap, o.kahler_mul]

/-- The coordinates of `v` in the frame `(a, J a)` of a fibre of a Hermitian line have norm
`‖a‖ ‖v‖`. -/
theorem norm_frameCoord (hL : cov.IsHermitianLine J) {x : M} (a v : V x) :
    ‖frameCoord (J x) a v‖ = ‖a‖ * ‖v‖ := by
  have : Fact (Module.finrank ℝ (V x) = 2) := ⟨hL.finrank_fiber x⟩
  obtain ⟨o, ho⟩ := hL.exists_orientation_frameCoord_eq_kahler x
  rw [ho, o.norm_kahler]

theorem frameCoord_ne_zero (hL : cov.IsHermitianLine J) {x : M} {a v : V x} (ha : a ≠ 0)
    (hv : v ≠ 0) : frameCoord (J x) a v ≠ 0 := by
  have : Fact (Module.finrank ℝ (V x) = 2) := ⟨hL.finrank_fiber x⟩
  obtain ⟨o, ho⟩ := hL.exists_orientation_frameCoord_eq_kahler x
  rw [ho]
  exact o.kahler_ne_zero ha hv

/-- In a unit frame `(e, J e)`, the coordinates of the direction `v / ‖v‖` are the direction of the
coordinates of `v`. -/
theorem frameCoord_inv_norm_smul (hL : cov.IsHermitianLine J) {x : M} {e : V x} (he : ‖e‖ = 1)
    (v : V x) :
    frameCoord (J x) e (‖v‖⁻¹ • v) = frameCoord (J x) e v / ‖frameCoord (J x) e v‖ := by
  rw [frameCoord_smul_right, hL.norm_frameCoord, he, one_mul, div_eq_inv_mul, Complex.ofReal_inv]

/-- Frame coordinates along a continuous map are continuous. -/
theorem continuous_frameCoord (hL : cov.IsHermitianLine J) [IsContinuousRiemannianBundle F V]
    {Y : Type*} [TopologicalSpace Y] {u : Y → M} (hu : Continuous u) {a v : Π y, V (u y)}
    (ha : Continuous fun y ↦ TotalSpace.mk' F (E := V) (u y) (a y))
    (hv : Continuous fun y ↦ TotalSpace.mk' F (E := V) (u y) (v y)) :
    Continuous fun y ↦ frameCoord (J (u y)) (a y) (v y) := by
  have hJ : Continuous fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x : M ↦ V x →L[ℝ] V x) (u y) (J (u y)) := hL.contMDiff.continuous.comp hu
  simp only [frameCoord_def]
  exact (Complex.continuous_ofReal.comp (ha.inner_bundle hv)).add
    ((Complex.continuous_ofReal.comp ((hJ.clm_bundle_apply ha).inner_bundle hv)).mul
      continuous_const)

/-! ### Degrees of boundary loops in frames -/

variable [IsContinuousRiemannianBundle F V]

/-- **The degree of a boundary loop does not depend on the frame.** Let `u : X → M` be continuous,
`a` and `b` continuous nowhere-zero sections of `V` along `u`, and `γ` a nullhomotopic loop in `X`.
For a section `s` along `u ∘ γ`, the loops of directions of the coordinates of `s` in
the frames `(a, J a)` and `(b, J b)` have the same degree: they differ by the direction of
`conj (c_a(b))`, a loop which factors through the nullhomotopic `γ`. -/
theorem degree_toBasedLoop_eq_of_nullhomotopic (hL : cov.IsHermitianLine J) {X : Type*}
    [TopologicalSpace X] {u : X → M} (hu : Continuous u) {a b : Π x, V (u x)}
    (ha : Continuous fun x ↦ TotalSpace.mk' F (E := V) (u x) (a x))
    (hb : Continuous fun x ↦ TotalSpace.mk' F (E := V) (u x) (b x))
    (ha₀ : ∀ x, a x ≠ 0) (hb₀ : ∀ x, b x ≠ 0) {γ : C(Circle, X)} (hγ : γ.Nullhomotopic)
    {s : Π ζ, V (u (γ ζ))} {da db : C(Circle, Circle)}
    (hda : ∀ ζ, (da ζ : ℂ) = frameCoord (J (u (γ ζ))) (a (γ ζ)) (s ζ) /
      ‖frameCoord (J (u (γ ζ))) (a (γ ζ)) (s ζ)‖)
    (hdb : ∀ ζ, (db ζ : ℂ) = frameCoord (J (u (γ ζ))) (b (γ ζ)) (s ζ) /
      ‖frameCoord (J (u (γ ζ))) (b (γ ζ)) (s ζ)‖) :
    Circle.degree da.toBasedLoop = Circle.degree db.toBasedLoop := by
  -- The change of frame `q = conj (c_a(b))`, a nowhere-zero function on `X`.
  let q : C(X, ℂ) := ⟨fun x ↦ conj (frameCoord (J (u x)) (a x) (b x)),
    Complex.continuous_conj.comp (hL.continuous_frameCoord hu ha hb)⟩
  have hq (x : X) : q x = conj (frameCoord (J (u x)) (a x) (b x)) := rfl
  have hq₀ (x : X) : q x ≠ 0 := by
    rw [hq]
    exact (map_ne_zero _).2 (hL.frameCoord_ne_zero (ha₀ x) (hb₀ x))
  let dq := (q.normalizeToCircle hq₀).comp γ
  -- Its loop along `γ` is nullhomotopic, so it has degree zero.
  have hdq : dq.circleDegree = 0 := by
    obtain ⟨c, hc⟩ := hγ.comp_right (q.normalizeToCircle hq₀)
    rw [hc.circleDegree_eq, ContinuousMap.circleDegree_const]
  -- In the frame `b` the direction of `s` is that in the frame `a` times the direction of `q`.
  have hn (z : ℂ) : z / ‖z‖ = NormedSpace.normalize z := by
    simp [NormedSpace.normalize_eq_div_norm]
  have hmul : db = dq * da := by
    ext ζ
    have hpos : 0 < ‖a (γ ζ)‖ ^ 2 := by have := norm_pos_iff.2 (ha₀ (γ ζ)); positivity
    have hcb : frameCoord (J (u (γ ζ))) (b (γ ζ)) (s ζ) =
        (‖a (γ ζ)‖ ^ 2)⁻¹ • (q (γ ζ) * frameCoord (J (u (γ ζ))) (a (γ ζ)) (s ζ)) := by
      rw [hq, hL.conj_frameCoord_mul_frameCoord, Complex.real_smul, ← mul_assoc]
      push_cast
      rw [inv_mul_cancel₀ (by exact_mod_cast hpos.ne'), one_mul]
    rw [hdb, hn, hcb, NormedSpace.normalize_smul_of_pos (inv_pos.2 hpos), Complex.normalize_mul,
      ← hn, ← hn, mul_apply, Circle.coe_mul, hda]
    simp [dq]
  rw [Circle.degree_toBasedLoop, Circle.degree_toBasedLoop, hmul, ContinuousMap.circleDegree_mul,
    hdq, zero_add]

/-- **The degree of a boundary loop along a homotopy.** Let `Ψ : [0, 1] × S¹ → M` be continuous,
`w` a continuous nowhere-zero section of `V` along `Ψ`, and `s` a continuous section along `Ψ`
with no zero. The loops of directions of the coordinates of `s` in the frame `(w, J w)` at the
times `0` and `1` have the same degree. -/
theorem degree_toBasedLoop_eq_of_homotopy (hL : cov.IsHermitianLine J)
    {Ψ : unitInterval × Circle → M} (hΨ : Continuous Ψ) {w s : Π p, V (Ψ p)}
    (hw : Continuous fun p ↦ TotalSpace.mk' F (E := V) (Ψ p) (w p))
    (hs : Continuous fun p ↦ TotalSpace.mk' F (E := V) (Ψ p) (s p))
    (hw₀ : ∀ p, w p ≠ 0) (hs₀ : ∀ p, s p ≠ 0) {d₀ d₁ : C(Circle, Circle)}
    (hd₀ : ∀ ζ, (d₀ ζ : ℂ) = frameCoord (J (Ψ (0, ζ))) (w (0, ζ)) (s (0, ζ)) /
      ‖frameCoord (J (Ψ (0, ζ))) (w (0, ζ)) (s (0, ζ))‖)
    (hd₁ : ∀ ζ, (d₁ ζ : ℂ) = frameCoord (J (Ψ (1, ζ))) (w (1, ζ)) (s (1, ζ)) /
      ‖frameCoord (J (Ψ (1, ζ))) (w (1, ζ)) (s (1, ζ))‖) :
    Circle.degree d₀.toBasedLoop = Circle.degree d₁.toBasedLoop :=
  Circle.degree_toBasedLoop_eq_of_homotopy_div_norm
    ⟨fun p ↦ frameCoord (J (Ψ p)) (w p) (s p), hL.continuous_frameCoord hΨ hw hs⟩
    (fun p ↦ hL.frameCoord_ne_zero (hw₀ p) (hs₀ p)) hd₀ hd₁

end FrameCoordinates

end CovariantDerivative.IsHermitianLine

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] in
/-- **The frame coordinates of a section along a continuous map.** Let `σ` be a smooth section of a
Hermitian line, `u : N → M` a smooth map and `e` a smooth section of `V` along `u`. Along a
continuous map `γ : Y → N` on which `σ ∘ u` does not vanish and `e` has length one, the coordinates
`⟪e, σ / ‖σ‖⟫ + i ⟪J e, σ / ‖σ‖⟫` of `σ / ‖σ‖` in the frame `(e, J e)` form a continuous map `d`
to the unit circle. For `Y` the circle, `d` is a loop; for `Y = P × S¹` it is a family of loops. -/
theorem exists_continuousMap_frameCoordinate (hL : cov.IsHermitianLine J) {σ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {u : N → M} (hu : ContMDiff I' I ∞ u) {e : Π z : N, V (u z)}
    (he : ContMDiff I' (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F (E := V) (u z) (e z)))
    {Y : Type*} [TopologicalSpace Y] {γ : Y → N} (hγ : Continuous γ)
    (hγσ : ∀ ζ, σ (u (γ ζ)) ≠ 0) (he₁ : ∀ ζ, ‖e (γ ζ)‖ = 1) :
    ∃ d : C(Y, Circle), ∀ ζ, (d ζ : ℂ) =
      inner ℝ (e (γ ζ)) (‖σ (u (γ ζ))‖⁻¹ • σ (u (γ ζ))) +
        inner ℝ (J (u (γ ζ)) (e (γ ζ))) (‖σ (u (γ ζ))‖⁻¹ • σ (u (γ ζ))) * Complex.I := by
  set c : N → ℂ := fun z ↦ inner ℝ (e z) (‖σ (u z)‖⁻¹ • σ (u z)) +
    inner ℝ (J (u z) (e z)) (‖σ (u z)‖⁻¹ • σ (u z)) * Complex.I
  -- Away from the zeros of `σ ∘ u`, both coordinates are continuous.
  have hc (z : N) (hz : σ (u z) ≠ 0) : ContinuousAt c z := by
    have hunit : ContMDiffAt I' (I.prod 𝓘(ℝ, F)) ∞
        (fun z ↦ TotalSpace.mk' F (E := V) (u z) (‖σ (u z)‖⁻¹ • σ (u z))) z :=
      (TauCeti.VectorBundle.contMDiffAt_inv_norm_smul hσ hz).comp z (hu z)
    have hJe : ContMDiff I' (I.prod 𝓘(ℝ, F)) ∞
        (fun z ↦ TotalSpace.mk' F (E := V) (u z) (J (u z) (e z))) :=
      (hL.contMDiff.comp hu).clm_bundle_apply he
    exact (Complex.continuous_ofReal.continuousAt.comp ((he z).inner_bundle hunit).continuousAt).add
      ((Complex.continuous_ofReal.continuousAt.comp
        ((hJe z).inner_bundle hunit).continuousAt).mul continuousAt_const)
  have hnorm (ζ : Y) : ‖c (γ ζ)‖ = 1 := by
    have h := hL.inner_sq_add_inner_apply_sq_eq_norm_sq (he₁ ζ) (‖σ (u (γ ζ))‖⁻¹ • σ (u (γ ζ)))
    have h₁ : ‖‖σ (u (γ ζ))‖⁻¹ • σ (u (γ ζ))‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (hγσ ζ)
    rw [h₁, one_pow] at h
    rw [Complex.norm_add_mul_I, h, Real.sqrt_one]
  refine ⟨⟨fun ζ ↦ ⟨c (γ ζ), mem_sphere_zero_iff_norm.2 (hnorm ζ)⟩, ?_⟩, fun ζ ↦ rfl⟩
  exact (continuous_iff_continuousAt.2 fun ζ ↦ (hc _ (hγσ ζ)).comp hγ.continuousAt).subtype_mk _

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ContMDiffCovariantDerivative cov ∞]

/-- **The curvature against a cutoff in a unit frame.** Let `e` be a smooth section of a
Hermitian line over an oriented boundaryless surface, of length one on an open set `U`, and let
`θ` be a smooth one-form representing its phase form. Then every compactly supported `C¹` function
`φ` with `tsupport φ ⊆ U` satisfies `∫ dφ ∧ θ = -∫ φ f`, where `f` is the curvature form. -/
theorem integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_smul_lineCurvatureForm
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {U : Set M} (hU : IsOpen U)
    (he₁ : ∀ y ∈ U, ‖e y‖ = 1) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J e x v) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    integralTopForm o ((mextDeriv (RoughForm.ofFunction I φ)).wedge θ.val) =
      -integralTopForm o (fun x ↦ φ x • cov.lineCurvatureForm J x) := by
  let b : Module.Basis (Fin 2) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  -- On the support of `φ` the curvature form is `dθ`.
  have heq : (fun x ↦ φ x • mextDeriv θ.val x) = fun x ↦ φ x • cov.lineCurvatureForm J x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hL.lineCurvatureForm_eq_mextDeriv he hU he₁ θ hθ (hφU hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hf : IsSmoothForm I 0 (fun x ↦ φ x • cov.lineCurvatureForm J x) := by
    rw [isSmoothForm_def]
    exact fun x ↦ (hφ.contMDiffAt.smul_section
      ((hL.isSmoothForm_lineCurvatureForm.contMDiff x).of_le (by simp))).of_le zero_le_one
  have hi := hf.integrableTopForm (hφc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_left _
      (show M → E [⋀^Fin 2]→L[ℝ] ℝ from cov.lineCurvatureForm J))) b
  rw [← heq]
  exact TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg o
    (fun x _ ↦ (θ.isSmoothForm.contMDiff x).of_le (by simp)) hφ hφc (heq ▸ hi)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ContMDiffCovariantDerivative cov ∞] in
/-- Pointwise form of `CovariantDerivative.IsHermitianLine.phaseForm_apply_eq_add` against `dψ`:
where `η` and `θ` are the phase forms of `u` and of a unit frame `e`,
`dψ ∧ η = dψ ∧ θ + dψ ∧ (z₀ dz₁ - z₁ dz₀)` with `z₀ = ⟪e, u⟫` and `z₁ = ⟪J e, u⟫`. -/
private theorem wedge_apply_eq_add_wedge_angleForm (hL : cov.IsHermitianLine J) (ψ : M → ℝ)
    {e u : Π x : M, V x} {θ η : RoughForm I M ℝ 1} {y : M} (he : MDiffAt (T% e) y)
    (hu : MDiffAt (T% u) y) (he₁ : ∀ᶠ y' in 𝓝 y, ‖e y'‖ = 1) (hu₁ : ‖u y‖ = 1)
    (hθ : ∀ v : TangentSpace I y, θ y ![v] = cov.phaseForm J e y v)
    (hη : ∀ v : TangentSpace I y, η y ![v] = cov.phaseForm J u y v) :
    (mextDeriv (RoughForm.ofFunction I ψ)).wedge η y =
      (mextDeriv (RoughForm.ofFunction I ψ)).wedge θ y +
        (mextDeriv (RoughForm.ofFunction I ψ)).wedge (fun x ↦
          (fun y ↦ inner ℝ (e y) (u y)) x •
              mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (J y (e y)) (u y)) x -
            (fun y ↦ inner ℝ (J y (e y)) (u y)) x •
              mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (e y) (u y)) x) y := by
  have hη' (w : TangentSpace I y) : η y ![w] = θ y ![w] +
      (inner ℝ (e y) (u y) *
          mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (J y (e y)) (u y)) y ![w] -
        inner ℝ (J y (e y)) (u y) *
          mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (e y) (u y)) y ![w]) := by
    rw [hη, hθ, hL.phaseForm_apply_eq_add he hu he₁ hu₁]
  ext v
  have hv : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  rw [← hv]
  simp only [add_apply, RoughForm.wedge_apply_one_one, hη', sub_apply, smul_apply, smul_eq_mul]
  ring

/-- **The contribution of a zero to the curvature integral of a Hermitian line.** Let `g` be an
oriented parametrization of a neighbourhood of a point `g 0` of an oriented boundaryless surface,
`e` a smooth section of the Hermitian line of length one near `g (closedBall 0 b)`, with smooth
phase form `θ`, and `u` a section of length one and class `C²` on the image `g {x | r ≤ ‖x‖ ≤ b}`
of an annulus, with phase form `η` there. Let `ψ` be a `C¹` cutoff supported in `g (ball 0 b)` and
equal to `1` on `g (closedBall 0 r)`. Then

`∫ dψ ∧ η = -∫ ψ f - 2π deg d`,

where `f` is the curvature form and `d` is the loop of coordinates `⟪e, u⟫ + i ⟪J e, u⟫` of `u`
in the frame `(e, J e)` along the circle of radius `r`. The values of `u` and `η` on
`g (ball 0 r)` play no role. -/
theorem integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g x)
    {r b : ℝ} (hr : 0 < r) (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U)
    (hg₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I 2 g x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1)
    (hψb : tsupport ψ ⊆ g '' ball 0 b)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hbW : g '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J e x v)
    {u : Π x : M, V x}
    (hu : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, r ≤ ‖x‖ →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% u) (g x))
    (hu₁ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, r ≤ ‖x‖ → ‖u (g x)‖ = 1)
    {η : RoughForm I M ℝ 1}
    (hη : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, r ≤ ‖x‖ →
      ∀ v : TangentSpace I (g x), η (g x) ![v] = cov.phaseForm J u (g x) v)
    (d : C(Circle, Circle))
    (hd : ∀ (ζ : Circle) (y : M), y = g (Complex.orthonormalBasisOneI.repr (r * ζ)) →
      (d ζ : ℂ) = inner ℝ (e y) (u y) + inner ℝ (J y (e y)) (u y) * Complex.I) :
    integralTopForm o ((mextDeriv (RoughForm.ofFunction I ψ)).wedge η) =
      -integralTopForm o (fun x ↦ ψ x • cov.lineCurvatureForm J x) -
        2 * π * Circle.degree d.toBasedLoop := by
  set z₀ : M → ℝ := fun y ↦ inner ℝ (e y) (u y)
  set z₁ : M → ℝ := fun y ↦ inner ℝ (J y (e y)) (u y)
  set α : RoughForm I M ℝ 1 := fun y ↦
    z₀ y • mextDeriv (RoughForm.ofFunction I z₁) y - z₁ y • mextDeriv (RoughForm.ofFunction I z₀) y
  have hgW {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedBall 0 b) : g x ∈ W :=
    hbW ⟨x, hx, rfl⟩
  have hcases := eventually_eq_or_exists_of_cutoff hg hr hbU hψr hψb
  have hz₀ (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b) (hxr : r ≤ ‖x‖) :
      ContMDiffAt I 𝓘(ℝ) 2 z₀ (g x) :=
    ((he (g x)).of_le (by simp)).inner_bundle (hu x hx hxr)
  have hz₁ (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b) (hxr : r ≤ ‖x‖) :
      ContMDiffAt I 𝓘(ℝ) 2 z₁ (g x) :=
    (((hL.contMDiff (g x)).clm_bundle_apply (he (g x))).of_le (by simp)).inner_bundle
      (hu x hx hxr)
  -- Off the points where `ψ` is locally constant, `η = θ + z₀ dz₁ - z₁ dz₀`.
  have hsplit : (mextDeriv (RoughForm.ofFunction I ψ)).wedge η =
      (mextDeriv (RoughForm.ofFunction I ψ)).wedge θ.val +
        (mextDeriv (RoughForm.ofFunction I ψ)).wedge α := by
    funext y
    rcases hcases y with hy | ⟨x, hx, hxr, rfl⟩
    · simp only [Pi.add_apply, mextDeriv_ofFunction_wedge_apply_eq_zero hy, add_zero]
    · exact wedge_apply_eq_add_wedge_angleForm hL ψ ((he (g x)).mdifferentiableAt (by simp))
        ((hu x hx hxr).mdifferentiableAt (by simp))
        (Filter.eventually_of_mem (hW.mem_nhds (hgW hx)) he₁) (hu₁ x hx hxr) (hθ (g x))
        (hη x hx hxr)
  have hψc : HasCompactSupport ψ := .of_tsupport_subset_image (isCompact_closedBall 0 b)
    (fun x hx ↦ (hg₂ x hx).continuousAt.continuousWithinAt)
    (hψb.trans (image_mono ball_subset_closedBall))
  have hc (β : RoughForm I M ℝ 1) : IsCompact (_root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ)
      ((mextDeriv (RoughForm.ofFunction I ψ)).wedge β)) :=
    hψc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mextDeriv_ofFunction_wedge_subset ψ β)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hsθ : IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I ψ)).wedge θ.val) :=
    (IsSmoothForm.continuous_mextDeriv (isSmoothForm_ofFunction_iff.2 hψ)).wedge
      (θ.isSmoothForm.of_le (by simp))
  have hsα : IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I ψ)).wedge α) :=
    isSmoothForm_mextDeriv_ofFunction_wedge hψ fun y ↦ (hcases y).imp id
      fun ⟨x, hx, hxr, hxy⟩ ↦
        hxy ▸ contMDiffAt_smul_mextDeriv_sub_smul_mextDeriv (hz₀ x hx hxr) (hz₁ x hx hxr)
  have hz (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b) (hxr : r ≤ ‖x‖) :
      z₀ (g x) ^ 2 + z₁ (g x) ^ 2 = 1 := by
    rw [hL.inner_sq_add_inner_apply_sq_eq_norm_sq (he₁ _ (hgW hx)), hu₁ x hx hxr, one_pow]
  rw [hsplit, integralTopForm_add o hsθ hsα (hc θ.val) (hc α),
    integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_smul_lineCurvatureForm o hL he hW he₁ θ hθ
      hψ hψc (hψb.trans ((image_mono ball_subset_closedBall).trans hbW)),
    integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_two_pi_mul_degree o hg ho hr hbU hg₂ hψ hψr
      hψb hz₀ hz₁ hz d fun ζ ↦ hd ζ _ rfl]
  ring

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Near a point where a smooth section `σ` does not vanish, a one-form `η` equal there to the
phase form of `σ / ‖σ‖` is `C¹`, and its exterior derivative is the curvature form. -/
private theorem contMDiffAt_and_mextDeriv_eq_of_ne_zero (hL : cov.IsHermitianLine J)
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) {η : RoughForm I M ℝ 1}
    (hη : ∀ y, σ y ≠ 0 → ∀ v : TangentSpace I y,
      η y ![v] = cov.phaseForm J (fun y ↦ ‖σ y‖⁻¹ • σ y) y v) {x : M} (hx : σ x ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (η y)) x ∧
      mextDeriv η x = cov.lineCurvatureForm J x := by
  obtain ⟨u, hu, N, hN, hxN, hNu⟩ := TauCeti.VectorBundle.exists_contMDiff_eqOn_inv_norm_smul hσ hx
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J u hL.contMDiff hu
  have hN1 (y) (hy : y ∈ N) : ‖u y‖ = 1 := by
    rw [(hNu y hy).2]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hNu y hy).1
  have hηθ : ∀ᶠ y in 𝓝 x, η y = θ.val y := Filter.eventually_of_mem (hN.mem_nhds hxN) fun y hy ↦ by
    -- The covariant derivative at `y` only sees the section near `y`, where it is `u`.
    have hcov : cov (fun y ↦ ‖σ y‖⁻¹ • σ y) y = cov u y :=
      (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
        ((hu y).mdifferentiableAt (by simp))
        (Filter.eventually_of_mem (hN.mem_nhds hy) fun y' hy' ↦ (hNu y' hy').2)).symm
    ext v
    have hv : ![v 0] = v := by
      ext i
      fin_cases i
      rfl
    rw [← hv, hη y (hNu y hy).1, hθ, phaseForm_apply, phaseForm_apply, hcov, (hNu y hy).2]
  refine ⟨((θ.isSmoothForm.contMDiff x).of_le (by simp)).congr_of_eventuallyEq
    (hηθ.mono fun y hy ↦ by simp only [hy]), ?_⟩
  rw [hL.lineCurvatureForm_eq_mextDeriv hu hN hN1 θ hθ hxN, mextDeriv_congr_of_eventuallyEq hηθ]

/-- **Chern's computation of the curvature integral of a Hermitian line over a closed surface.**
Let `σ` be a smooth section of a Hermitian line over a closed oriented surface, vanishing exactly
on a finite set `Z`, and let `η` be a one-form equal to the phase form of `σ / ‖σ‖` off `Z`. For
each zero `p`, choose the data of `CovariantDerivative.IsHermitianLine.`
`integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree`: an oriented
parametrization `g p` of a neighbourhood of `p = g p 0` meeting `Z` only in `p`, a smooth
section `e p` of unit length there with phase form `θ p`, a cutoff `ψ p` equal to `1` near `p`,
and the loop `d p` of coordinates of `σ / ‖σ‖` in the frame
`(e p, J e p)` along a small circle. Then the integral of the curvature form `f` is
`-2π ∑_{p ∈ Z} deg (d p)`: the integral of `i F / 2π = -f / 2π` is the sum of the local degrees
of `σ` at its zeros. -/
theorem integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_sum_degree [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) {Z : Finset M} (hZ : ∀ y, σ y = 0 ↔ y ∈ Z)
    {η : RoughForm I M ℝ 1}
    (hη : ∀ y ∉ Z, ∀ v : TangentSpace I y,
      η y ![v] = cov.phaseForm J (fun y ↦ ‖σ y‖⁻¹ • σ y) y v)
    (U : M → Opens (EuclideanSpace ℝ (Fin 2))) (g : M → EuclideanSpace ℝ (Fin 2) → M)
    (hg : ∀ p ∈ Z, IsOpenEmbedding (g p ∘ ((↑) : U p → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ p ∈ Z, ∀ x ∈ U p, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o (g p) x)
    (hg0 : ∀ p ∈ Z, g p 0 = p) (r b : M → ℝ) (hr : ∀ p ∈ Z, 0 < r p)
    (hbU : ∀ p ∈ Z, closedBall (0 : EuclideanSpace ℝ (Fin 2)) (b p) ⊆ U p)
    (hg₂ : ∀ p ∈ Z, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (b p),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I 2 (g p) x)
    (hgZ : ∀ p ∈ Z, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (b p), g p x ∈ Z → x = 0)
    (ψ : M → M → ℝ) (hψ : ∀ p ∈ Z, ContMDiff I 𝓘(ℝ) 1 (ψ p))
    (hψr : ∀ p ∈ Z, ∀ x ∈ closedBall 0 (r p), ψ p (g p x) = 1)
    (hψb : ∀ p ∈ Z, tsupport (ψ p) ⊆ g p '' ball 0 (b p))
    (e : M → Π x : M, V x) (he : ∀ p ∈ Z, CMDiff ∞ (T% (e p))) (W : M → Set M)
    (hW : ∀ p ∈ Z, IsOpen (W p)) (hbW : ∀ p ∈ Z, g p '' closedBall 0 (b p) ⊆ W p)
    (he₁ : ∀ p ∈ Z, ∀ y ∈ W p, ‖e p y‖ = 1) (θ : M → SmoothForm I M ℝ 1)
    (hθ : ∀ p ∈ Z, ∀ x (v : TangentSpace I x), (θ p).val x ![v] = cov.phaseForm J (e p) x v)
    (d : M → C(Circle, Circle))
    (hd : ∀ p ∈ Z, ∀ (ζ : Circle) (y : M),
      y = g p (Complex.orthonormalBasisOneI.repr (r p * ζ)) →
        (d p ζ : ℂ) = inner ℝ (e p y) (‖σ y‖⁻¹ • σ y) +
          inner ℝ (J y (e p y)) (‖σ y‖⁻¹ • σ y) * Complex.I) :
    integralTopForm o (cov.lineCurvatureForm J) =
      -(2 * π * ∑ p ∈ Z, (Circle.degree (d p).toBasedLoop : ℝ)) := by
  classical
  set f := cov.lineCurvatureForm J
  have hf : IsSmoothForm I 1 f := hL.isSmoothForm_lineCurvatureForm.of_le (by simp)
  have hloc (x) (hx : x ∉ Z) := contMDiffAt_and_mextDeriv_eq_of_ne_zero hL hσ
    (fun y hy ↦ hη y (mt (hZ y).2 hy)) (mt (hZ x).1 hx)
  -- Each cutoff is locally constant at every zero: `1` at its own, `0` at the others.
  have hψloc (p) (hp : p ∈ Z) (q) (hq : q ∈ Z) : ∀ᶠ y in 𝓝 q, ψ p y = if q = p then 1 else 0 := by
    split_ifs with hqp
    · simpa [hqp, hg0 p hp] using
        eventually_eq_one_of_cutoff (hg p hp) (hr p hp) (hbU p hp) (hψr p hp) (hψb p hp)
    · refine notMem_tsupport_iff_eventuallyEq.mp fun hqψ ↦ hqp ?_
      obtain ⟨x, hx, rfl⟩ := hψb p hp hqψ
      rw [hgZ p hp x (ball_subset_closedBall hx) hq, hg0 p hp]
  have hsψ (p) (hp : p ∈ Z) :
      IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η) :=
    isSmoothForm_mextDeriv_ofFunction_wedge (hψ p hp) fun y ↦ (em (y ∈ Z)).imp
      (fun hy ↦ (hψloc p hp y hy).mono fun _ h ↦ h.trans (hψloc p hp y hy).self_of_nhds.symm)
      fun hy ↦ (hloc y hy).1.of_le zero_le_one
  have hψs (p) (hp : p ∈ Z) : ∀ᶠ y in 𝓝 p, ∑ q ∈ Z, ψ q y = 1 := by
    filter_upwards [(Z.eventually_all).2 fun q hq ↦ hψloc q hq p hp] with y hy
    simpa [hp] using Finset.sum_congr rfl hy
  have hzero (p) (hp : p ∈ Z) :
      integralTopForm o ((mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η) =
        -integralTopForm o (fun x ↦ ψ p x • f x) - 2 * π * Circle.degree (d p).toBasedLoop := by
    have hgZ' (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (b p)) (hxr : r p ≤ ‖x‖) :
        σ (g p x) ≠ 0 :=
      mt (hZ _).1 fun h ↦ (hr p hp).not_ge (by simpa [hgZ p hp x hx h] using hxr)
    exact integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree o hL (hg p hp)
      (ho p hp) (hr p hp) (hbU p hp) (hg₂ p hp) (hψ p hp) (hψr p hp) (hψb p hp) (he p hp)
      (hW p hp) (hbW p hp) (he₁ p hp) (θ p) (hθ p hp)
      (fun x hx hxr ↦
        (TauCeti.VectorBundle.contMDiffAt_inv_norm_smul hσ (hgZ' x hx hxr)).of_le (by simp))
      (fun x hx hxr ↦ norm_smul_inv_norm (𝕜 := ℝ) (hgZ' x hx hxr))
      (fun x hx hxr v ↦ hη _ (mt (hZ _).2 (hgZ' x hx hxr)) v) (d p) (hd p hp)
  -- Split `f = (1 - ∑ ψ p) f + ∑ ψ p f` and apply Stokes' theorem to the first part.
  have hfsplit : f = (fun x ↦ (1 - ∑ p ∈ Z, ψ p : M → ℝ) x • f x) +
      ∑ p ∈ Z, fun x ↦ ψ p x • f x := funext fun x ↦ by simp [← Finset.sum_smul, ← add_smul]
  have hφ : ContMDiff I 𝓘(ℝ) 1 (1 - ∑ p ∈ Z, ψ p : M → ℝ) :=
    contMDiff_const.sub (by simpa only [Finset.sum_fn] using ContMDiff.sum hψ)
  let b₂ := Module.finBasisOfFinrankEq ℝ E (n := 2) (by simpa using o.card_eq.symm)
  have hi {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) 1 c) : IntegrableTopForm (fun x ↦ c x • f x) :=
    (hf.fun_smul_of_continuous hc.continuous).integrableTopForm (isClosed_tsupport _).isCompact b₂
  rw [hfsplit, integralTopForm_add_of_integrable o (hi hφ)
      (IntegrableTopForm.sum b₂ _ Z fun p hp ↦ hi (hψ p hp)),
    integralTopForm_sum o _ Z fun p hp ↦ hi (hψ p hp),
    integralTopForm_one_sub_sum_smul_eq_sum o hf (fun x hx ↦ (hloc x hx).1)
      (fun x hx ↦ (hloc x hx).2) hψ hψs hsψ]
  -- In degree `1 + 1 = 2` the cast is the identity.
  simp only [LinearEquiv.cast_apply, cast_eq, Finset.sum_congr rfl hzero, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum]
  ring

end CovariantDerivative.IsHermitianLine
