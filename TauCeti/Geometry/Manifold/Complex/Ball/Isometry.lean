/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
public import TauCeti.Geometry.Manifold.Complex.Ball.KahlerForm
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.KahlerPotential

/-!
# `U(1, n)` acts on the complex unit ball by holomorphic isometries

The group `U(1, q)` acts on the open unit ball of `EuclideanSpace ℂ q` by the fractional linear
maps `Matrix.GeneralLinearGroup.ballMap`. The action is holomorphic and transitive, and it
preserves the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)` of the ball
(`TauCeti.ComplexUnitBall.kahlerForm`), and hence its Riemannian metric. This makes the unit ball a
homogeneous Kähler manifold, the ball model of complex hyperbolic space.

Conversely, every holomorphic isometry of the ball is the map of an element of `U(1, q)`: a
holomorphic isometry is a biholomorphism, and the biholomorphisms of the ball are known
(`TauCeti.Matrix.indefiniteUnitaryGroup.exists_eqOn_ballMap_of_invOn`).

## Main definitions

* `TauCeti.ComplexUnitBall.instMulAction`: the action of `U(1, q)` on the ball.
* `TauCeti.ComplexUnitBall.unitaryToIsom`: the homomorphism from `U(1, q)` to the group of
  Riemannian isometries of the ball.

## Main results

* `TauCeti.ComplexUnitBall.instContMDiffConstSMul`: the action is by holomorphic maps.
* `TauCeti.ComplexUnitBall.instIsPretransitive`: the action is transitive.
* `TauCeti.ComplexUnitBall.homeomorphBall_smul`: it corresponds to the action of `PU(1, q)` on the
  subtype `Metric.ball 0 1`.
* `TauCeti.ComplexUnitBall.mpullback_smul_kahlerForm`: the Kähler form is `U(1, q)`-invariant.
* `TauCeti.ComplexUnitBall.inner_mfderiv_smul`: the metric is `U(1, q)`-invariant.
* `TauCeti.ComplexUnitBall.exists_unitaryToIsom_eq_iff`: **the holomorphic isometries of the ball
  are the maps of the elements of `U(1, q)`**, and by
  `TauCeti.ComplexUnitBall.unitaryToIsom_eq_unitaryToIsom_iff` the element is determined up to a
  unit scalar. So `PU(1, q)` is the group of holomorphic isometries.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle Matrix.GeneralLinearGroup TauCeti.Matrix
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.ComplexUnitBall

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- An element `g` of `U(1, q)` sends a point `x` of the open unit ball to `ballMap g x`. -/
instance instSMul :
    SMul (indefiniteUnitaryGroup (Fin 1) q ℂ) (ComplexUnitBall (EuclideanSpace ℂ q)) where
  smul g x := mk (ballMap g x) ((norm_ballMap_lt_one_iff g.property
    (ballMapDenom_ne_zero g.property x.norm_coe_lt_one.le)).2 x.norm_coe_lt_one)

/-- The action of `U(1, q)` on the ball is by fractional linear maps. -/
@[simp]
theorem coe_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    ((g • x : ComplexUnitBall (EuclideanSpace ℂ q)) : EuclideanSpace ℂ q) = ballMap g x :=
  coe_mk _ _

/-- `U(1, q)` acts on the open unit ball by fractional linear maps. -/
instance instMulAction :
    MulAction (indefiniteUnitaryGroup (Fin 1) q ℂ) (ComplexUnitBall (EuclideanSpace ℂ q)) where
  one_smul x := ext (by rw [coe_smul, Subgroup.coe_one, ballMap_one])
  mul_smul g h x := ext <| by
    rw [coe_smul, coe_smul, coe_smul, Subgroup.coe_mul,
      ballMap_mul_of_mem h.property x.norm_coe_lt_one.le]

/-- The homeomorphism `homeomorphBall` carries the action of `g ∈ U(1, q)` on the manifold
`ComplexUnitBall` to the action of the class of `g` in `PU(1, q)` on the ball. -/
@[simp]
theorem homeomorphBall_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    homeomorphBall _ (g • x) =
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) • homeomorphBall _ x :=
  Subtype.ext <| by
    rw [coe_homeomorphBall, coe_smul, ProjectiveIndefiniteUnitaryGroup.coe_mk_smul_ball,
      coe_homeomorphBall]

/-- **`U(1, q)` acts transitively on the ball.** -/
instance instIsPretransitive : MulAction.IsPretransitive (indefiniteUnitaryGroup (Fin 1) q ℂ)
    (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  (MulAction.isPretransitive_iff_base 0).2 fun x ↦ by
    obtain ⟨g, hg⟩ := indefiniteUnitaryGroup.exists_ballMap_zero_eq x.norm_coe_lt_one
    exact ⟨g, ext (by rw [coe_smul, coe_zero, hg])⟩

/-- Each element of `U(1, q)` acts on the ball by an analytic map, over every scalar field of `ℂ`;
over `ℂ` itself this says that the action is holomorphic. -/
instance instContMDiffConstSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {n : ℕ∞ω} : ContMDiffConstSMul 𝓘(𝕜, EuclideanSpace ℂ q) n
      (indefiniteUnitaryGroup (Fin 1) q ℂ) (ComplexUnitBall (EuclideanSpace ℂ q)) where
  contMDiff_const_smul g := by
    rw [← contMDiff_coe_comp_iff, show coe ∘ (g • ·) =
      fun x : ComplexUnitBall (EuclideanSpace ℂ q) ↦ ballMap (g : Matrix.GeneralLinearGroup _ ℂ) x
      from funext (coe_smul g)]
    exact contMDiff_comp_coe fun x hx ↦
      (contDiffAt_ballMap (ballMapDenom_ne_zero g.property hx.le)).restrict_scalars 𝕜

/-- The differential of the action of `g ∈ U(1, q)` on the ball is the derivative of its fractional
linear map, over every scalar field of `ℂ`. -/
@[simp]
theorem mfderiv_smul_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v : EuclideanSpace ℂ q) :
    mfderiv 𝓘(𝕜, EuclideanSpace ℂ q) 𝓘(𝕜, EuclideanSpace ℂ q)
        (g • · : ComplexUnitBall (EuclideanSpace ℂ q) → ComplexUnitBall (EuclideanSpace ℂ q))
        x v =
      fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x v :=
  mfderiv_apply ((differentiableAt_ballMap (ballMapDenom_ne_zero g.property
    x.norm_coe_lt_one.le)).hasFDerivAt.restrictScalars 𝕜) (coe_smul g) v

/-- The Levi form of the Kähler potential of the ball is `U(1, q)`-invariant. -/
private theorem manifoldLeviForm_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v w : EuclideanSpace ℂ q) :
    manifoldLeviForm (EuclideanSpace ℂ q) kahlerPotential (g • x)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x v)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x w) =
      manifoldLeviForm (EuclideanSpace ℂ q) kahlerPotential x v w := by
  rw [manifoldLeviForm_kahlerPotential_eq_leviForm, manifoldLeviForm_kahlerPotential_eq_leviForm,
    coe_smul]
  exact leviForm_neg_log_one_sub_norm_sq_ballMap g.property x.norm_coe_lt_one v w

/-- **The Kähler form of the ball is `U(1, q)`-invariant**: `g^* ω = ω` for `g ∈ U(1, q)`. -/
theorem mpullback_smul_kahlerForm (g : indefiniteUnitaryGroup (Fin 1) q ℂ) :
    SmoothForm.mpullback
        (g • · : ComplexUnitBall (EuclideanSpace ℂ q) → ComplexUnitBall (EuclideanSpace ℂ q))
        (contMDiff_const_smul g) kahlerForm = kahlerForm := by
  have h (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v w : EuclideanSpace ℂ q) :
      kahlerForm.eval₂ (g • x) (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x v)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x w) = kahlerForm.eval₂ x v w := by
    simp only [eval₂_kahlerForm_eq_manifoldLeviForm, manifoldLeviForm_smul]
  -- `TangentSpace 𝓘(ℝ, E) x` is the model space `E` only by definition. The Levi forms are
  -- rewritten for vectors of `E` in `h`, and the final `exact` identifies the two types.
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, mfderiv_smul_apply g x v, mfderiv_smul_apply g x w]
  exact h x v w

/-- **The complex hyperbolic metric is `U(1, q)`-invariant**: the differential of the action of
`g ∈ U(1, q)` on the ball preserves inner products. -/
theorem inner_mfderiv_smul (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) x) :
    inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) (g • ·) x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) (g • ·) x w) = inner ℝ v w := by
  have h (v w : EuclideanSpace ℂ q) :
      riemannianMetric.inner (g • x)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x v)
        (fderiv ℂ (ballMap (g : Matrix.GeneralLinearGroup _ ℂ)) x w) =
      riemannianMetric.inner x v w := by
    simp only [riemannianMetric_inner_eq_manifoldLeviForm, manifoldLeviForm_smul]
  rw [inner_eq_riemannianMetric_inner, inner_eq_riemannianMetric_inner,
    mfderiv_smul_apply g x v, mfderiv_smul_apply g x w]
  -- `h` is stated for vectors of the model space, which `TangentSpace` is by definition.
  exact h v w

/-- The action of `U(1, q)` on the ball, as a homomorphism to the group of Riemannian isometries of
the complex hyperbolic metric. -/
def unitaryToIsom : indefiniteUnitaryGroup (Fin 1) q ℂ →*
    Isom 𝓘(ℝ, EuclideanSpace ℂ q) (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  RiemannianIsometry.constSMulHom inner_mfderiv_smul

/-- The isometry given by `g ∈ U(1, q)` sends `x` to `g • x`. -/
@[simp]
theorem unitaryToIsom_apply (g : indefiniteUnitaryGroup (Fin 1) q ℂ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) : unitaryToIsom g x = g • x := by
  rw [unitaryToIsom, RiemannianIsometry.constSMulHom_apply, RiemannianIsometry.constSMul_apply]

/-! ### Holomorphic isometries -/

section Holomorphic

local notation "𝔼" => EuclideanSpace ℂ q
local notation "𝔹" => ComplexUnitBall (EuclideanSpace ℂ q)

/-- Two elements of `U(1, q)` give the same isometry of the ball iff they differ by a unit scalar,
that is, iff they have the same class in `PU(1, q)`. -/
theorem unitaryToIsom_eq_unitaryToIsom_iff {g h : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ} :
    unitaryToIsom g = unitaryToIsom h ↔
      (g : Matrix.ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = h := by
  rw [← Matrix.indefiniteUnitaryGroup.eqOn_ballMap_ball_iff]
  refine ⟨fun H w hw ↦ ?_, fun H ↦ RiemannianIsometry.ext fun x ↦ ext ?_⟩
  · have h := congrArg coe (DFunLike.congr_fun H (mk w (mem_ball_zero_iff.1 hw)))
    simpa using h
  · simpa using H (mem_ball_zero_iff.2 x.norm_coe_lt_one)

/-- A map of the ball to itself, read in `𝔼`; its value off the ball is not used. -/
private def extend (f : 𝔹 → 𝔹) (y : 𝔼) : 𝔼 :=
  f ((chartAt 𝔼 (0 : 𝔹)).symm y)

omit [DecidableEq q] in
private theorem extend_coe (f : 𝔹 → 𝔹) (x : 𝔹) : extend f (x : 𝔼) = f x := by
  rw [extend, chartAt_symm_coe]

omit [DecidableEq q] in
private theorem differentiableAt_extend {f : 𝔹 → 𝔹} {x : 𝔹}
    (hf : MDifferentiableAt 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) f x) : DifferentiableAt ℂ (extend f) x := by
  have hsymm : MDifferentiableAt 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) (chartAt 𝔼 (0 : 𝔹)).symm (x : 𝔼) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas 𝔼 (0 : 𝔹))
      (by rw [chartAt_target]; exact mem_ball_zero_iff.2 x.norm_coe_lt_one)
  rw [← chartAt_symm_coe 0 x] at hf
  exact (((contMDiff_coe (𝕜 := ℂ) (n := 1) _).mdifferentiableAt one_ne_zero).comp _
    (hf.comp _ hsymm)).differentiableAt

omit [DecidableEq q] in
/-- The inverse of a holomorphic isometry is holomorphic. -/
private theorem mdifferentiable_symm {Φ : Isom 𝓘(ℝ, 𝔼) 𝔹}
    (hΦ : MDifferentiable 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) Φ) : MDifferentiable 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) Φ.symm := by
  rw [RiemannianIsometry.coe_symm]
  exact isPseudoholomorphic_ofComplexManifold_iff.1
    ((isPseudoholomorphic_ofComplexManifold_iff.2 hΦ).diffeomorph_symm (Φ := Φ.toDiffeomorph)
      (by simp))

/-- **The holomorphic isometries of the ball are the maps of the elements of `U(1, q)`.** Together
with `TauCeti.ComplexUnitBall.unitaryToIsom_eq_unitaryToIsom_iff` this identifies the group of
holomorphic isometries of the complex hyperbolic metric with `PU(1, q)`. -/
theorem exists_unitaryToIsom_eq_iff (Φ : Isom 𝓘(ℝ, 𝔼) 𝔹) :
    (∃ g : Matrix.indefiniteUnitaryGroup (Fin 1) q ℂ, unitaryToIsom g = Φ) ↔
      MDifferentiable 𝓘(ℂ, 𝔼) 𝓘(ℂ, 𝔼) Φ := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [show ⇑(unitaryToIsom g) = (g • · : 𝔹 → 𝔹) from funext (unitaryToIsom_apply g)]
    exact (contMDiff_const_smul (n := 1) g).mdifferentiable one_ne_zero
  · intro hΦ
    have hlift {y : 𝔼} (hy : y ∈ Metric.ball (0 : 𝔼) 1) : ∃ z : 𝔹, (z : 𝔼) = y :=
      ⟨mk y (mem_ball_zero_iff.1 hy), coe_mk _ _⟩
    have hmaps (f : 𝔹 → 𝔹) : Set.MapsTo (extend f) (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun y _ ↦ mem_ball_zero_iff.2 (norm_coe_lt_one _)
    obtain ⟨g, hg⟩ := Matrix.indefiniteUnitaryGroup.exists_eqOn_ballMap_of_invOn
      (f := extend Φ) (f' := extend Φ.symm)
      (fun y hy ↦ by
        obtain ⟨z, rfl⟩ := hlift hy
        exact (differentiableAt_extend (hΦ z)).differentiableWithinAt)
      (fun y hy ↦ by
        obtain ⟨z, rfl⟩ := hlift hy
        exact (differentiableAt_extend (mdifferentiable_symm hΦ z)).differentiableWithinAt)
      (hmaps _) (hmaps _)
      ⟨fun y hy ↦ by
        obtain ⟨z, rfl⟩ := hlift hy
        rw [extend_coe, extend_coe, Φ.symm_apply_apply], fun y hy ↦ by
        obtain ⟨z, rfl⟩ := hlift hy
        rw [extend_coe, extend_coe, Φ.apply_symm_apply]⟩
    refine ⟨g, RiemannianIsometry.ext fun x ↦ ext ?_⟩
    rw [unitaryToIsom_apply, coe_smul, ← extend_coe Φ x]
    exact (hg (mem_ball_zero_iff.2 x.norm_coe_lt_one)).symm

end Holomorphic

end TauCeti.ComplexUnitBall
