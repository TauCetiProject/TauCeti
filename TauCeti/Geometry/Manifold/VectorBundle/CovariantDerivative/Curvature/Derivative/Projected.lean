/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Projected
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.Normed.Group.FiniteSum
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The covariant derivative of the curvature of the projected connection

Let `∇` be a smooth connection on a vector bundle `V` with curvature `R`, let `∇ᵀ` be a connection
on the tangent bundle, and let `P` be a smooth field of projections, `P² = P`. The projected
connection `∇ᴾ = ∇ + (∇P)(1 - 2P)` (`CovariantDerivative.projected`) is the direct sum of the
connections induced on the image and on the kernel of `P`, and its curvature `Rᴾ` is given by the
Gauss equation `Rᴾ(u, v) = P R(u, v) P + (1 - P) R(u, v) (1 - P) + [A_u, A_v]`, where `A = ∇P`
(`CovariantDerivative.curvatureTensor_projected`). This file computes the covariant derivative
`∇ᴾRᴾ` of that curvature (`CovariantDerivative.derivCurvatureTensor`) and bounds it.

**The formula.** Write `D(w, u) = (∇_w A)(u)` for the second covariant derivative of `P`, taken
with the connection induced on `Hom(TM, End V)`. For `a` in the image of `P`,

`(∇ᴾ_w Rᴾ)(u, v) a = P ((∇_w R)(u, v) a) + A_w ((1 - P) R(u, v) a) + P (R(u, v) (A_w a)) +`
`  P (D(w, u) (A_v a) + A_u (D(w, v) a) - D(w, v) (A_u a) - A_v (D(w, u) a))`

(`CovariantDerivative.derivCurvatureTensor_projected_of_apply_eq_self`), and the formula on the
kernel of `P` is the same one for `1 - P`, which has the same projected connection, `∇(1 - P) = -A`
and `∇∇(1 - P) = -D` (`CovariantDerivative.derivCurvatureTensor_projected_of_apply_eq_zero`). The
first term is the restriction of `∇R`; the terms `A_w (1 - P) R` and `P R A_w` come from
differentiating the diagonal blocks of the Gauss equation, the last from differentiating the
commutator `[A_u, A_v]`. The proof evaluates `∇ᴾRᴾ` on smooth fields and a section `σ` of the image
of `P`, where `∇ᴾ σ = P ∇σ` and `(1 - P) ∇σ = A σ`, and uses that `[A_u, A_v]` commutes with `P`
(`CovariantDerivative.hom_apply_hom_apply_apply_eq_apply_hom_apply_hom_apply`).

**The bounds.** For a field of orthogonal projections, if at `x` the curvature of `∇` satisfies
`|R(u, v) s| ≤ K |u| |v| |s|`, the operator norm of `∇P` is at most `c₁` and
`|D(p, q) b| ≤ c₂ |p| |q| |b|`, then on the image of `P`

`|(∇ᴾ_w Rᴾ)(u, v) a - P ((∇_w R)(u, v) a)| ≤ (2 K c₁ + 4 c₁ c₂) |w| |u| |v| |a|`

(`CovariantDerivative.norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self`), with
`1 - P` in place of `P` on the kernel. Summing over an orthonormal basis `(bᵢ)`, the divergence of
the curvature of `∇ᴾ` is controlled by that of `∇`:

`|∑ᵢ (∇ᴾ_{bᵢ} Rᴾ)(u, bᵢ) a| ≤ |∑ᵢ (∇_{bᵢ} R)(u, bᵢ) a| + n (2 K c₁ + 4 c₁ c₂) |u| |a|`

for `a` in the image or in the kernel of `P`, and on the image it differs from
`P (∑ᵢ (∇_{bᵢ} R)(u, bᵢ) a)` by at most `n (2 K c₁ + 4 c₁ c₂) |u| |a|`
(`CovariantDerivative.norm_sum_derivCurvatureTensor_projected_sub_le_of_apply_eq_self`,
`CovariantDerivative.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_self`,
`CovariantDerivative.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_zero`).

On a symplectic four-manifold, the two components of a solution of the large-parameter
Seiberg–Witten equations solve a coupled Ginzburg–Landau system in the projected connection of the
spinor connection, for the splitting of the positive spinors into the canonical line and its
complement. Taubes's gradient estimate for that system
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`)
needs the divergence of the curvature of `∇ᴾ`, applied to each component, to be `O(r)`, although
`∇Rᴾ` itself is not bounded. Since `|R| = O(r)` while `P` and its derivatives are fixed by the
almost Kähler geometry, the divergence bounds reduce this to the divergence of the curvature of the
spinor connection, which the curvature equation controls
(`CovariantDerivative.IsMetricCompatible.sum_derivCurvatureTensor_eq_two_smul_sum_hom_hom`).

## Main results

* `CovariantDerivative.derivCurvatureTensor_projected_of_apply_eq_self`,
  `CovariantDerivative.derivCurvatureTensor_projected_of_apply_eq_zero`: the covariant derivative
  of the curvature of `∇ᴾ` on the image and on the kernel of `P`.
* `CovariantDerivative.norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self`,
  `CovariantDerivative.norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_zero`: its distance
  from the corresponding block of `∇R`.
* `CovariantDerivative.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_self`,
  `CovariantDerivative.norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_zero`: the
  divergence bounds.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter VII, §3 (the equations of Gauss and Codazzi for subbundles).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section Formula

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ y a, P y (P y a) = P y a)
include hP hPP

omit hPP in
/-- The Leibniz rule for the quadratic term `A_Y A_Z σ` of the Gauss equation, with `A = ∇P` and
`D = ∇∇P`:
`∇_w (A_Y A_Z σ) = (D(w, Y) + A_{∇_w Y}) A_Z σ + A_Y ((D(w, Z) + A_{∇_w Z}) σ + A_Z ∇_w σ)`. -/
private theorem covariantDerivative_hom_apply_hom_apply {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
    (x : M) (w : TangentSpace I x) :
    cov (fun y ↦ cov.hom cov P y (Y y) (cov.hom cov P y (Z y) (σ y))) x w =
      (covT.hom (cov.hom cov) (cov.hom cov P) x w (Y x) + cov.hom cov P x (covT Y x w))
          (cov.hom cov P x (Z x) (σ x)) +
        cov.hom cov P x (Y x)
          ((covT.hom (cov.hom cov) (cov.hom cov P) x w (Z x) + cov.hom cov P x (covT Z x w))
              (σ x) + cov.hom cov P x (Z x) (cov σ x w)) := by
  -- Cache the nested operator norms to bound instance search for the Hom-bundle evaluations.
  let _ : NormedAddCommGroup (F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] F) := inferInstance
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] F)
        (E := fun z ↦ TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (cov.hom cov P y)) :=
    contMDiff_hom cov cov hP
  have hAx := hA.mdifferentiableAt (by simp) (x := x)
  have hB := hA.clm_bundle_apply hY
  have hC := hA.clm_bundle_apply hZ
  rw [covariantDerivative_clm_apply cov cov (hB.mdifferentiableAt (by simp))
      ((hC.clm_bundle_apply hσ).mdifferentiableAt (by simp)),
    covariantDerivative_clm_apply cov cov (hC.mdifferentiableAt (by simp))
      (hσ.mdifferentiableAt (by simp)),
    covariantDerivative_clm_apply covT (cov.hom cov) hAx (hY.mdifferentiableAt (by simp)),
    covariantDerivative_clm_apply covT (cov.hom cov) hAx (hZ.mdifferentiableAt (by simp))]

/-- The covariant derivative for the projected connection of the Gauss section
`Rᴾ(Y, Z) σ = P R(Y, Z) σ + [A_Y, A_Z] σ` of a section `σ` of the image of `P`:
`∇ᴾ_w (Rᴾ(Y, Z) σ) = P ((∇_w P) (R(Y, Z) σ) + P ∇_w (R(Y, Z) σ) + ∇_w (A_Y A_Z σ) -`
`  ∇_w (A_Z A_Y σ))`. -/
private theorem projected_curvatureOperator_projected_of_apply_eq_self
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = σ y) (x : M)
    (w : TangentSpace I x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    cov.projected P ((cov.projected P).curvatureOperator Y Z σ) x w =
      P x (cov.hom cov P x w (cov.curvatureOperator Y Z σ x) +
        P x (cov (cov.curvatureOperator Y Z σ) x w) +
        (cov (fun y ↦ cov.hom cov P y (Y y) (cov.hom cov P y (Z y) (σ y))) x w -
          cov (fun y ↦ cov.hom cov P y (Z y) (cov.hom cov P y (Y y) (σ y))) x w)) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hA := contMDiff_hom cov cov hP
  have hr := cov.contMDiff_curvatureOperator hY hZ hσ
  have hPr := hP.clm_bundle_apply hr
  have hBCσ := (hA.clm_bundle_apply hY).clm_bundle_apply
    ((hA.clm_bundle_apply hZ).clm_bundle_apply hσ)
  have hCBσ := (hA.clm_bundle_apply hZ).clm_bundle_apply
    ((hA.clm_bundle_apply hY).clm_bundle_apply hσ)
  have hd {s : Π y : M, V y} (hs : CMDiff ∞ (T% s)) : MDiffAt (T% s) x :=
    hs.mdifferentiableAt (by simp)
  -- The Gauss equation along the fields: `Rᴾ(Y, Z) σ = P R(Y, Z) σ + [A_Y, A_Z] σ =: g`.
  set g : Π y : M, V y := (fun y ↦ P y (cov.curvatureOperator Y Z σ y)) +
    ((fun y ↦ cov.hom cov P y (Y y) (cov.hom cov P y (Z y) (σ y))) -
      fun y ↦ cov.hom cov P y (Z y) (cov.hom cov P y (Y y) (σ y))) with hgdef
  have hg : (cov.projected P).curvatureOperator Y Z σ = g := funext fun y ↦ by
    rw [hgdef, ← curvatureTensor_apply _ y hY hZ hσ,
      cov.curvatureTensor_projected_of_apply_eq_self hP hPP y (Y y) (Z y) (hPσ y),
      curvatureTensor_apply cov y hY hZ hσ, Pi.add_apply, Pi.sub_apply]
  have hPg (y : M) : P y (g y) = g y := by
    have hPy := hP.mdifferentiableAt (by simp) (x := y)
    simp only [hgdef, Pi.add_apply, Pi.sub_apply, map_add, map_sub, hPP,
      cov.apply_hom_apply_hom_apply_eq_self_of_apply_eq_self hPP hPy _ _ (hPσ y)]
  rw [hg, cov.projected_apply_of_apply_eq_self hPg (hP.mdifferentiableAt (by simp))
      (hd (hPr.add_section (hBCσ.sub_section hCBσ))),
    cov.isCovariantDerivativeOnUniv.add (hd hPr) (hd (hBCσ.sub_section hCBσ)),
    cov.isCovariantDerivativeOnUniv.sub (hd hBCσ) (hd hCBσ), add_apply, sub_apply,
    covariantDerivative_clm_apply cov cov (hP.mdifferentiableAt (by simp)) (hd hr)]

/-- **The covariant derivative of the curvature of the projected connection on the image of
`P`.** For a smooth field of projections `P`, with `A = ∇P`, its second covariant derivative
`D(w, u) = (∇_w (∇P))(u)` and `a` in the image of `P`,

`(∇ᴾ_w Rᴾ)(u, v) a = P ((∇_w R)(u, v) a) + A_w ((1 - P) R(u, v) a) + P (R(u, v) (A_w a)) +`
`  P (D(w, u) (A_v a) + A_u (D(w, v) a) - D(w, v) (A_u a) - A_v (D(w, u) a))`. -/
theorem derivCurvatureTensor_projected_of_apply_eq_self (x : M) (w u v : TangentSpace I x)
    {a : V x} (ha : P x a = a) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).derivCurvatureTensor covT x w u v a =
      P x (cov.derivCurvatureTensor covT x w u v a) +
        cov.hom cov P x w (cov.curvatureTensor x u v a - P x (cov.curvatureTensor x u v a)) +
        P x (cov.curvatureTensor x u v (cov.hom cov P x w a)) +
        P x (covT.hom (cov.hom cov) (cov.hom cov P) x w u (cov.hom cov P x v a) +
          cov.hom cov P x u (covT.hom (cov.hom cov) (cov.hom cov P) x w v a) -
          covT.hom (cov.hom cov) (cov.hom cov P) x w v (cov.hom cov P x u a) -
          cov.hom cov P x v (covT.hom (cov.hom cov) (cov.hom cov P) x w u a)) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I F ∞ a
  -- Replace `τ` by the section `σ = P τ` of the image of `P`, with the same value at `x`.
  have hσ : CMDiff ∞ (T% fun y ↦ P y (τ y)) := hP.clm_bundle_apply hτ
  have hPσ (y : M) : P y (P y (τ y)) = P y (τ y) := hPP y (τ y)
  rw [← ha]
  have hPx := hP.mdifferentiableAt (by simp) (x := x)
  have hσx := hσ.mdifferentiableAt (by simp) (x := x)
  rw [(cov.projected P).derivCurvatureTensor_apply covT x w hY hZ hσ,
    cov.derivCurvatureTensor_apply covT x w hY hZ hσ,
    projected_curvatureOperator_projected_of_apply_eq_self cov hP hPP hY hZ hσ hPσ,
    covariantDerivative_hom_apply_hom_apply cov covT hP hY hZ hσ,
    covariantDerivative_hom_apply_hom_apply cov covT hP hZ hY hσ,
    ← curvatureTensor_apply cov x hY hZ hσ,
    cov.projected_apply_of_apply_eq_self hPσ hPx hσx,
    cov.curvatureTensor_projected_of_apply_eq_self hP hPP x _ _ (hPσ x),
    cov.curvatureTensor_projected_of_apply_eq_self hP hPP x _ _ (hPσ x),
    cov.curvatureTensor_projected_of_apply_eq_self hP hPP x _ _ (hPP x _),
    cov.hom_apply_hom_apply_apply_eq_apply_hom_apply_hom_apply hPP hPx (Y x) (Z x),
    cov.hom_apply_hom_apply_apply_eq_apply_hom_apply_hom_apply hPP hPx (Z x) (Y x)]
  -- `∇_w σ = (∇_w P) σ + P (∇_w σ)`, and `P (∇_w P) = (∇_w P)(1 - P)`.
  have hq : P x (cov (fun y ↦ P y (τ y)) x w) =
      cov (fun y ↦ P y (τ y)) x w - cov.hom cov P x w (P x (τ x)) := by
    have h := covariantDerivative_clm_apply cov cov hPx hσx w
    rw [show (fun y ↦ P y (P y (τ y))) = fun y ↦ P y (τ y) from funext hPσ] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact h.symm
  have hPA (b : V x) : P x (cov.hom cov P x w b) =
      cov.hom cov P x w b - cov.hom cov P x w (P x b) := by
    rw [cov.hom_apply_apply_eq_sub hPP hPx, sub_sub_cancel]
  simp only [add_apply, map_add, map_sub, hPP, hq, hPA,
    cov.apply_hom_apply_hom_apply_eq_self_of_apply_eq_self hPP hPx _ _ (hPσ x)]
  abel

omit hPP in
/-- The complementary projection `1 - P` has the same projected connection as `P`, hence the same
covariant derivative of curvature. -/
private theorem derivCurvatureTensor_projected_one_sub (x : M) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    haveI := ContMDiffCovariantDerivative.projected cov (P := 1 - P)
      (TauCeti.contMDiff_id_endomorphism.sub_section hP)
    (cov.projected (1 - P)).derivCurvatureTensor covT x =
      (cov.projected P).derivCurvatureTensor covT x := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have := ContMDiffCovariantDerivative.projected cov (P := 1 - P)
    (TauCeti.contMDiff_id_endomorphism.sub_section hP)
  exact derivCurvatureTensor_congr _ covT (fun σ _ y ↦ by rw [projected_one_sub]) x

/-- **The covariant derivative of the curvature of the projected connection on the kernel of
`P`.** For a smooth field of projections `P`, with `A = ∇P`, its second covariant derivative
`D(w, u) = (∇_w (∇P))(u)` and `a` in the kernel of `P`,

`(∇ᴾ_w Rᴾ)(u, v) a = (1 - P) ((∇_w R)(u, v) a) - A_w (P R(u, v) a) - (1 - P) (R(u, v) (A_w a)) +`
`  (1 - P) (D(w, u) (A_v a) + A_u (D(w, v) a) - D(w, v) (A_u a) - A_v (D(w, u) a))`. -/
theorem derivCurvatureTensor_projected_of_apply_eq_zero (x : M) (w u v : TangentSpace I x)
    {a : V x} (ha : P x a = 0) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).derivCurvatureTensor covT x w u v a =
      cov.derivCurvatureTensor covT x w u v a - P x (cov.derivCurvatureTensor covT x w u v a) -
        cov.hom cov P x w (P x (cov.curvatureTensor x u v a)) -
        (cov.curvatureTensor x u v (cov.hom cov P x w a) -
          P x (cov.curvatureTensor x u v (cov.hom cov P x w a))) +
        ((covT.hom (cov.hom cov) (cov.hom cov P) x w u (cov.hom cov P x v a) +
          cov.hom cov P x u (covT.hom (cov.hom cov) (cov.hom cov P) x w v a) -
          covT.hom (cov.hom cov) (cov.hom cov P) x w v (cov.hom cov P x u a) -
          cov.hom cov P x v (covT.hom (cov.hom cov) (cov.hom cov P) x w u a)) -
        P x (covT.hom (cov.hom cov) (cov.hom cov P) x w u (cov.hom cov P x v a) +
          cov.hom cov P x u (covT.hom (cov.hom cov) (cov.hom cov P) x w v a) -
          covT.hom (cov.hom cov) (cov.hom cov P) x w v (cov.hom cov P x u a) -
          cov.hom cov P x v (covT.hom (cov.hom cov) (cov.hom cov P) x w u a))) := by
  -- Apply the formula on the image to the complementary projection `1 - P`, for which
  -- `∇(1 - P) = -∇P` and `∇∇(1 - P) = -∇∇P`.
  have hP' := TauCeti.contMDiff_id_endomorphism.sub_section hP
  have := ContMDiffCovariantDerivative.projected cov hP
  have := ContMDiffCovariantDerivative.projected cov (P := 1 - P) hP'
  have h := cov.derivCurvatureTensor_projected_of_apply_eq_self covT (P := 1 - P) hP'
    (fun y b ↦ by simp [hPP]) x w u v (a := a) (by simp [ha])
  rw [hom_hom_one_sub, hom_one_sub, derivCurvatureTensor_projected_one_sub cov covT hP x] at h
  refine h.trans ?_
  simp only [neg_apply, map_neg, neg_neg, Pi.sub_apply, Pi.one_apply, sub_apply,
    one_apply_eq_self, map_sub, sub_sub_cancel]
  abel

end Formula

section Bound

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {P : Π x : M, V x →L[ℝ] V x}

omit [T2Space M] [cov.ContMDiffCovariantDerivative ∞] in
/-- The terms of the covariant derivative of the curvature of the projected connection that
involve the second covariant derivative `D` of `P`:
`|D(w, u) (A_v a) + A_u (D(w, v) a) - D(w, v) (A_u a) - A_v (D(w, u) a)| ≤ 4 c₁ c₂ |w| |u| |v| |a|`
when `|A| ≤ c₁` and `|D(p, q) b| ≤ c₂ |p| |q| |b|`. -/
private theorem norm_hom_hom_add_sub_sub_le {x : M} {c₁ c₂ : ℝ}
    (hP₁ : ‖cov.hom cov P x‖ ≤ c₁)
    (hP₂ : ∀ p q b, ‖covT.hom (cov.hom cov) (cov.hom cov P) x p q b‖ ≤ c₂ * ‖p‖ * ‖q‖ * ‖b‖)
    (w u v : TangentSpace I x) (a : V x) :
    ‖covT.hom (cov.hom cov) (cov.hom cov P) x w u (cov.hom cov P x v a) +
        cov.hom cov P x u (covT.hom (cov.hom cov) (cov.hom cov P) x w v a) -
        covT.hom (cov.hom cov) (cov.hom cov P) x w v (cov.hom cov P x u a) -
        cov.hom cov P x v (covT.hom (cov.hom cov) (cov.hom cov P) x w u a)‖ ≤
      4 * c₁ * c₂ * ‖w‖ * ‖u‖ * ‖v‖ * ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  set A := cov.hom cov P x
  set D := covT.hom (cov.hom cov) (cov.hom cov P) x
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hA (p : TangentSpace I x) (b : V x) : ‖A p b‖ ≤ c₁ * ‖p‖ * ‖b‖ :=
    A.le_of_opNorm₂_le_of_le hP₁ le_rfl le_rfl
  -- The bound on `D` at the nonzero vector `a` forces `c₂ |p| |q| ≥ 0`.
  have hc₂ (p q : TangentSpace I x) : 0 ≤ c₂ * ‖p‖ * ‖q‖ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hP₂ p q a)) (norm_pos_iff.2 ha)
  have hDA (p q r : TangentSpace I x) :
      ‖D p q (A r a)‖ ≤ c₁ * c₂ * ‖p‖ * ‖q‖ * ‖r‖ * ‖a‖ := by
    calc ‖D p q (A r a)‖ ≤ c₂ * ‖p‖ * ‖q‖ * ‖A r a‖ := hP₂ p q _
      _ ≤ c₂ * ‖p‖ * ‖q‖ * (c₁ * ‖r‖ * ‖a‖) := mul_le_mul_of_nonneg_left (hA r a) (hc₂ p q)
      _ = c₁ * c₂ * ‖p‖ * ‖q‖ * ‖r‖ * ‖a‖ := by ring
  have hAD (p q r : TangentSpace I x) :
      ‖A r (D p q a)‖ ≤ c₁ * c₂ * ‖p‖ * ‖q‖ * ‖r‖ * ‖a‖ := by
    calc ‖A r (D p q a)‖ ≤ c₁ * ‖r‖ * ‖D p q a‖ := hA r _
      _ ≤ c₁ * ‖r‖ * (c₂ * ‖p‖ * ‖q‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left (hP₂ p q a) (mul_nonneg hc₁ (norm_nonneg r))
      _ = c₁ * c₂ * ‖p‖ * ‖q‖ * ‖r‖ * ‖a‖ := by ring
  calc _ ≤ ‖D w u (A v a)‖ + ‖A u (D w v a)‖ + ‖D w v (A u a)‖ + ‖A v (D w u a)‖ := by
        grw [norm_sub_le, norm_sub_le, norm_add_le]
    _ ≤ c₁ * c₂ * ‖w‖ * ‖u‖ * ‖v‖ * ‖a‖ + c₁ * c₂ * ‖w‖ * ‖v‖ * ‖u‖ * ‖a‖ +
        c₁ * c₂ * ‖w‖ * ‖v‖ * ‖u‖ * ‖a‖ + c₁ * c₂ * ‖w‖ * ‖u‖ * ‖v‖ * ‖a‖ := by
      gcongr
      exacts [hDA w u v, hAD w v u, hDA w v u, hAD w u v]
    _ = 4 * c₁ * c₂ * ‖w‖ * ‖u‖ * ‖v‖ * ‖a‖ := by ring

variable (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ y a, P y (P y a) = P y a) {x : M}
  (hPadj : ∀ a b, inner ℝ (P x a) b = inner ℝ a (P x b)) {K c₁ c₂ : ℝ}
  (hR : ∀ u v s, ‖cov.curvatureTensor x u v s‖ ≤ K * ‖u‖ * ‖v‖ * ‖s‖)
  (hP₁ : ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ p q b, ‖covT.hom (cov.hom cov) (cov.hom cov P) x p q b‖ ≤ c₂ * ‖p‖ * ‖q‖ * ‖b‖)
include hP hPP hPadj hR hP₁ hP₂

/-- **The derivative of the curvature of the projected connection on the image of `P`.** Let `P`
be a smooth field of projections, self-adjoint at `x`. If at `x` the curvature of `∇` satisfies
`|R(u, v) s| ≤ K |u| |v| |s|`, the operator norm of `∇P` is at most `c₁` and its second covariant
derivative satisfies `|D(p, q) b| ≤ c₂ |p| |q| |b|`, then for `a` in the image of `P`,

`|(∇ᴾ_w Rᴾ)(u, v) a - P ((∇_w R)(u, v) a)| ≤ (2 K c₁ + 4 c₁ c₂) |w| |u| |v| |a|`. -/
theorem norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self (w u v : TangentSpace I x)
    {a : V x} (ha : P x a = a) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).derivCurvatureTensor covT x w u v a -
        P x (cov.derivCurvatureTensor covT x w u v a)‖ ≤
      (2 * K * c₁ + 4 * c₁ * c₂) * ‖w‖ * ‖u‖ * ‖v‖ * ‖a‖ := by
  have := ContMDiffCovariantDerivative.projected cov hP
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hPs := ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x) hPadj
  have hPn (b : V x) : ‖P x b‖ ≤ ‖b‖ := hPs.norm_apply_le b
  have hPn' (b : V x) : ‖b - P x b‖ ≤ ‖b‖ := hPs.norm_sub_apply_le b
  rw [cov.derivCurvatureTensor_projected_of_apply_eq_self covT hP hPP x w u v ha]
  set R := cov.curvatureTensor x u v
  set A := cov.hom cov P x
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have ht : 0 ≤ K * ‖u‖ * ‖v‖ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hR u v a)) (norm_pos_iff.2 ha0)
  have hA (p : TangentSpace I x) (b : V x) : ‖A p b‖ ≤ c₁ * ‖p‖ * ‖b‖ :=
    A.le_of_opNorm₂_le_of_le hP₁ le_rfl le_rfl
  have h₁ : ‖A w (R a - P x (R a))‖ ≤ c₁ * ‖w‖ * (K * ‖u‖ * ‖v‖ * ‖a‖) :=
    (hA w _).trans (mul_le_mul_of_nonneg_left ((hPn' _).trans (hR u v a))
      (mul_nonneg hc₁ (norm_nonneg w)))
  have h₂ : ‖P x (R (A w a))‖ ≤ K * ‖u‖ * ‖v‖ * (c₁ * ‖w‖ * ‖a‖) :=
    (hPn _).trans ((hR u v _).trans (mul_le_mul_of_nonneg_left (hA w a) ht))
  have h₃ := (hPn _).trans (norm_hom_hom_add_sub_sub_le cov covT hP₁ hP₂ w u v a)
  calc _ = ‖A w (R a - P x (R a)) + P x (R (A w a)) +
        P x (covT.hom (cov.hom cov) (cov.hom cov P) x w u (A v a) +
          A u (covT.hom (cov.hom cov) (cov.hom cov P) x w v a) -
          covT.hom (cov.hom cov) (cov.hom cov P) x w v (A u a) -
          A v (covT.hom (cov.hom cov) (cov.hom cov P) x w u a))‖ := by
        congr 1
        abel
    _ ≤ c₁ * ‖w‖ * (K * ‖u‖ * ‖v‖ * ‖a‖) + K * ‖u‖ * ‖v‖ * (c₁ * ‖w‖ * ‖a‖) +
        4 * c₁ * c₂ * ‖w‖ * ‖u‖ * ‖v‖ * ‖a‖ :=
      (norm_add₃_le).trans (add_le_add_three h₁ h₂ h₃)
    _ = (2 * K * c₁ + 4 * c₁ * c₂) * ‖w‖ * ‖u‖ * ‖v‖ * ‖a‖ := by ring

/-- **The derivative of the curvature of the projected connection on the kernel of `P`.** Under
the hypotheses of `CovariantDerivative.norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self`,
for `a` in the kernel of `P`,

`|(∇ᴾ_w Rᴾ)(u, v) a - (1 - P) ((∇_w R)(u, v) a)| ≤ (2 K c₁ + 4 c₁ c₂) |w| |u| |v| |a|`. -/
theorem norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_zero (w u v : TangentSpace I x)
    {a : V x} (ha : P x a = 0) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).derivCurvatureTensor covT x w u v a -
        (cov.derivCurvatureTensor covT x w u v a -
          P x (cov.derivCurvatureTensor covT x w u v a))‖ ≤
      (2 * K * c₁ + 4 * c₁ * c₂) * ‖w‖ * ‖u‖ * ‖v‖ * ‖a‖ := by
  have := ContMDiffCovariantDerivative.projected cov hP
  -- The complementary projection `1 - P` satisfies the hypotheses, with `∇(1 - P) = -∇P` and
  -- `∇∇(1 - P) = -∇∇P`, and has the same projected connection.
  have hP' := TauCeti.contMDiff_id_endomorphism.sub_section hP
  have := ContMDiffCovariantDerivative.projected cov (P := 1 - P) hP'
  have h := norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self cov covT (P := 1 - P)
    (c₁ := c₁) (c₂ := c₂) hP' (fun y b ↦ by simp [hPP])
    (fun a b ↦ by simp [inner_sub_left, inner_sub_right, hPadj]) hR
    (by rw [hom_one_sub]; exact (ContinuousLinearMap.opNorm_neg _).trans_le hP₁)
    (fun p q b ↦ by simpa using hP₂ p q b) w u v (a := a) (by simp [ha])
  rw [derivCurvatureTensor_projected_one_sub cov covT hP x] at h
  simpa using h

/-- **The divergence of the curvature of the projected connection on the image of `P`, compared with
that of `∇`.** Under the hypotheses of
`CovariantDerivative.norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self`, for an
orthonormal basis `(bᵢ)` of `T_x M`, a vector `u` and `a` in the image of `P`,

`|∑ᵢ (∇ᴾ_{bᵢ} Rᴾ)(u, bᵢ) a - P (∑ᵢ (∇_{bᵢ} R)(u, bᵢ) a)| ≤ n (2 K c₁ + 4 c₁ c₂) |u| |a|`,

where `n` is the size of the basis. -/
theorem norm_sum_derivCurvatureTensor_projected_sub_le_of_apply_eq_self {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) {a : V x}
    (ha : P x a = a) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖∑ i, (cov.projected P).derivCurvatureTensor covT x (b i) u (b i) a -
        P x (∑ i, cov.derivCurvatureTensor covT x (b i) u (b i) a)‖ ≤
      Fintype.card ι * (2 * K * c₁ + 4 * c₁ * c₂) * ‖u‖ * ‖a‖ := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have h (i : ι) := norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self cov covT hP hPP
    hPadj hR hP₁ hP₂ (b i) u (b i) ha
  simp only [b.orthonormal.1, mul_one] at h
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ ↦ h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The divergence of the curvature of the projected connection on the image of `P`.** Under
the hypotheses of `CovariantDerivative.norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self`,
for an orthonormal basis `(bᵢ)` of `T_x M`, a vector `u` and `a` in the image of `P`,

`|∑ᵢ (∇ᴾ_{bᵢ} Rᴾ)(u, bᵢ) a| ≤ |∑ᵢ (∇_{bᵢ} R)(u, bᵢ) a| + n (2 K c₁ + 4 c₁ c₂) |u| |a|`,

where `n` is the size of the basis. -/
theorem norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_self {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) {a : V x}
    (ha : P x a = a) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖∑ i, (cov.projected P).derivCurvatureTensor covT x (b i) u (b i) a‖ ≤
      ‖∑ i, cov.derivCurvatureTensor covT x (b i) u (b i) a‖ +
        Fintype.card ι * (2 * K * c₁ + 4 * c₁ * c₂) * ‖u‖ * ‖a‖ := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hPs := ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x) hPadj
  have h (i : ι) := norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self cov covT hP hPP
    hPadj hR hP₁ hP₂ (b i) u (b i) ha
  simp only [b.orthonormal.1, mul_one] at h
  refine (TauCeti.norm_sum_le_norm_sum_add_card_mul (Q := P x)
    (C := (2 * K * c₁ + 4 * c₁ * c₂) * ‖u‖ * ‖a‖) hPs.norm_apply_le fun i _ ↦ h i).trans_eq
    (by rw [Finset.card_univ]; ring)

/-- **The divergence of the curvature of the projected connection on the kernel of `P`.** Under
the hypotheses of `CovariantDerivative.norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_self`,
for an orthonormal basis `(bᵢ)` of `T_x M`, a vector `u` and `a` in the kernel of `P`,

`|∑ᵢ (∇ᴾ_{bᵢ} Rᴾ)(u, bᵢ) a| ≤ |∑ᵢ (∇_{bᵢ} R)(u, bᵢ) a| + n (2 K c₁ + 4 c₁ c₂) |u| |a|`,

where `n` is the size of the basis. -/
theorem norm_sum_derivCurvatureTensor_projected_le_of_apply_eq_zero {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) {a : V x}
    (ha : P x a = 0) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖∑ i, (cov.projected P).derivCurvatureTensor covT x (b i) u (b i) a‖ ≤
      ‖∑ i, cov.derivCurvatureTensor covT x (b i) u (b i) a‖ +
        Fintype.card ι * (2 * K * c₁ + 4 * c₁ * c₂) * ‖u‖ * ‖a‖ := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have hPs := ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x) hPadj
  have h (i : ι) := norm_derivCurvatureTensor_projected_sub_le_of_apply_eq_zero cov covT hP hPP
    hPadj hR hP₁ hP₂ (b i) u (b i) ha
  simp only [b.orthonormal.1, mul_one] at h
  refine (TauCeti.norm_sum_le_norm_sum_add_card_mul (Q := 1 - P x)
    (C := (2 * K * c₁ + 4 * c₁ * c₂) * ‖u‖ * ‖a‖) (fun y ↦ by simpa using hPs.norm_sub_apply_le y)
    (fun i _ ↦ by simpa using h i)).trans_eq (by rw [Finset.card_univ]; ring)

end Bound

end CovariantDerivative
