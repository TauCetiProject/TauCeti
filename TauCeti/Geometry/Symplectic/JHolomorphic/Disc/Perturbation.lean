/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Antilipschitz
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.Floer.Graph.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Fibrewise
import TauCeti.Topology.MetricSpace.HausdorffDimension
import TauCeti.Topology.MetricSpace.ImageCoverage

/-!
# Perturbing a pseudoholomorphic disc through pseudoholomorphic discs

Let `J : V → (V →L[ℝ] V)` be an almost complex structure of class `C³` on a finite-dimensional real
normed space `V`, and let `u : ℂ → V` be a `J`-holomorphic disc near `a`, that is a solution of
`∂ₛu + J(u) ∂ₜu = 0`. The disc may be critical at `a`, and even constant. This file embeds `u` in a
family `u_v` of `J`-holomorphic discs on a common disc about `a`, parametrized by the vectors `v` of
a neighbourhood of `0` in `V`, with

* `u_0 = u`, the same centre `u_v(a) = u(a)`, and the prescribed first jet `∂ₛu_v(a) = ∂ₛu(a) + v`;
* `(v, z) ↦ u_v(z)` of class `C¹`;
* `‖u_v(z) - u_{v'}(z)‖ ≥ c |z - a| ‖v - v'‖` for some `c > 0`, so that for every `z ≠ a` the point
  `u_v(z)` moves in all directions of `V` as `v` varies;
* `‖∂ₛu_v(z) - ∂ₛu_{v'}(z)‖ ≥ c ‖v - v'‖`, so that the first derivatives move at a definite rate too

(`TauCeti.exists_isCauchyRiemannPerturbation`); the predicate `TauCeti.IsCauchyRiemannPerturbation`
records these properties of a family. By the last two properties the family is large enough for
transversality arguments away from the centre, and for removing critical points by a dimension
count. In particular every critical `J`-holomorphic disc is a `C¹` limit of `J`-holomorphic discs
immersed at the centre. For `z ≠ a` the map `v ↦ u_v(z)` is a submersion
(`TauCeti.IsCauchyRiemannPerturbation.surjective_fderiv`), if `dim V > 2` the disc `u_v` is immersed
for a dense set of parameters `v`
(`TauCeti.IsCauchyRiemannPerturbation.exists_mem_forall_fderiv_ne_zero`), and if `du(a) = 0` some
disc `u_v` with `v` small passes through `u(a)` a second time near `a`
(`TauCeti.IsCauchyRiemannPerturbation.exists_apply_eq_center`).

## Proof

The discs with a prescribed centre and first jet constructed in
`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence` are perturbations of complex lines, not of
`u`. Let `a = 0`. To perturb `u` itself, use Gromov's graph construction. Let `A : ℂⁿ → V` be a
real-linear isomorphism with `A (i w) = J(u(0)) (A w)`, and put `P (z, w) = u(z) + A w`. There is a
unique structure `J'` on `ℂ × ℂⁿ` for which the projection to `ℂ` and the map `P` are both
holomorphic:
`J'(z, w) (ζ, η) = (i ζ, A⁻¹ (J(P(z, w)) (Du(z) ζ + A η) - Du(z) (i ζ)))`. This is Gromov's
structure `TauCeti.Floer.graphStructure` on the Euclidean product `WithLp 2 (ℂ × ℂⁿ)`, for the
fibre structure `A⁻¹ J(P) A` and the one-form `-A⁻¹ Du`. As `u` is
`J`-holomorphic, the complex line `z ↦ (z, 0)` is `J'`-holomorphic, and `P` carries it to `u`. The
discs of `J'` through the origin include this line
(`TauCeti.exists_pos_forall_pseudoholomorphicDisc_eq_smul`), and `P` carries the discs with the
nearby first jets `(1, A⁻¹ v)` to the required family.

The discs of `J'` with first jets `ξ` and `ξ'` differ by `z (ξ - ξ')` up to a small multiple of
`|z| ‖ξ - ξ'‖`, and their derivatives by `ξ - ξ'` up to a small multiple of `‖ξ - ξ'‖`. Since
`A⁻¹ ∘ u` may be taken to be `1`-Lipschitz, with Lipschitz derivative, both lower bounds survive the
application of `P`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347
  (the graph construction, 1.4.C).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public section

noncomputable section

open Complex Metric Module Set Function Filter
open scoped Topology

namespace TauCeti

section Graph

variable {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup V]
  [NormedSpace ℝ V] (J : V → V →L[ℝ] V) (u : ℂ → V) (A : G ≃L[ℝ] V)

/-- The map `P (z, w) = u z + A w`. -/
private def graphMap (q : WithLp 2 (ℂ × G)) : V := u q.fst + A q.snd

/-- The derivative `(ζ, η) ↦ Du(z) ζ + A η` of `graphMap u A` at `(z, w)`. -/
private def graphDeriv (q : WithLp 2 (ℂ × G)) : WithLp 2 (ℂ × G) →L[ℝ] V :=
  fderiv ℝ u q.fst ∘L WithLp.fstL 2 ℝ ℂ G + (A : G →L[ℝ] V) ∘L WithLp.sndL 2 ℝ ℂ G

/-- The structure `A⁻¹ J(P(z, w)) A` on the fibre `G` at `(z, w)`. -/
private def graphFibre (x : ℂ × G) : G →L[ℝ] G :=
  (A.symm : V →L[ℝ] G) ∘L J (u x.1 + A x.2) ∘L (A : G →L[ℝ] V)

/-- The one-form `-A⁻¹ Du(z)` at `(z, w)`. With the fibre structure `graphFibre J u A` it defines
Gromov's structure `TauCeti.Floer.graphStructure`, for which the projection to `ℂ` and
`graphMap u A` are holomorphic. -/
private def graphForm (x : ℂ × G) : ℂ →L[ℝ] G := -((A.symm : V →L[ℝ] G) ∘L fderiv ℝ u x.1)

variable {J u A}

private theorem graphDeriv_apply (q p : WithLp 2 (ℂ × G)) :
    graphDeriv u A q p = fderiv ℝ u q.fst p.fst + A p.snd := by
  simp [graphDeriv]

/-- The map `graphMap u A` is holomorphic for Gromov's structure and `J`. -/
private theorem graphDeriv_graphStructure (q p : WithLp 2 (ℂ × G)) :
    graphDeriv u A q (Floer.graphStructure (graphFibre J u A) (graphForm u A) q p) =
      J (graphMap u A q) (graphDeriv u A q p) := by
  simp [graphDeriv_apply, graphFibre, graphForm, graphMap, add_comm]

/-- Where `u` is `J`-holomorphic, the horizontal line through `(z, 0)` is a complex line for
Gromov's structure. -/
private theorem graphStructure_toLp_fst {z : ℂ} (h : ∀ v, J (u z) (J (u z) v) = -v)
    (hCR : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) (ζ : ℂ) :
    Floer.graphStructure (graphFibre J u A) (graphForm u A) (WithLp.toLp 2 (z, 0))
      (WithLp.toLp 2 (ζ, 0)) = I • WithLp.toLp 2 (ζ, 0) := by
  have hu : fderiv ℝ u z (I * ζ) = J (u z) (fderiv ℝ u z ζ) :=
    (LinearMap.forall_apply_I_mul_eq_iff (fderiv ℝ u z : ℂ →ₗ[ℝ] V)
      (A := (J (u z) : V →ₗ[ℝ] V)) h).2 hCR ζ
  rw [WithLp.ext_iff, Prod.ext_iff]
  simp [graphFibre, graphForm, hu]

private theorem graphStructure_zero (hCR : fderiv ℝ u 0 1 + J (u 0) (fderiv ℝ u 0 I) = 0)
    (hA : ∀ w, A (I • w) = J (u 0) (A w)) (p : WithLp 2 (ℂ × G)) :
    Floer.graphStructure (graphFibre J u A) (graphForm u A) 0 p = I • p := by
  -- The frame `A` transports `i² = -1` to `J (u 0)`.
  have h (v : V) : J (u 0) (J (u 0) v) = -v := by
    obtain ⟨w, rfl⟩ := A.surjective v
    rw [← hA, ← hA, I_smul_I_smul, map_neg]
  have hu : fderiv ℝ u 0 (I * p.fst) = J (u 0) (fderiv ℝ u 0 p.fst) :=
    (LinearMap.forall_apply_I_mul_eq_iff (fderiv ℝ u 0 : ℂ →ₗ[ℝ] V)
      (A := (J (u 0) : V →ₗ[ℝ] V)) h).2 hCR p.fst
  rw [WithLp.ext_iff, Prod.ext_iff]
  simp [graphFibre, graphForm, hu, ← hA]

private theorem hasFDerivAt_graphMap {q : WithLp 2 (ℂ × G)} (hu : DifferentiableAt ℝ u q.fst) :
    HasFDerivAt (graphMap u A) (graphDeriv u A q) q :=
  (hu.hasFDerivAt.comp q (WithLp.fstL 2 ℝ ℂ G).hasFDerivAt).add
    (A.hasFDerivAt.comp q (WithLp.sndL 2 ℝ ℂ G).hasFDerivAt)

private theorem contDiffAt_graphStructure (hu : ContDiffAt ℝ 4 u 0) (hJ : ContDiffAt ℝ 3 J (u 0)) :
    ContDiffAt ℝ 3 (Floer.graphStructure (graphFibre J u A) (graphForm u A)) 0 := by
  have hdu : ContDiffAt ℝ 3 (fun x : ℂ × G ↦ fderiv ℝ u x.1) 0 :=
    ContDiffAt.comp (0 : ℂ × G) (hu.fderiv_right (m := 3) (by norm_num)) contDiffAt_fst
  have hP : ContDiffAt ℝ 3 (fun x : ℂ × G ↦ u x.1 + A x.2) 0 :=
    (ContDiffAt.comp (0 : ℂ × G) (hu.of_le (m := 3) (by norm_num)) contDiffAt_fst).add
      (A.contDiff.contDiffAt.comp (0 : ℂ × G) contDiffAt_snd)
  have hK : ContDiffAt ℝ 3 (graphFibre J u A) 0 :=
    contDiffAt_const.clm_comp ((ContDiffAt.comp (0 : ℂ × G) (by simpa using hJ) hP).clm_comp
      contDiffAt_const)
  have hX : ContDiffAt ℝ 3 (graphForm u A) 0 := (contDiffAt_const.clm_comp hdu).neg
  -- Both data are `C³` near the origin, hence so is Gromov's structure.
  let S : Set (ℂ × G) :=
    {x | ContDiffAt ℝ 3 (graphFibre J u A) x ∧ ContDiffAt ℝ 3 (graphForm u A) x}
  have hS : S ∈ 𝓝 0 := (hK.eventually (by simp)).and (hX.eventually (by simp))
  exact (Floer.contDiffOn_graphStructure (W := S) (fun x hx ↦ hx.1.contDiffWithinAt)
    (fun x hx ↦ hx.2.contDiffWithinAt)).contDiffAt
    ((WithLp.prod_continuous_ofLp 2 ℂ G).continuousAt.preimage_mem_nhds (by simpa using hS))

/-- The derivative of `z ↦ graphMap u A (W (2 z))`, applied to a vector. -/
private theorem fderiv_graphMap_comp_apply {W : ℂ → WithLp 2 (ℂ × G)} {z : ℂ}
    (hW : DifferentiableAt ℝ W (2 * z)) (hu : DifferentiableAt ℝ u (W (2 * z)).fst) (v : ℂ) :
    fderiv ℝ (fun z ↦ graphMap u A (W (2 * z))) z v =
      (2 : ℝ) • graphDeriv u A (W (2 * z)) (fderiv ℝ W (2 * z) v) := by
  have h := fderiv_comp_smul_apply (𝕜 := ℝ) (graphMap u A ∘ W) (2 : ℝ) z v
  simp only [real_smul, ofReal_ofNat] at h
  rw [← map_smul, ← map_smul, real_smul, ofReal_ofNat]
  exact h.trans congr($(((hasFDerivAt_graphMap hu).comp _ hW.hasFDerivAt).fderiv) (2 * v))

/-- The map `graphMap u A` carries discs holomorphic for Gromov's structure to `J`-holomorphic
ones. -/
private theorem cauchyRiemann_graphMap_comp {W : ℂ → WithLp 2 (ℂ × G)} {z : ℂ}
    (hW : DifferentiableAt ℝ W (2 * z)) (hu : DifferentiableAt ℝ u (W (2 * z)).fst)
    (hCR : fderiv ℝ W (2 * z) 1 + Floer.graphStructure (graphFibre J u A) (graphForm u A)
      (W (2 * z)) (fderiv ℝ W (2 * z) I) = 0) :
    fderiv ℝ (fun z ↦ graphMap u A (W (2 * z))) z 1 +
      J (graphMap u A (W (2 * z)))
        (fderiv ℝ (fun z ↦ graphMap u A (W (2 * z))) z I) = 0 := by
  have h := congr(graphDeriv u A (W (2 * z)) $hCR)
  rw [map_add, graphDeriv_graphStructure, map_zero] at h
  rw [fderiv_graphMap_comp_apply hW hu, fderiv_graphMap_comp_apply hW hu, map_smul, ← smul_add]
  exact (congrArg _ h).trans (smul_zero _)

/-- If two points of `ℂ × G` differ by `s (0, δ)` up to `‖s‖ ‖δ‖ / 8`, and `A⁻¹ ∘ u` is
`1`-Lipschitz, their images under `graphMap u A` are at distance at least
`3 ‖s‖ ‖δ‖ / (4 ‖A⁻¹‖)`. -/
private theorem le_norm_graphMap_sub {q q' : WithLp 2 (ℂ × G)} {s : ℂ} {δ : G}
    (hu : ‖A.symm (u q.fst) - A.symm (u q'.fst)‖ ≤ ‖q.fst - q'.fst‖)
    (h : ‖q - q' - s • WithLp.toLp 2 ((0 : ℂ), δ)‖ ≤ 8⁻¹ * ‖δ‖ * ‖s‖) :
    3 / 4 * ‖δ‖ * ‖s‖ ≤ ‖(A.symm : V →L[ℝ] G)‖ * ‖graphMap u A q - graphMap u A q'‖ := by
  have h₁ : ‖q.fst - q'.fst‖ ≤ 8⁻¹ * ‖δ‖ * ‖s‖ := by simpa using (WithLp.norm_fst_le ..).trans h
  have h₂ : ‖q.snd - q'.snd - s • δ‖ ≤ 8⁻¹ * ‖δ‖ * ‖s‖ := by
    simpa using (WithLp.norm_snd_le ..).trans h
  have h₃ : s • δ = A.symm (graphMap u A q - graphMap u A q') -
      (A.symm (u q.fst) - A.symm (u q'.fst)) - (q.snd - q'.snd - s • δ) := by
    simp only [graphMap, map_sub, map_add, A.symm_apply_apply]
    abel
  have h₄ := (A.symm : V →L[ℝ] G).le_opNorm (graphMap u A q - graphMap u A q')
  have h₅ : ‖s‖ * ‖δ‖ ≤ ‖A.symm (graphMap u A q - graphMap u A q')‖ +
      ‖A.symm (u q.fst) - A.symm (u q'.fst)‖ + ‖q.snd - q'.snd - s • δ‖ := by
    rw [← norm_smul]
    exact (congrArg norm h₃).trans_le
      ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
  simp only [ContinuousLinearEquiv.coe_coe] at h₄
  linarith

/-- If two vectors `p`, `p'` of `ℂ × G` differ by `(0, δ)` up to `‖δ‖ / 8`, while `A⁻¹ Du` has norm
at most `1` at the first point and varies by at most `‖δ‖ / 8` on `p'`, their images under the
derivatives of `graphMap u A` at the two points are at distance at least `5 ‖δ‖ / (8 ‖A⁻¹‖)`. -/
private theorem le_norm_graphDeriv_sub {q q' p p' : WithLp 2 (ℂ × G)} {δ : G}
    (hu : ∀ w, ‖A.symm (fderiv ℝ u q.fst w)‖ ≤ ‖w‖)
    (hu' : ‖A.symm (fderiv ℝ u q.fst p'.fst) - A.symm (fderiv ℝ u q'.fst p'.fst)‖ ≤ 8⁻¹ * ‖δ‖)
    (h : ‖p - p' - WithLp.toLp 2 ((0 : ℂ), δ)‖ ≤ 8⁻¹ * ‖δ‖) :
    5 / 8 * ‖δ‖ ≤ ‖(A.symm : V →L[ℝ] G)‖ * ‖graphDeriv u A q p - graphDeriv u A q' p'‖ := by
  have h₁ : ‖p.fst - p'.fst‖ ≤ 8⁻¹ * ‖δ‖ := by simpa using (WithLp.norm_fst_le ..).trans h
  have h₂ : ‖p.snd - p'.snd - δ‖ ≤ 8⁻¹ * ‖δ‖ := by simpa using (WithLp.norm_snd_le ..).trans h
  have h₃ : δ = A.symm (graphDeriv u A q p - graphDeriv u A q' p') -
      A.symm (fderiv ℝ u q.fst (p.fst - p'.fst)) -
      (A.symm (fderiv ℝ u q.fst p'.fst) - A.symm (fderiv ℝ u q'.fst p'.fst)) -
      (p.snd - p'.snd - δ) := by
    simp only [graphDeriv_apply, map_sub, map_add, A.symm_apply_apply]
    abel
  have h₄ := (A.symm : V →L[ℝ] G).le_opNorm (graphDeriv u A q p - graphDeriv u A q' p')
  have h₅ : ‖δ‖ ≤ ‖A.symm (graphDeriv u A q p - graphDeriv u A q' p')‖ +
      ‖A.symm (fderiv ℝ u q.fst (p.fst - p'.fst))‖ +
      ‖A.symm (fderiv ℝ u q.fst p'.fst) - A.symm (fderiv ℝ u q'.fst p'.fst)‖ +
      ‖p.snd - p'.snd - δ‖ :=
    (congrArg norm h₃).trans_le ((norm_sub_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _))
  have h₆ := (hu (p.fst - p'.fst)).trans h₁
  simp only [ContinuousLinearEquiv.coe_coe] at h₄
  linarith

variable [FiniteDimensional ℂ G]

/-- The discs of Gromov's structure through the origin with first jets near `(1 / 2, 0)`. -/
private theorem exists_graphStructure_discs (hJ : ContDiffAt ℝ 3 J (u 0))
    (hJJ : ∀ᶠ x in 𝓝 (u 0), ∀ v, J x (J x v) = -v) (hu : ContDiffAt ℝ 4 u 0)
    (hCR : ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hA : ∀ w, A (I • w) = J (u 0) (A w)) :
    ∃ t > 0, ∃ W : WithLp 2 (ℂ × G) → ℂ → WithLp 2 (ℂ × G),
      ContDiffOn ℝ 1 (uncurry W) (ball 0 1 ×ˢ ball 0 t) ∧ (∀ ξ, W ξ 0 = 0) ∧
      (∀ z, W (WithLp.toLp 2 (2⁻¹, 0)) z = WithLp.toLp 2 (z / 2, 0)) ∧
      (∀ ξ, ‖ξ‖ ≤ 1 → fderiv ℝ (W ξ) 0 1 = ξ ∧
        ∀ z ∈ ball (0 : ℂ) t,
          fderiv ℝ (W ξ) z 1 + Floer.graphStructure (graphFibre J u A) (graphForm u A) (W ξ z)
            (fderiv ℝ (W ξ) z I) = 0) ∧
      ∀ ξ ξ', ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) t,
        ‖W ξ z - W ξ' z - z • (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ * ‖z‖ ∧
        ‖fderiv ℝ (W ξ) z - fderiv ℝ (W ξ') z -
          (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ := by
  have hK := contDiffAt_graphStructure (A := A) hu hJ
  have hK₂ : ContDiffAt ℝ 2 (Floer.graphStructure (graphFibre J u A) (graphForm u A)) 0 :=
    hK.of_le (by norm_num)
  have hK0 := graphStructure_zero hCR.self_of_nhds hA
  have hP : Tendsto (graphMap u A) (𝓝 0) (𝓝 (u 0)) := by
    have h : ContinuousAt (graphMap u A) 0 :=
      (hasFDerivAt_graphMap (hu.differentiableAt (by norm_num))).continuousAt
    simpa [ContinuousAt, graphMap] using h
  have hKK : ∀ᶠ q in 𝓝 (0 : WithLp 2 (ℂ × G)), ∀ p,
      Floer.graphStructure (graphFibre J u A) (graphForm u A) q
        (Floer.graphStructure (graphFibre J u A) (graphForm u A) q p) = -p :=
    (hP.eventually hJJ).mono fun q hq ↦ Floer.graphStructure_graphStructure fun v ↦ by
      simp only [graphFibre, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        A.apply_symm_apply]
      exact (congrArg A.symm (hq (A v))).trans (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hu.continuousAt.eventually hJJ).and hCR)
  obtain ⟨t₁, ht₁, h₁⟩ := exists_pos_forall_contDiffOn_uncurry_pseudoholomorphicDisc
    one_ne_zero (hK.of_le (by norm_num)) hK0 hKK
  obtain ⟨t₂, ht₂, h₂⟩ := exists_pos_forall_pseudoholomorphicDisc_cauchyRiemann hK₂ hK0 hKK
  obtain ⟨t₃, ht₃, h₃⟩ := exists_pos_forall_norm_pseudoholomorphicDisc_sub_sub_le hK₂ hK0 hKK
  obtain ⟨t₄, ht₄, h₄⟩ := exists_pos_forall_pseudoholomorphicDisc_eq_smul hK₂ hK0 hKK
  obtain ⟨t₅, ht₅, h₅⟩ :=
    exists_pos_forall_norm_fderiv_pseudoholomorphicDisc_sub_sub_le hK₂ hK0 hKK
  obtain ⟨t, ht, hle⟩ : ∃ t > 0, t ≤ t₁ ∧ t ≤ t₂ ∧ t ≤ t₃ ∧ t ≤ t₄ ∧ t ≤ ε ∧ t ≤ t₅ :=
    ⟨min t₁ (min t₂ (min t₃ (min t₄ (min ε t₅)))), by positivity, by simp⟩
  refine ⟨t / 2, by positivity,
    pseudoholomorphicDisc (Floer.graphStructure (graphFibre J u A) (graphForm u A)) t,
    by simpa using h₁ t ⟨ht, hle.1⟩, pseudoholomorphicDisc_apply_zero _ _, fun z ↦ ?_,
    fun ξ hξ ↦ ⟨(h₂ t ⟨ht, hle.2.1⟩ ξ hξ).2.1, (h₂ t ⟨ht, hle.2.1⟩ ξ hξ).2.2.1⟩,
    fun ξ ξ' hξ hξ' z hz ↦ ⟨h₃ t ⟨ht, hle.2.2.1⟩ ξ ξ' hξ hξ' z hz,
      h₅ t ⟨ht, hle.2.2.2.2.2⟩ ξ ξ' hξ hξ' z hz⟩⟩
  rw [h₄ t ⟨ht, hle.2.2.2.1⟩ (WithLp.toLp 2 (2⁻¹, 0)) (by rw [WithLp.norm_toLp_fst]; norm_num)
    fun w hw ↦ ?_]
  · rw [WithLp.ext_iff, Prod.ext_iff]
    simp [div_eq_mul_inv]
  · have hw' : w * 2⁻¹ ∈ ball (0 : ℂ) ε := by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff, norm_mul]
      norm_num
      linarith [hle.2.2.2.2.1]
    have h := hball _ hw'
    simpa using graphStructure_toLp_fst (A := A) h.1 h.2 2⁻¹

end Graph

section Family

variable {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {J : V → V →L[ℝ] V} {u : ℂ → V} {A : G ≃L[ℝ] V}

variable (A) in
/-- The first jet at the origin of the disc in `ℂ × G` with parameter `v`. -/
private def graphJet (v : V) : WithLp 2 (ℂ × G) := WithLp.toLp 2 (2⁻¹, (2⁻¹ : ℝ) • A.symm v)

private theorem graphJet_sub (v v' : V) :
    graphJet A v - graphJet A v' = WithLp.toLp 2 (0, (2⁻¹ : ℝ) • A.symm (v - v')) := by
  rw [WithLp.ext_iff, Prod.ext_iff]
  simp [graphJet, smul_sub]

private theorem graphJet_zero : graphJet A 0 = WithLp.toLp 2 (2⁻¹, 0) := by simp [graphJet]

private theorem norm_graphJet_sub (v v' : V) :
    ‖graphJet A v - graphJet A v'‖ = ‖(2⁻¹ : ℝ) • A.symm (v - v')‖ := by
  rw [graphJet_sub, WithLp.norm_toLp_snd]

private theorem norm_half_smul_symm_le {r : ℝ} (hr : ‖(A.symm : V →L[ℝ] G)‖ * r ≤ 1) {v : V}
    (hv : v ∈ ball (0 : V) r) : ‖(2⁻¹ : ℝ) • A.symm v‖ ≤ 1 / 2 := by
  have h : ‖A.symm v‖ ≤ ‖(A.symm : V →L[ℝ] G)‖ * ‖v‖ := (A.symm : V →L[ℝ] G).le_opNorm v
  have h' : ‖(A.symm : V →L[ℝ] G)‖ * ‖v‖ ≤ ‖(A.symm : V →L[ℝ] G)‖ * r := by
    gcongr
    exact (mem_ball_zero_iff.1 hv).le
  rw [norm_smul]
  norm_num
  linarith

private theorem norm_graphJet_lt {r : ℝ} (hr : ‖(A.symm : V →L[ℝ] G)‖ * r ≤ 1) {v : V}
    (hv : v ∈ ball (0 : V) r) : ‖graphJet A v‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  have h := norm_half_smul_symm_le hr hv
  have h0 := norm_nonneg ((2⁻¹ : ℝ) • A.symm v)
  simp only [graphJet, WithLp.toLp_fst, WithLp.toLp_snd, norm_inv, Complex.norm_ofNat]
  nlinarith

/-- The projection to `ℂ` of the disc with parameter `v` is close to `z ↦ z`. -/
private theorem norm_fst_disc_le {r : ℝ} (hr : ‖(A.symm : V →L[ℝ] G)‖ * r ≤ 1)
    {W : WithLp 2 (ℂ × G) → ℂ → WithLp 2 (ℂ × G)} {z : ℂ}
    (hWline : W (WithLp.toLp 2 (2⁻¹, 0)) (2 * z) = WithLp.toLp 2 (z, 0)) {v : V}
    (hv : v ∈ ball (0 : V) r)
    (h : ‖W (graphJet A v) (2 * z) - W (graphJet A 0) (2 * z) -
      (2 * z) • (graphJet A v - graphJet A 0)‖ ≤ 8⁻¹ * ‖graphJet A v - graphJet A 0‖ * ‖2 * z‖) :
    ‖(W (graphJet A v) (2 * z)).fst‖ ≤ 2 * ‖z‖ := by
  have h₂ : ‖(W (graphJet A v) (2 * z)).fst - z‖ ≤ 8⁻¹ * (1 / 2) * (2 * ‖z‖) := by
    calc ‖(W (graphJet A v) (2 * z)).fst - z‖
        ≤ 8⁻¹ * ‖graphJet A v - graphJet A 0‖ * ‖2 * z‖ := by
          have := (WithLp.norm_fst_le ..).trans h
          simpa [graphJet, hWline] using this
      _ ≤ _ := by
          rw [norm_mul, Complex.norm_ofNat, norm_graphJet_sub, sub_zero]
          gcongr
          exact norm_half_smul_symm_le hr hv
  linarith [norm_sub_norm_le (W (graphJet A v) (2 * z)).fst z, norm_nonneg z]

private theorem exists_radius {a t ε : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hε : 0 < ε) :
    ∃ r > 0, 2 * r ≤ t ∧ 2 * r ≤ ε ∧ a * r ≤ 1 := by
  refine ⟨min (t / 2) (min (ε / 2) (a + 1)⁻¹), by positivity, ?_, ?_, ?_⟩
  · linarith [min_le_left (t / 2) (min (ε / 2) (a + 1)⁻¹)]
  · linarith [(min_le_right (t / 2) (min (ε / 2) (a + 1)⁻¹)).trans (min_le_left _ _)]
  · calc a * _ ≤ (a + 1) * (a + 1)⁻¹ := by
          gcongr
          · linarith
          · exact (min_le_right _ _).trans (min_le_right _ _)
      _ = 1 := mul_inv_cancel₀ (by positivity)

/-- If `A⁻¹ ∘ u` is `1`-Lipschitz near `0`, its derivative has norm at most `1` near `0`; it is
Lipschitz there. -/
private theorem exists_fderiv_bounds {U : Set ℂ} (hu : ContDiffAt ℝ 4 u 0) (hU : U ∈ 𝓝 0)
    (hK : ∀ z ∈ U, ∀ z' ∈ U, ‖A.symm (u z) - A.symm (u z')‖ ≤ ‖z - z'‖) :
    ∃ U' ∈ 𝓝 (0 : ℂ), (∀ z ∈ U', ∀ w, ‖A.symm (fderiv ℝ u z w)‖ ≤ ‖w‖) ∧
      ∃ M ≥ (0 : ℝ), ∀ z ∈ U', ∀ z' ∈ U', ∀ w,
        ‖A.symm (fderiv ℝ u z w) - A.symm (fderiv ℝ u z' w)‖ ≤ M * ‖z - z'‖ * ‖w‖ := by
  obtain ⟨K, T, hT, hKT⟩ := (hu.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℝ u z :=
    ((hu.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun z hz ↦
      hz.differentiableAt one_ne_zero
  refine ⟨T ∩ {z | DifferentiableAt ℝ u z ∧ U ∈ 𝓝 z},
    Filter.inter_mem hT (hd.and (eventually_mem_nhds_iff.2 hU)), fun z hz w ↦ ?_,
    ‖(A.symm : V →L[ℝ] G)‖ * K, by positivity, fun z hz z' hz' w ↦ ?_⟩
  · have hL : LipschitzOnWith 1 (fun z ↦ A.symm (u z)) U := LipschitzOnWith.of_dist_le_mul
      fun z hz z' hz' ↦ by simpa [dist_eq_norm] using hK z hz z' hz'
    have h := (A.symm.hasFDerivAt.comp z hz.2.1.hasFDerivAt).le_of_lipschitzOn hz.2.2 hL
    simpa using ContinuousLinearMap.le_of_opNorm_le _ h w
  · rw [← map_sub, ← sub_apply]
    calc _ ≤ ‖(A.symm : V →L[ℝ] G)‖ * ‖(fderiv ℝ u z - fderiv ℝ u z') w‖ :=
          (A.symm : V →L[ℝ] G).le_opNorm _
      _ ≤ ‖(A.symm : V →L[ℝ] G)‖ * (K * ‖z - z'‖ * ‖w‖) := by
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ (hKT.norm_sub_le hz.1 hz'.1) w
      _ = _ := by ring

/-- The derivatives at `z` of the perturbations with parameters `v` and `v'` differ by at least
`5 ‖A⁻¹ (v - v')‖ / (8 ‖A⁻¹‖)`. -/
private theorem le_norm_fderiv_disc_sub {r M : ℝ} (hr : ‖(A.symm : V →L[ℝ] G)‖ * r ≤ 1)
    (hM : 0 ≤ M) (hMr : 2 * M * r ≤ 1) {W : WithLp 2 (ℂ × G) → ℂ → WithLp 2 (ℂ × G)} {z : ℂ}
    (hz : ‖z‖ ≤ r) {v v' : V} (hv' : v' ∈ ball (0 : V) r)
    (hW : DifferentiableAt ℝ (W (graphJet A v)) (2 * z))
    (hW' : DifferentiableAt ℝ (W (graphJet A v')) (2 * z))
    (hWline : fderiv ℝ (W (graphJet A 0)) (2 * z) 1 = graphJet A 0)
    (hu : DifferentiableAt ℝ u (W (graphJet A v) (2 * z)).fst)
    (hu' : DifferentiableAt ℝ u (W (graphJet A v') (2 * z)).fst)
    (hB : ∀ w, ‖A.symm (fderiv ℝ u (W (graphJet A v) (2 * z)).fst w)‖ ≤ ‖w‖)
    (hBB : ∀ w, ‖A.symm (fderiv ℝ u (W (graphJet A v) (2 * z)).fst w) -
      A.symm (fderiv ℝ u (W (graphJet A v') (2 * z)).fst w)‖ ≤
        M * ‖(W (graphJet A v) (2 * z)).fst - (W (graphJet A v') (2 * z)).fst‖ * ‖w‖)
    (h : ‖W (graphJet A v) (2 * z) - W (graphJet A v') (2 * z) -
      (2 * z) • (graphJet A v - graphJet A v')‖ ≤
        8⁻¹ * ‖graphJet A v - graphJet A v'‖ * ‖2 * z‖)
    (hD : ‖fderiv ℝ (W (graphJet A v)) (2 * z) - fderiv ℝ (W (graphJet A v')) (2 * z) -
      (ContinuousLinearMap.id ℝ ℂ).smulRight (graphJet A v - graphJet A v')‖ ≤
        8⁻¹ * ‖graphJet A v - graphJet A v'‖)
    (hD' : ‖fderiv ℝ (W (graphJet A v')) (2 * z) - fderiv ℝ (W (graphJet A 0)) (2 * z) -
      (ContinuousLinearMap.id ℝ ℂ).smulRight (graphJet A v' - graphJet A 0)‖ ≤
        8⁻¹ * ‖graphJet A v' - graphJet A 0‖) :
    5 / 8 * ‖A.symm (v - v')‖ ≤ ‖(A.symm : V →L[ℝ] G)‖ *
      ‖fderiv ℝ (fun z ↦ graphMap u A (W (graphJet A v) (2 * z))) z 1 -
        fderiv ℝ (fun z ↦ graphMap u A (W (graphJet A v') (2 * z))) z 1‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  -- Evaluate the bounds for the derivatives at `1`.
  have hone {L : ℂ →L[ℝ] WithLp 2 (ℂ × G)} {c : ℝ} (hL : ‖L‖ ≤ c) : ‖L 1‖ ≤ c :=
    (L.le_opNorm 1).trans (by simpa using hL)
  have h₁ := hone hD
  have h₂ := hone hD'
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    hWline, sub_sub_sub_cancel_right] at h₁ h₂
  rw [norm_graphJet_sub] at h h₁ h₂
  rw [sub_zero] at h₂
  rw [graphJet_sub] at h h₁
  set δ := (2⁻¹ : ℝ) • A.symm (v - v') with hδ
  -- The first component of the second derivative is at most `1`.
  have hp : ‖(fderiv ℝ (W (graphJet A v')) (2 * z) 1).fst‖ ≤ 1 := by
    have h₃ := (WithLp.norm_fst_le ..).trans h₂
    have h₄ := norm_half_smul_symm_le hr hv'
    have h₅ := norm_sub_norm_le (fderiv ℝ (W (graphJet A v')) (2 * z) 1).fst (2⁻¹ : ℂ)
    have h₆ : (graphJet A v').fst = 2⁻¹ := by simp [graphJet]
    rw [WithLp.sub_fst, h₆] at h₃
    rw [norm_inv, Complex.norm_ofNat] at h₅
    linarith
  have hq : ‖(W (graphJet A v) (2 * z)).fst - (W (graphJet A v') (2 * z)).fst‖ ≤
      8⁻¹ * ‖δ‖ * (2 * r) := by
    have h₃ := (WithLp.norm_fst_le ..).trans h
    simp only [WithLp.sub_fst, WithLp.smul_fst, WithLp.toLp_fst, smul_zero, sub_zero, norm_mul,
      Complex.norm_ofNat] at h₃
    exact h₃.trans (by gcongr)
  have hkey := le_norm_graphDeriv_sub hB ((hBB _).trans (by
    calc M * _ * _ ≤ M * (8⁻¹ * ‖δ‖ * (2 * r)) * 1 := by gcongr
      _ = 8⁻¹ * ‖δ‖ * (2 * M * r) := by ring
      _ ≤ 8⁻¹ * ‖δ‖ := mul_le_of_le_one_right (by positivity) hMr)) h₁
  rw [fderiv_graphMap_comp_apply hW hu, fderiv_graphMap_comp_apply hW' hu', ← smul_sub, norm_smul]
  rw [hδ, norm_smul] at hkey
  norm_num at hkey ⊢
  linarith

/-- The disc with first jet `graphJet A 0` is a line, with constant derivative. -/
private theorem fderiv_disc_graphJet_zero {W : WithLp 2 (ℂ × G) → ℂ → WithLp 2 (ℂ × G)}
    (hWline : ∀ z, W (WithLp.toLp 2 (2⁻¹, 0)) z = WithLp.toLp 2 (z / 2, 0)) (z : ℂ) :
    fderiv ℝ (W (graphJet A 0)) z 1 = graphJet A 0 := by
  have h : W (graphJet A 0) = fun z ↦ z • graphJet A (0 : V) := by
    funext z
    rw [graphJet_zero, hWline, WithLp.ext_iff, Prod.ext_iff]
    simp [div_eq_mul_inv]
  rw [h, fderiv_smul_const differentiableAt_id]
  simp

/-- The perturbed discs are of class `C¹` in the parameter and the point. -/
private theorem contDiffAt_uncurry_graphMap_disc {W : WithLp 2 (ℂ × G) → ℂ → WithLp 2 (ℂ × G)}
    {p : V × ℂ} (hW : ContDiffAt ℝ 1 (uncurry W) (graphJet A p.1, 2 * p.2))
    (hu : ContDiffAt ℝ 1 u (W (graphJet A p.1) (2 * p.2)).fst) :
    ContDiffAt ℝ 1 (uncurry fun v z ↦ graphMap u A (W (graphJet A v) (2 * z))) p := by
  have hJet : ContDiff ℝ 1 (graphJet A) :=
    WithLp.contDiff_toLp.comp (contDiff_const.prodMk (contDiff_const.smul A.symm.contDiff))
  have h := hW.comp p (f := fun p : V × ℂ ↦ (graphJet A p.1, 2 * p.2))
    ((hJet.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffAt
  exact (hu.comp p ((WithLp.fstL 2 ℝ ℂ G).contDiff.contDiffAt.comp p h)).add
    (A.contDiff.contDiffAt.comp p ((WithLp.sndL 2 ℝ ℂ G).contDiff.contDiffAt.comp p h))

/-- The perturbation of `u` obtained by applying `graphMap u A` to the discs `W` of Gromov's
structure through the origin. -/
private theorem exists_perturbation_of_discs {U : Set ℂ} (hu : ContDiffAt ℝ 4 u 0) (hU : U ∈ 𝓝 0)
    (hK : ∀ z ∈ U, ∀ z' ∈ U, ‖A.symm (u z) - A.symm (u z')‖ ≤ ‖z - z'‖)
    (hB : ∀ z ∈ U, ∀ w, ‖A.symm (fderiv ℝ u z w)‖ ≤ ‖w‖) {M : ℝ} (hM : 0 ≤ M)
    (hBB : ∀ z ∈ U, ∀ z' ∈ U, ∀ w,
      ‖A.symm (fderiv ℝ u z w) - A.symm (fderiv ℝ u z' w)‖ ≤ M * ‖z - z'‖ * ‖w‖)
    {t : ℝ} (ht : 0 < t)
    {W : WithLp 2 (ℂ × G) → ℂ → WithLp 2 (ℂ × G)}
    (hWC : ContDiffOn ℝ 1 (uncurry W) (ball 0 1 ×ˢ ball 0 t)) (hW0 : ∀ ξ, W ξ 0 = 0)
    (hWline : ∀ z, W (WithLp.toLp 2 (2⁻¹, 0)) z = WithLp.toLp 2 (z / 2, 0))
    (hW : ∀ ξ, ‖ξ‖ ≤ 1 → fderiv ℝ (W ξ) 0 1 = ξ ∧ ∀ z ∈ ball (0 : ℂ) t,
      fderiv ℝ (W ξ) z 1 + Floer.graphStructure (graphFibre J u A) (graphForm u A) (W ξ z)
        (fderiv ℝ (W ξ) z I) = 0)
    (hWsub : ∀ ξ ξ', ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) t,
      ‖W ξ z - W ξ' z - z • (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ * ‖z‖ ∧
      ‖fderiv ℝ (W ξ) z - fderiv ℝ (W ξ') z -
        (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖) :
    ∃ r > 0, ∃ Φ : V → ℂ → V,
      ContDiffOn ℝ 1 (uncurry Φ) (ball 0 r ×ˢ ball 0 r) ∧ (∀ z, Φ 0 z = u z) ∧
      ∀ v ∈ ball (0 : V) r, Φ v 0 = u 0 ∧ fderiv ℝ (Φ v) 0 1 = fderiv ℝ u 0 1 + v ∧
        (∀ z ∈ ball (0 : ℂ) r, fderiv ℝ (Φ v) z 1 + J (Φ v z) (fderiv ℝ (Φ v) z I) = 0) ∧
        ∀ v' ∈ ball (0 : V) r, ∀ z ∈ ball (0 : ℂ) r,
          3 / 4 * ‖A.symm (v - v')‖ * ‖z‖ ≤ ‖(A.symm : V →L[ℝ] G)‖ * ‖Φ v z - Φ v' z‖ ∧
          5 / 8 * ‖A.symm (v - v')‖ ≤
            ‖(A.symm : V →L[ℝ] G)‖ * ‖fderiv ℝ (Φ v) z 1 - fderiv ℝ (Φ v') z 1‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hu.of_le (m := 1) (by norm_num)).eventually (by simp)).and hU)
  obtain ⟨r, hr, hrt, hrε, hraM⟩ :=
    exists_radius (a := ‖(A.symm : V →L[ℝ] G)‖ + 2 * M) (by positivity) ht hε
  have hra : ‖(A.symm : V →L[ℝ] G)‖ * r ≤ 1 := by nlinarith [mul_nonneg hM hr.le]
  have hrM : 2 * M * r ≤ 1 := by nlinarith [mul_nonneg (norm_nonneg (A.symm : V →L[ℝ] G)) hr.le]
  have h0r : (0 : V) ∈ ball (0 : V) r := mem_ball_self hr
  have hξ {v} (hv : v ∈ ball (0 : V) r) : ‖graphJet A v‖ < 1 := norm_graphJet_lt hra hv
  have hz2 {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : 2 * z ∈ ball (0 : ℂ) t := by
    rw [mem_ball_zero_iff] at hz ⊢
    simpa using (by linarith : 2 * ‖z‖ < t)
  -- The projection of each disc to `ℂ` stays in the ball on which `u` is controlled.
  have hWε {v} (hv : v ∈ ball (0 : V) r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      (W (graphJet A v) (2 * z)).fst ∈ ball (0 : ℂ) ε := by
    have h := norm_fst_disc_le hra (by simp [hWline]) hv
      (hWsub _ _ (hξ hv).le (hξ h0r).le _ (hz2 hz)).1
    rw [mem_ball_zero_iff] at hz ⊢
    linarith
  have hWC' {v} (hv : v ∈ ball (0 : V) r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      ContDiffAt ℝ 1 (uncurry W) (graphJet A v, 2 * z) :=
    hWC.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_zero_iff.2 (hξ hv), hz2 hz⟩)
  have hdW {v} (hv : v ∈ ball (0 : V) r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      DifferentiableAt ℝ (W (graphJet A v)) (2 * z) :=
    ((hWC' hv hz).comp (2 * z) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      one_ne_zero
  have hdu {v} (hv : v ∈ ball (0 : V) r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      DifferentiableAt ℝ u (W (graphJet A v) (2 * z)).fst :=
    (hball _ (hWε hv hz)).1.differentiableAt one_ne_zero
  refine ⟨r, hr, fun v z ↦ graphMap u A (W (graphJet A v) (2 * z)), ?_, fun z ↦ ?_,
    fun v hv ↦ ⟨by simp [hW0, graphMap], ?_, fun z hz ↦ cauchyRiemann_graphMap_comp (hdW hv hz)
      (hdu hv hz) ((hW _ (hξ hv).le).2 _ (hz2 hz)), fun v' hv' z hz ↦ ?_⟩⟩
  · exact fun p hp ↦ (contDiffAt_uncurry_graphMap_disc (hWC' hp.1 hp.2)
      (hball _ (hWε hp.1 hp.2)).1).contDiffWithinAt
  · simp [graphJet_zero, hWline, graphMap]
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    rw [fderiv_graphMap_comp_apply (hdW hv h0) (hdu hv h0), mul_zero, hW0, (hW _ (hξ hv).le).1,
      graphDeriv_apply, smul_add, ← map_smul, ← map_smul]
    simp [graphJet]
  · obtain ⟨h, hD⟩ := hWsub _ _ (hξ hv).le (hξ hv').le _ (hz2 hz)
    refine ⟨?_, le_norm_fderiv_disc_sub hra hM hrM (mem_ball_zero_iff.1 hz).le hv' (hdW hv hz)
      (hdW hv' hz) (fderiv_disc_graphJet_zero hWline _) (hdu hv hz) (hdu hv' hz)
      (hB _ (hball _ (hWε hv hz)).2)
      (hBB _ (hball _ (hWε hv hz)).2 _ (hball _ (hWε hv' hz)).2) h hD
      (hWsub _ _ (hξ hv').le (hξ h0r).le _ (hz2 hz)).2⟩
    rw [norm_graphJet_sub, graphJet_sub] at h
    have := le_norm_graphMap_sub (hK _ (hball _ (hWε hv hz)).2 _ (hball _ (hWε hv' hz)).2) h
    rw [norm_smul, norm_mul, Complex.norm_ofNat, Real.norm_of_nonneg (by norm_num)] at this
    refine le_trans (le_of_eq ?_) this
    ring

end Family

/-- `TauCeti.exists_isCauchyRiemannPerturbation` for discs centred at the origin. -/
private theorem exists_perturbation_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {J : V → V →L[ℝ] V}
    {u : ℂ → V} (hJ : ContDiffAt ℝ 3 J (u 0)) (hJJ : ∀ᶠ x in 𝓝 (u 0), ∀ v, J x (J x v) = -v)
    (hu : ContDiffAt ℝ 4 u 0)
    (hCR : ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
    ∃ r > 0, ∃ c > 0, ∃ Φ : V → ℂ → V,
      ContDiffOn ℝ 1 (uncurry Φ) (ball 0 r ×ˢ ball 0 r) ∧ (∀ z, Φ 0 z = u z) ∧
      ∀ v ∈ ball (0 : V) r, Φ v 0 = u 0 ∧ fderiv ℝ (Φ v) 0 1 = fderiv ℝ u 0 1 + v ∧
        (∀ z ∈ ball (0 : ℂ) r, fderiv ℝ (Φ v) z 1 + J (Φ v z) (fderiv ℝ (Φ v) z I) = 0) ∧
        ∀ v' ∈ ball (0 : V) r, ∀ z ∈ ball (0 : ℂ) r,
          c * ‖v - v'‖ * ‖z‖ ≤ ‖Φ v z - Φ v' z‖ ∧
          c * ‖v - v'‖ ≤ ‖fderiv ℝ (Φ v) z 1 - fderiv ℝ (Φ v') z 1‖ := by
  -- A frame `A` with `A i = J(u(0)) A`, so large that `A⁻¹ ∘ u` is `1`-Lipschitz near `0`.
  obtain ⟨n, A₀, hA₀⟩ := (J (u 0)).exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul
    (by ext v; simpa using hJJ.self_of_nhds v)
  obtain ⟨K, U, hU, hK⟩ := (A₀.symm.contDiff.contDiffAt.comp (0 : ℂ)
    (hu.of_le (m := 1) (by norm_num))).exists_lipschitzOnWith
  have hK0 : (0 : ℝ) < K + 1 := by positivity
  let A : EuclideanSpace ℂ (Fin n) ≃L[ℝ] V :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (K + 1 : ℝ) hK0.ne')).trans A₀
  have hAapp (w) : A w = (K + 1 : ℝ) • A₀ w := by simp [A, Units.smul_def]
  have hAsymm (v) : A.symm v = (K + 1 : ℝ)⁻¹ • A₀.symm v := by
    rw [A.symm_apply_eq, hAapp, map_smul, smul_inv_smul₀ hK0.ne', A₀.apply_symm_apply]
  have hA (w) : A (I • w) = J (u 0) (A w) := by
    have h : A₀ (I • w) = J (u 0) (A₀ w) := by simpa using congr($hA₀ w).symm
    rw [hAapp, hAapp, h, map_smul]
  have hAu (z) (hz : z ∈ U) (z') (hz' : z' ∈ U) :
      ‖A.symm (u z) - A.symm (u z')‖ ≤ ‖z - z'‖ := by
    rw [hAsymm, hAsymm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hK0.le,
      inv_mul_le_iff₀ hK0]
    exact (hK.norm_sub_le hz hz').trans (by gcongr; linarith)
  obtain ⟨U', hU', hB, M, hM, hBB⟩ := exists_fderiv_bounds hu hU hAu
  obtain ⟨t, ht, W, hWC, hW0, hWline, hW, hWsub⟩ := exists_graphStructure_discs hJ hJJ hu hCR hA
  obtain ⟨r, hr, Φ, hΦ, hΦ0, h⟩ :=
    exists_perturbation_of_discs hu (Filter.inter_mem hU hU')
      (fun z hz z' hz' ↦ hAu z hz.1 z' hz'.1) (fun z hz ↦ hB z hz.2) hM
      (fun z hz z' hz' ↦ hBB z hz.2 z' hz'.2) ht hWC hW0 hWline hW hWsub
  set a := ‖(A.symm : V →L[ℝ] EuclideanSpace ℂ (Fin n))‖
  set b := ‖(A : EuclideanSpace ℂ (Fin n) →L[ℝ] V)‖
  -- Remove the frame `A` from the two lower bounds.
  have key {v v' : V} {s N : ℝ} (hs : 0 ≤ s) (hN : 0 ≤ N)
      (h : 5 / 8 * ‖A.symm (v - v')‖ * s ≤ a * N) :
      5 / 8 / ((a + 1) * (b + 1)) * ‖v - v'‖ * s ≤ N := by
    have h₂ : ‖v - v'‖ ≤ (b + 1) * ‖A.symm (v - v')‖ := by
      calc ‖v - v'‖ = ‖A (A.symm (v - v'))‖ := by rw [A.apply_symm_apply]
        _ ≤ b * ‖A.symm (v - v')‖ :=
          (A : EuclideanSpace ℂ (Fin n) →L[ℝ] V).le_opNorm _
        _ ≤ _ := by gcongr; linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 5 / 8 * ‖v - v'‖ * s ≤ 5 / 8 * ((b + 1) * ‖A.symm (v - v')‖) * s := by gcongr
      _ = (b + 1) * (5 / 8 * ‖A.symm (v - v')‖ * s) := by ring
      _ ≤ (b + 1) * ((a + 1) * N) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hN
      _ = _ := by ring
  refine ⟨r, hr, 5 / 8 / ((a + 1) * (b + 1)), by positivity, Φ, hΦ, hΦ0, fun v hv ↦
    ⟨(h v hv).1, (h v hv).2.1, (h v hv).2.2.1, fun v' hv' z hz ↦ ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := (h v hv).2.2.2 v' hv' z hz
  refine ⟨key (norm_nonneg z) (norm_nonneg _) (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)) (norm_nonneg z)) h₁), ?_⟩
  simpa using key zero_le_one (norm_nonneg _) (by simpa using h₂)

/-! ### The family of perturbations as a structure -/

/-- `Φ` is a family of `J`-holomorphic perturbations of the disc `u` centred at `a`, with constant
`c`: for `v` in the ball of radius `r` about `0`, the discs `Φ v` on the ball of radius `r`
about `a` are jointly `C¹`, `J`-holomorphic, with `Φ 0 = u`, the same centre `u(a)` and first jets
`∂ₛu(a) + v`, and the points `Φ v z` and the derivatives `∂ₛ(Φ v)(z)` move at a definite rate with
`v`. -/
structure IsCauchyRiemannPerturbation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V → V →L[ℝ] V) (u : ℂ → V) (a : ℂ) (r c : ℝ) (Φ : V → ℂ → V) : Prop where
  /-- The perturbed discs are jointly `C¹` in the parameter and the point. -/
  contDiffOn : ContDiffOn ℝ 1 (uncurry Φ) (ball 0 r ×ˢ ball a r)
  /-- The parameter `0` gives the disc `u`. -/
  zero_apply : ∀ z, Φ 0 z = u z
  /-- All the discs have the same centre. -/
  apply_center : ∀ v ∈ ball (0 : V) r, Φ v a = u a
  /-- The parameter is the change of the first jet at the centre. -/
  fderiv_center_one : ∀ v ∈ ball (0 : V) r, fderiv ℝ (Φ v) a 1 = fderiv ℝ u a 1 + v
  /-- The perturbed discs are `J`-holomorphic. -/
  cauchyRiemann : ∀ v ∈ ball (0 : V) r, ∀ z ∈ ball a r,
    fderiv ℝ (Φ v) z 1 + J (Φ v z) (fderiv ℝ (Φ v) z I) = 0
  /-- Away from the centre the perturbed point moves at a definite rate. -/
  le_norm_sub : ∀ v ∈ ball (0 : V) r, ∀ v' ∈ ball (0 : V) r, ∀ z ∈ ball a r,
    c * ‖v - v'‖ * ‖z - a‖ ≤ ‖Φ v z - Φ v' z‖
  /-- The first derivative of the perturbed disc moves at a definite rate. -/
  le_norm_fderiv_sub : ∀ v ∈ ball (0 : V) r, ∀ v' ∈ ball (0 : V) r, ∀ z ∈ ball a r,
    c * ‖v - v'‖ ≤ ‖fderiv ℝ (Φ v) z 1 - fderiv ℝ (Φ v') z 1‖

/-- **Perturbing a pseudoholomorphic disc through pseudoholomorphic discs.** Let `J` be a field of
real endomorphisms of a finite-dimensional real normed space `V`, of class `C³` near `u(a)`, with
`J(x)² = -1` near `u(a)`, and let `u : ℂ → V` be of class `C⁴` near `a` with
`∂ₛu + J(u) ∂ₜu = 0` near `a`; the derivative of `u` at `a` may vanish. Then for some `r, c > 0`
there are discs `Φ v` of radius `r` about `a`, for `‖v‖ < r`, jointly `C¹` in `v` and the point,
such that `Φ 0 = u`, each `Φ v` is `J`-holomorphic with centre `u(a)` and first jet `∂ₛu(a) + v`,
`‖Φ v z - Φ v' z‖ ≥ c ‖v - v'‖ |z - a|`, and the derivatives `∂ₛ(Φ v)(z)` and `∂ₛ(Φ v')(z)` are at
distance at least `c ‖v - v'‖`. -/
theorem exists_isCauchyRiemannPerturbation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {J : V → V →L[ℝ] V} {u : ℂ → V} {a : ℂ} (hJ : ContDiffAt ℝ 3 J (u a))
    (hJJ : ∀ᶠ x in 𝓝 (u a), ∀ v, J x (J x v) = -v) (hu : ContDiffAt ℝ 4 u a)
    (hCR : ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
    ∃ r > 0, ∃ c > 0, ∃ Φ : V → ℂ → V, IsCauchyRiemannPerturbation J u a r c Φ := by
  have hadd : Tendsto (fun z : ℂ ↦ z + a) (𝓝 0) (𝓝 a) := by
    have h : Continuous fun z : ℂ ↦ z + a := by fun_prop
    simpa using h.tendsto 0
  obtain ⟨r, hr, c, hc, Φ, hΦ, hΦ0, h⟩ := exists_perturbation_zero (J := J)
    (u := fun z ↦ u (z + a)) (by simpa using hJ) (by simpa using hJJ)
    (ContDiffAt.comp (0 : ℂ) (by simpa using hu) (contDiffAt_id.add contDiffAt_const))
    ((hadd.eventually hCR).mono fun z hz ↦ by simpa only [fderiv_comp_add_right] using hz)
  have hsub {z : ℂ} (hz : z ∈ ball a r) : z - a ∈ ball (0 : ℂ) r := by
    rwa [mem_ball_zero_iff, ← dist_eq_norm]
  refine ⟨r, hr, c, hc, fun v z ↦ Φ v (z - a), ⟨?_, fun z ↦ by simp [hΦ0], fun v hv ↦ ?_,
    fun v hv ↦ ?_, fun v hv z hz ↦ ?_, fun v hv v' hv' z hz ↦ ?_, fun v hv v' hv' z hz ↦ ?_⟩⟩
  · exact hΦ.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun p hp ↦ ⟨hp.1, hsub hp.2⟩
  · simpa using (h v hv).1
  · simpa [sub_eq_add_neg, fderiv_comp_add_right] using (h v hv).2.1
  · simpa only [sub_eq_add_neg, fderiv_comp_add_right] using (h v hv).2.2.1 _ (hsub hz)
  · simpa only [sub_eq_add_neg, fderiv_comp_add_right] using
      ((h v hv).2.2.2 v' hv' _ (hsub hz)).1
  · simpa only [sub_eq_add_neg, fderiv_comp_add_right] using
      ((h v hv).2.2.2 v' hv' _ (hsub hz)).2

namespace IsCauchyRiemannPerturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V} {u : ℂ → V}
  {a : ℂ} {r c : ℝ} {Φ : V → ℂ → V}

/-- A family of perturbations restricts to smaller radii. -/
theorem mono (h : IsCauchyRiemannPerturbation J u a r c Φ) {r' : ℝ} (hr : r' ≤ r) :
    IsCauchyRiemannPerturbation J u a r' c Φ := by
  have hV : ball (0 : V) r' ⊆ ball 0 r := ball_subset_ball hr
  have hC : ball a r' ⊆ ball a r := ball_subset_ball hr
  exact ⟨h.contDiffOn.mono (prod_mono hV hC), h.zero_apply, fun v hv ↦ h.apply_center v (hV hv),
    fun v hv ↦ h.fderiv_center_one v (hV hv), fun v hv z hz ↦ h.cauchyRiemann v (hV hv) z (hC hz),
    fun v hv v' hv' z hz ↦ h.le_norm_sub v (hV hv) v' (hV hv') z (hC hz),
    fun v hv v' hv' z hz ↦ h.le_norm_fderiv_sub v (hV hv) v' (hV hv') z (hC hz)⟩

/-- The perturbed discs are jointly `C¹` at each point. -/
theorem contDiffAt (h : IsCauchyRiemannPerturbation J u a r c Φ) {v : V} (hv : v ∈ ball 0 r) {z : ℂ}
    (hz : z ∈ ball a r) : ContDiffAt ℝ 1 (uncurry Φ) (v, z) :=
  h.contDiffOn.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hv, hz⟩)

/-- Each perturbed disc is differentiable. -/
theorem differentiableAt (h : IsCauchyRiemannPerturbation J u a r c Φ) {v : V} (hv : v ∈ ball 0 r)
    {z : ℂ} (hz : z ∈ ball a r) : DifferentiableAt ℝ (Φ v) z :=
  ((h.contDiffAt hv hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

/-- **Elliptic regularity of the perturbed discs.** If `J` is of class `C^ℓ` on an open set `Ω`,
with `J(x)² = -1` there, then the perturbed discs with values in `Ω` are of class `C^ℓ`. -/
theorem contDiffOn_apply [FiniteDimensional ℝ V] (h : IsCauchyRiemannPerturbation J u a r c Φ)
    {ℓ : ℕ∞} {Ω : Set V} (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ ℓ J Ω)
    (hsq : ∀ x ∈ Ω, ∀ w, J x (J x w) = -w) {v : V} (hv : v ∈ ball 0 r)
    (hΦ : MapsTo (Φ v) (ball a r) Ω) : ContDiffOn ℝ ℓ (Φ v) (ball a r) :=
  contDiffOn_of_fderiv_apply_I_eq isOpen_ball hΩ hJ
    (fun _ hz ↦ ((h.contDiffAt hv hz).comp _
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt) hΦ (fun _ hz ↦ hsq _ (hΦ hz))
    fun z hz ↦ by
      rw [eq_neg_of_add_eq_zero_left (h.cauchyRiemann v hv z hz), map_neg, hsq _ (hΦ hz), neg_neg]

/-- Away from the centre, the perturbed point moves in every direction. -/
theorem surjective_fderiv [FiniteDimensional ℝ V] (h : IsCauchyRiemannPerturbation J u a r c Φ)
    (hc : 0 < c) {v : V} (hv : v ∈ ball 0 r) {z : ℂ} (hz : z ∈ ball a r) (hza : z ≠ a) :
    Surjective (fderiv ℝ (fun v ↦ Φ v z) v) := by
  have hd : DifferentiableAt ℝ (fun v ↦ Φ v z) v :=
    ((h.contDiffAt hv hz).comp v (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      one_ne_zero
  have hpos : 0 < c * ‖z - a‖ := mul_pos hc (norm_pos_iff.2 (sub_ne_zero.2 hza))
  have hanti := hd.hasFDerivAt.antilipschitzWith_of_eventually_dist_le_mul_dist
    (C := (c * ‖z - a‖).toNNReal⁻¹) (by
      filter_upwards [isOpen_ball.mem_nhds hv] with v' hv'
      rw [NNReal.coe_inv, Real.coe_toNNReal _ hpos.le, le_inv_mul_iff₀ hpos, dist_eq_norm,
        dist_eq_norm]
      exact (le_of_eq (by ring)).trans (h.le_norm_sub v hv v' hv' z hz))
  exact (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (fun v ↦ Φ v z) v : V →ₗ[ℝ] V))).1 hanti.injective

/-- Arbitrarily close to every perturbation there is an immersed one: the critical points of the
perturbed discs depend on two real parameters, so if `dim V > 2` they are absent for a dense set of
perturbations. The perturbed discs are assumed to be of class `C²`, which follows from elliptic
regularity (`TauCeti.IsCauchyRiemannPerturbation.contDiffOn_apply`). -/
theorem exists_mem_forall_fderiv_ne_zero
    (h : IsCauchyRiemannPerturbation J u a r c Φ) (hc : 0 < c) (hV : 2 < finrank ℝ V)
    (hΦ : ∀ v ∈ ball (0 : V) r, ContDiffOn ℝ 2 (Φ v) (ball a r)) {O : Set V} (hO : IsOpen O)
    (hOne : O.Nonempty) (hOr : O ⊆ ball 0 r) : ∃ v ∈ O, ∀ z ∈ ball a r, fderiv ℝ (Φ v) z ≠ 0 := by
  have hdim := dimH_setOf_exists_mem_eq_le (f := fun v z ↦ fderiv ℝ (Φ v) z 1) (O := O)
    (K := ball a r) (y := 0) hc
    (fun v hv v' hv' z hz ↦ by
      simpa only [dist_eq_norm] using h.le_norm_fderiv_sub v (hOr hv) v' (hOr hv') z hz)
    fun v hv z hz _ ↦ by
      -- The first derivative of the perturbed disc is itself differentiable.
      have hd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (Φ v) z 1) z :=
        (((hΦ v (hOr hv)).contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.clm_apply
            (differentiableAt_const _)
      obtain ⟨L, hL⟩ := hd.hasFDerivAt.isBigO_sub.bound
      exact ⟨L, mem_nhdsWithin_of_mem_nhds (hL.mono fun z' hz' ↦ by
        simpa only [dist_eq_norm] using hz')⟩
  have hlt : dimH (ball a r) < finrank ℝ V := by
    refine (dimH_mono (subset_univ _)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank, finrank_real_complex]
    exact_mod_cast hV
  obtain ⟨v, hvO, hv⟩ := (dense_compl_of_dimH_lt_finrank (hdim.trans_lt hlt)).inter_open_nonempty
    O hO hOne
  exact ⟨v, hvO, fun z hz h0 ↦ hv ⟨hvO, z, hz, by rw [h0, _root_.zero_apply]⟩⟩

/-- If `u` is critical at `a`, some arbitrarily small perturbation passes a second time through
`u a`, at a point arbitrarily close to `a`. -/
theorem exists_apply_eq_center [FiniteDimensional ℝ V]
    (h : IsCauchyRiemannPerturbation J u a r c Φ) (hc : 0 < c) (hu : fderiv ℝ u a = 0) {R : ℝ}
    (hR : 0 < R) (hRr : R ≤ r) {δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    ∃ z ∈ ball a R, z ≠ a ∧ ∃ v ∈ ball (0 : V) δ, Φ v z = u a := by
  have hr : 0 < r := hR.trans_le hRr
  have hua : DifferentiableAt ℝ u a := by
    have := h.differentiableAt (mem_ball_self hr) (mem_ball_self hr)
    rwa [show Φ 0 = u from funext h.zero_apply] at this
  -- As `du(a) = 0`, the value `u z` approaches `u a` faster than linearly.
  have hsmall := hua.hasFDerivAt.isLittleO.bound (show 0 < c * δ / 2 by positivity)
  obtain ⟨z, ⟨hz, hzR⟩, hza⟩ := ((hsmall.and (ball_mem_nhds a hR)).filter_mono
    (nhdsWithin_le_nhds (s := {a}ᶜ)) |>.and self_mem_nhdsWithin).exists
  replace hza : z ≠ a := hza
  simp only [hu, _root_.zero_apply, sub_zero] at hz
  have hzr : z ∈ ball a r := ball_subset_ball hRr hzR
  have hza0 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hsub : closedBall (0 : V) δ ⊆ ball 0 r := closedBall_subset_ball hδr
  refine ⟨z, hzR, hza, ?_⟩
  -- The perturbed values `Φ v z`, for `‖v‖ < δ`, fill the ball of radius `c δ |z - a|` about `u z`.
  have hfill : ball (u z) (c * ‖z - a‖ * δ) ⊆ (fun v ↦ Φ v z) '' ball 0 δ := by
    have hopen : IsOpen ((fun v ↦ Φ v z) '' ball 0 δ) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv' := hsub (ball_subset_closedBall hv)
      have hd := (((h.contDiffAt hv' hzr).comp v (f := fun v ↦ (v, z))
        (contDiffAt_id.prodMk contDiffAt_const))).hasStrictFDerivAt_fderiv one_ne_zero
      have hmap := hd.map_nhds_eq_of_surj
        (LinearMap.range_eq_top.2 (h.surjective_fderiv hc hv' hzr hza))
      exact hmap ▸ image_mem_map (isOpen_ball.mem_nhds hv)
    have hcont : ContinuousOn (fun v ↦ Φ v z) (closedBall 0 δ) := fun v hv ↦
      ((h.contDiffAt (hsub hv) hzr).continuousAt.comp (f := fun v ↦ (v, z))
        (by fun_prop)).continuousWithinAt
    have := ball_subset_image_of_mul_dist_le hδ (mul_pos hc hza0) (isCompact_closedBall _ _) hcont
      hopen (fun v hv ↦ by
        simpa only [dist_eq_norm, mul_right_comm] using
          h.le_norm_sub v (hsub hv) 0 (mem_ball_self hr) z hzr) (convex_ball _ _).isPreconnected
    simpa only [h.zero_apply] using this
  obtain ⟨v, hv, hvz⟩ := hfill (show u a ∈ _ by
    rw [mem_ball, dist_comm, dist_eq_norm]
    refine hz.trans_lt ?_
    have : 0 < c * ‖z - a‖ * δ := by positivity
    linarith)
  exact ⟨v, hv, hvz⟩

/-- The perturbed disc stays in a given neighbourhood of the centre near the centre. -/
theorem exists_pos_forall_mem (h : IsCauchyRiemannPerturbation J u a r c Φ) (hr : 0 < r)
    {N : Set V} (hN : N ∈ 𝓝 (u a)) :
    ∃ δ > 0, ∀ v ∈ ball (0 : V) δ, ∀ z ∈ ball a δ, Φ v z ∈ N := by
  have hc := (h.contDiffAt (mem_ball_self hr) (mem_ball_self hr)).continuousAt
  have hN' : uncurry Φ ⁻¹' N ∈ 𝓝 ((0 : V), a) := hc.preimage_mem_nhds (by
    simpa [uncurry, h.zero_apply] using hN)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hN'
  refine ⟨δ, hδ, fun v hv z hz ↦ (?_ : (v, z) ∈ uncurry Φ ⁻¹' N)⟩
  refine hsub ?_
  rw [← ball_prod_same]
  exact ⟨hv, hz⟩

end IsCauchyRiemannPerturbation

end TauCeti
