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
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.Floer.Graph.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Fibrewise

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
  `u_v(z)` moves in all directions of `V` as `v` varies

(`TauCeti.exists_pos_exists_contDiffOn_uncurry_cauchyRiemann_perturbation`). By the last property
the family is large enough for transversality arguments away from the centre. In particular every
critical `J`-holomorphic disc is a `C¹` limit of `J`-holomorphic discs immersed at the centre.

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

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347
  (the graph construction, 1.4.C).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public section

noncomputable section

open Complex Metric Set Function Filter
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

private theorem graphStructure_zero (h : ∀ v, J (u 0) (J (u 0) v) = -v)
    (hCR : fderiv ℝ u 0 1 + J (u 0) (fderiv ℝ u 0 I) = 0)
    (hA : ∀ w, A (I • w) = J (u 0) (A w)) (p : WithLp 2 (ℂ × G)) :
    Floer.graphStructure (graphFibre J u A) (graphForm u A) 0 p = I • p := by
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

/-- The derivative of `z ↦ graphMap u A (W (2 z))`. -/
private theorem hasFDerivAt_graphMap_comp {W : ℂ → WithLp 2 (ℂ × G)} {z : ℂ}
    (hW : DifferentiableAt ℝ W (2 * z)) (hu : DifferentiableAt ℝ u (W (2 * z)).fst) :
    HasFDerivAt (fun z ↦ graphMap u A (W (2 * z)))
      ((2 : ℝ) • graphDeriv u A (W (2 * z)) ∘L fderiv ℝ W (2 * z)) z := by
  have h2 : HasFDerivAt (fun z : ℂ ↦ 2 * z) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := by
    refine ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun z ↦ ?_)
    simp
  refine ((hasFDerivAt_graphMap (A := A) hu).comp z (hW.hasFDerivAt.comp z h2)).congr_fderiv ?_
  ext
  simp

/-- The derivative of `z ↦ graphMap u A (W (2 z))`, applied to a vector. -/
private theorem fderiv_graphMap_comp_apply {W : ℂ → WithLp 2 (ℂ × G)} {z : ℂ}
    (hW : DifferentiableAt ℝ W (2 * z)) (hu : DifferentiableAt ℝ u (W (2 * z)).fst) (v : ℂ) :
    fderiv ℝ (fun z ↦ graphMap u A (W (2 * z))) z v =
      (2 : ℝ) • graphDeriv u A (W (2 * z)) (fderiv ℝ W (2 * z) v) := by
  rw [(hasFDerivAt_graphMap_comp hW hu).fderiv, _root_.smul_apply,
    ContinuousLinearMap.comp_apply]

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
        ‖W ξ z - W ξ' z - z • (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ * ‖z‖ := by
  have hK := contDiffAt_graphStructure (A := A) hu hJ
  have hK₂ : ContDiffAt ℝ 2 (Floer.graphStructure (graphFibre J u A) (graphForm u A)) 0 :=
    hK.of_le (by norm_num)
  have hK0 := graphStructure_zero hJJ.self_of_nhds hCR.self_of_nhds hA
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
  obtain ⟨t₁, ht₁, h₁⟩ := exists_pos_forall_contDiffOn_uncurry_pseudoholomorphicDisc hK hK0 hKK
  obtain ⟨t₂, ht₂, h₂⟩ := exists_pos_forall_pseudoholomorphicDisc_cauchyRiemann hK₂ hK0 hKK
  obtain ⟨t₃, ht₃, h₃⟩ := exists_pos_forall_norm_pseudoholomorphicDisc_sub_sub_le hK₂ hK0 hKK
  obtain ⟨t₄, ht₄, h₄⟩ := exists_pos_forall_pseudoholomorphicDisc_eq_smul hK₂ hK0 hKK
  obtain ⟨t, ht, hle⟩ : ∃ t > 0, t ≤ t₁ ∧ t ≤ t₂ ∧ t ≤ t₃ ∧ t ≤ t₄ ∧ t ≤ ε :=
    ⟨min t₁ (min t₂ (min t₃ (min t₄ ε))), by positivity, by simp⟩
  refine ⟨t / 2, by positivity,
    pseudoholomorphicDisc (Floer.graphStructure (graphFibre J u A) (graphForm u A)) t,
    h₁ t ⟨ht, hle.1⟩, pseudoholomorphicDisc_apply_zero _ _, fun z ↦ ?_,
    fun ξ hξ ↦ ⟨(h₂ t ⟨ht, hle.2.1⟩ ξ hξ).2.1, (h₂ t ⟨ht, hle.2.1⟩ ξ hξ).2.2.1⟩,
    h₃ t ⟨ht, hle.2.2.1⟩⟩
  rw [h₄ t ⟨ht, hle.2.2.2.1⟩ (WithLp.toLp 2 (2⁻¹, 0)) (by rw [WithLp.norm_toLp_fst]; norm_num)
    fun w hw ↦ ?_]
  · rw [WithLp.ext_iff, Prod.ext_iff]
    simp [div_eq_mul_inv]
  · have hw' : w * 2⁻¹ ∈ ball (0 : ℂ) ε := by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff, norm_mul]
      norm_num
      linarith [hle.2.2.2.2]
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

/-- The perturbation of `u` obtained by applying `graphMap u A` to the discs `W` of Gromov's
structure through the origin. -/
private theorem exists_perturbation_of_discs {U : Set ℂ} (hu : ContDiffAt ℝ 4 u 0) (hU : U ∈ 𝓝 0)
    (hK : ∀ z ∈ U, ∀ z' ∈ U, ‖A.symm (u z) - A.symm (u z')‖ ≤ ‖z - z'‖) {t : ℝ} (ht : 0 < t)
    {W : WithLp 2 (ℂ × G) → ℂ → WithLp 2 (ℂ × G)}
    (hWC : ContDiffOn ℝ 1 (uncurry W) (ball 0 1 ×ˢ ball 0 t)) (hW0 : ∀ ξ, W ξ 0 = 0)
    (hWline : ∀ z, W (WithLp.toLp 2 (2⁻¹, 0)) z = WithLp.toLp 2 (z / 2, 0))
    (hW : ∀ ξ, ‖ξ‖ ≤ 1 → fderiv ℝ (W ξ) 0 1 = ξ ∧ ∀ z ∈ ball (0 : ℂ) t,
      fderiv ℝ (W ξ) z 1 + Floer.graphStructure (graphFibre J u A) (graphForm u A) (W ξ z)
        (fderiv ℝ (W ξ) z I) = 0)
    (hWsub : ∀ ξ ξ', ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) t,
      ‖W ξ z - W ξ' z - z • (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ * ‖z‖) :
    ∃ r > 0, ∃ Φ : V → ℂ → V,
      ContDiffOn ℝ 1 (uncurry Φ) (ball 0 r ×ˢ ball 0 r) ∧ (∀ z, Φ 0 z = u z) ∧
      ∀ v ∈ ball (0 : V) r, Φ v 0 = u 0 ∧ fderiv ℝ (Φ v) 0 1 = fderiv ℝ u 0 1 + v ∧
        (∀ z ∈ ball (0 : ℂ) r, fderiv ℝ (Φ v) z 1 + J (Φ v z) (fderiv ℝ (Φ v) z I) = 0) ∧
        ∀ v' ∈ ball (0 : V) r, ∀ z ∈ ball (0 : ℂ) r, 3 / 4 * ‖A.symm (v - v')‖ * ‖z‖ ≤
          ‖(A.symm : V →L[ℝ] G)‖ * ‖Φ v z - Φ v' z‖ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hu.of_le (m := 1) (by norm_num)).eventually (by simp)).and hU)
  obtain ⟨r, hr, hrt, hrε, hra⟩ := exists_radius (norm_nonneg (A.symm : V →L[ℝ] G)) ht hε
  have h0r : (0 : V) ∈ ball (0 : V) r := mem_ball_self hr
  have hξ {v} (hv : v ∈ ball (0 : V) r) : ‖graphJet A v‖ < 1 := norm_graphJet_lt hra hv
  have hz2 {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : 2 * z ∈ ball (0 : ℂ) t := by
    rw [mem_ball_zero_iff] at hz ⊢
    simpa using (by linarith : 2 * ‖z‖ < t)
  -- The projection of each disc to `ℂ` stays in the ball on which `u` is controlled.
  have hWε {v} (hv : v ∈ ball (0 : V) r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      (W (graphJet A v) (2 * z)).fst ∈ ball (0 : ℂ) ε := by
    have h := norm_fst_disc_le hra (by simp [hWline]) hv
      (hWsub _ _ (hξ hv).le (hξ h0r).le _ (hz2 hz))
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
  · rintro ⟨v, z⟩ ⟨hv, hz⟩
    have hJet : ContDiff ℝ 1 (graphJet A) :=
      WithLp.contDiff_toLp.comp (contDiff_const.prodMk (contDiff_const.smul A.symm.contDiff))
    have h := (hWC' hv hz).comp (v, z) (f := fun p : V × ℂ ↦ (graphJet A p.1, 2 * p.2))
      ((hJet.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffAt
    exact (((hball _ (hWε hv hz)).1.comp (v, z)
      ((WithLp.fstL 2 ℝ ℂ G).contDiff.contDiffAt.comp (v, z) h)).add
      (A.contDiff.contDiffAt.comp (v, z)
        ((WithLp.sndL 2 ℝ ℂ G).contDiff.contDiffAt.comp (v, z) h))).contDiffWithinAt
  · simp [graphJet_zero, hWline, graphMap]
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    rw [fderiv_graphMap_comp_apply (hdW hv h0) (hdu hv h0), mul_zero, hW0, (hW _ (hξ hv).le).1,
      graphDeriv_apply, smul_add, ← map_smul, ← map_smul]
    simp [graphJet]
  · have h := hWsub _ _ (hξ hv).le (hξ hv').le _ (hz2 hz)
    rw [norm_graphJet_sub, graphJet_sub] at h
    have := le_norm_graphMap_sub (hK _ (hball _ (hWε hv hz)).2 _ (hball _ (hWε hv' hz)).2) h
    rw [norm_smul, norm_mul, Complex.norm_ofNat, Real.norm_of_nonneg (by norm_num)] at this
    refine le_trans (le_of_eq ?_) this
    ring

end Family

/-- `TauCeti.exists_pos_exists_contDiffOn_uncurry_cauchyRiemann_perturbation` for discs centred at
the origin. -/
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
          c * ‖v - v'‖ * ‖z‖ ≤ ‖Φ v z - Φ v' z‖ := by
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
  obtain ⟨t, ht, W, hWC, hW0, hWline, hW, hWsub⟩ := exists_graphStructure_discs hJ hJJ hu hCR hA
  obtain ⟨r, hr, Φ, hΦ, hΦ0, h⟩ :=
    exists_perturbation_of_discs hu hU hAu ht hWC hW0 hWline hW hWsub
  set a := ‖(A.symm : V →L[ℝ] EuclideanSpace ℂ (Fin n))‖
  set b := ‖(A : EuclideanSpace ℂ (Fin n) →L[ℝ] V)‖
  refine ⟨r, hr, 3 / 4 / ((a + 1) * (b + 1)), by positivity, Φ, hΦ, hΦ0, fun v hv ↦
    ⟨(h v hv).1, (h v hv).2.1, (h v hv).2.2.1, fun v' hv' z hz ↦ ?_⟩⟩
  have h₁ := (h v hv).2.2.2 v' hv' z hz
  have h₂ : ‖v - v'‖ ≤ (b + 1) * ‖A.symm (v - v')‖ := by
    calc ‖v - v'‖ = ‖A (A.symm (v - v'))‖ := by rw [A.apply_symm_apply]
      _ ≤ b * ‖A.symm (v - v')‖ :=
        (A : EuclideanSpace ℂ (Fin n) →L[ℝ] V).le_opNorm _
      _ ≤ _ := by gcongr; linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc 3 / 4 * ‖v - v'‖ * ‖z‖ ≤ 3 / 4 * ((b + 1) * ‖A.symm (v - v')‖) * ‖z‖ := by gcongr
    _ = (b + 1) * (3 / 4 * ‖A.symm (v - v')‖ * ‖z‖) := by ring
    _ ≤ (b + 1) * ((a + 1) * ‖Φ v z - Φ v' z‖) := by
      have h₃ : a * ‖Φ v z - Φ v' z‖ ≤ (a + 1) * ‖Φ v z - Φ v' z‖ := by gcongr; linarith
      exact mul_le_mul_of_nonneg_left (h₁.trans h₃) (by positivity)
    _ = _ := by ring

/-- **Perturbing a pseudoholomorphic disc through pseudoholomorphic discs.** Let `J` be a field of
real endomorphisms of a finite-dimensional real normed space `V`, of class `C³` near `u(a)`, with
`J(x)² = -1` near `u(a)`, and let `u : ℂ → V` be of class `C⁴` near `a` with
`∂ₛu + J(u) ∂ₜu = 0` near `a`; the derivative of `u` at `a` may vanish. Then for some `r, c > 0`
there are discs `Φ v` of radius `r` about `a`, for `‖v‖ < r`, jointly `C¹` in `v` and the point,
such that `Φ 0 = u`, each `Φ v` is `J`-holomorphic with centre `u(a)` and first jet `∂ₛu(a) + v`,
and `‖Φ v z - Φ v' z‖ ≥ c ‖v - v'‖ |z - a|`. -/
theorem exists_pos_exists_contDiffOn_uncurry_cauchyRiemann_perturbation {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {J : V → V →L[ℝ] V}
    {u : ℂ → V} {a : ℂ} (hJ : ContDiffAt ℝ 3 J (u a))
    (hJJ : ∀ᶠ x in 𝓝 (u a), ∀ v, J x (J x v) = -v) (hu : ContDiffAt ℝ 4 u a)
    (hCR : ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
    ∃ r > 0, ∃ c > 0, ∃ Φ : V → ℂ → V,
      ContDiffOn ℝ 1 (uncurry Φ) (ball 0 r ×ˢ ball a r) ∧ (∀ z, Φ 0 z = u z) ∧
      ∀ v ∈ ball (0 : V) r, Φ v a = u a ∧ fderiv ℝ (Φ v) a 1 = fderiv ℝ u a 1 + v ∧
        (∀ z ∈ ball a r, fderiv ℝ (Φ v) z 1 + J (Φ v z) (fderiv ℝ (Φ v) z I) = 0) ∧
        ∀ v' ∈ ball (0 : V) r, ∀ z ∈ ball a r,
          c * ‖v - v'‖ * ‖z - a‖ ≤ ‖Φ v z - Φ v' z‖ := by
  have hadd : Tendsto (fun z : ℂ ↦ z + a) (𝓝 0) (𝓝 a) := by
    have h : Continuous fun z : ℂ ↦ z + a := by fun_prop
    simpa using h.tendsto 0
  obtain ⟨r, hr, c, hc, Φ, hΦ, hΦ0, h⟩ := exists_perturbation_zero (J := J)
    (u := fun z ↦ u (z + a)) (by simpa using hJ) (by simpa using hJJ)
    (ContDiffAt.comp (0 : ℂ) (by simpa using hu) (contDiffAt_id.add contDiffAt_const))
    ((hadd.eventually hCR).mono fun z hz ↦ by simpa only [fderiv_comp_add_right] using hz)
  have hsub {z : ℂ} (hz : z ∈ ball a r) : z - a ∈ ball (0 : ℂ) r := by
    rwa [mem_ball_zero_iff, ← dist_eq_norm]
  refine ⟨r, hr, c, hc, fun v z ↦ Φ v (z - a), ?_, fun z ↦ by simp [hΦ0], fun v hv ↦ ?_⟩
  · exact hΦ.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun p hp ↦ ⟨hp.1, hsub hp.2⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h v hv
    refine ⟨by simpa using h₁, ?_, fun z hz ↦ ?_, fun v' hv' z hz ↦ h₄ v' hv' _ (hsub hz)⟩
    · simpa [sub_eq_add_neg, fderiv_comp_add_right] using h₂
    · simpa only [sub_eq_add_neg, fderiv_comp_add_right] using h₃ _ (hsub hz)

end TauCeti
