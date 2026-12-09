/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# The disc charge of the cutoff current along a smooth map

Let `(V, J, ∇)` be a Hermitian line over a manifold `M`, for instance the twisting line `E` of a
`Spinᶜ` structure on a four-manifold, `α` a smooth section and `Θ = d(χ(|α|²) τ) - f` its cutoff
current (`CovariantDerivative.cutoffCurrent`). Taubes's framed charges are the integrals of `Θ`
over discs mapped into `M`, which need not be embedded. This file computes them by pulling the
Hermitian line back to the source surface.

* **Naturality.** For a smooth map `f : N → M`, the cutoff current of the pulled-back Hermitian
  line `f*V` (`CovariantDerivative.IsHermitianLine.pullback`) and the pulled-back section `α ∘ f`
  is the pullback of the cutoff current:

  `Θ_{f^*∇}(α ∘ f) = f^* Θ_∇(α)`

  (`CovariantDerivative.IsHermitianLine.cutoffCurrent_pullback`). The cutoff phase form pulls back
  pointwise (`CovariantDerivative.cutoffPhaseForm_pullback`), pullback commutes with the exterior
  derivative, and the curvature form pulls back
  (`CovariantDerivative.IsHermitianLine.lineCurvatureForm_pullback`).
* **The disc charge.** On an oriented surface `N`, the disc charge of the cutoff current of `f*V`
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree`)
  is therefore the integral of `f^*Θ`: if `α` has no zero and `χ(|α|²) = 1` on the image under `f`
  of the boundary annulus of a disc in `N`, then

  `∫ ψ f^*Θ = 2π deg d`,

  where `d` is the winding loop of `α ∘ f` along the boundary circle, read in a unit frame of `V`
  along `f`
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree`).
  So a disc whose charge does not vanish meets the zeros of `α`
  (`CovariantDerivative.IsHermitianLine.`
  `exists_eq_zero_of_integralTopForm_smul_mpullback_cutoffCurrent_ne_zero`).

In Taubes's analysis of Seiberg–Witten solutions at large parameter `r`, these integers
`(2π)⁻¹ ∫ σ^*Θ` of discs `σ` in the four-manifold are the framed charges from which the limiting
pseudoholomorphic curve is reconstructed; the computation here makes them integers for every
smooth disc map, embedded or not, and places a zero of `α` in every disc of nonzero charge.

## Main results

* `CovariantDerivative.IsHermitianLine.cutoffCurrent_pullback`: the cutoff current is natural
  under pullback along smooth maps.
* `CovariantDerivative.IsHermitianLine.`
  `integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree`:
  the charge of a disc mapped into `M` is `2π` times the boundary winding number.
* `CovariantDerivative.IsHermitianLine.`
  `exists_eq_zero_of_integralTopForm_smul_mpullback_cutoffCurrent_ne_zero`:
  a disc of nonzero charge meets the zeros of `α`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5–§6 (Proposition 5.6 and Lemma 6.2).
-/

public section

open Bundle Filter Set TauCeti
open Metric Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ F V]
  [FiniteDimensional ℝ EN] [T2Space N] [IsManifold IN ∞ N] in
/-- **The cutoff phase form of a pulled-back section is the pulled-back cutoff phase form.** For a
smooth map `f`, the cutoff phase form of `α ∘ f` for the pullback connection on `f*V` and the
field `J ∘ f` is `f^*(χ(|α|²) τ)`. -/
theorem cutoffPhaseForm_pullback {α : Π x : M, V x} (hα : MDiff (T% α))
    (f : C^∞⟮IN, N; I, M⟯) (χ : ℝ → ℝ) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).cutoffPhaseForm (fun y ↦ J (f y)) χ
        (fun y ↦ α (f y)) =
      mpullback IN I f (cov.cutoffPhaseForm J χ α) := by
  funext y
  ext v
  -- The fibres of `f*V` are those of `V` by definition, which `rw` cannot see through on the
  -- pullback side, so its defining equation is applied first and both sides are then equal terms.
  refine (cutoffPhaseForm_apply _ _ _ _ _ _).trans ?_
  rw [mpullback_apply, cutoffPhaseForm_apply, ← phaseForm_pullback_comp J f (hα (f y))]
  rfl

namespace IsHermitianLine

variable [ContMDiffCovariantDerivative cov ∞]

/-- **The cutoff current is natural**: for a smooth map `f`, the cutoff current of the pulled-back
Hermitian line `f*V` and the pulled-back section `α ∘ f` is the pullback `f^*Θ` of the cutoff
current of `α`. -/
theorem cutoffCurrent_pullback (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (f : C^∞⟮IN, N; I, M⟯) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).cutoffCurrent (fun y ↦ J (f y)) χ
        (fun y ↦ α (f y)) =
      mpullback IN I f (cov.cutoffCurrent J χ α) := by
  have hτ := (isSmoothForm_def ∞ _).mp
    (isSmoothForm_cutoffPhaseForm (cov := cov) hL.contMDiff hα hχ hχ₀)
  have hΘ : cov.cutoffCurrent J χ α =
      mextDeriv (cov.cutoffPhaseForm J χ α) - cov.lineCurvatureForm J :=
    funext fun x ↦ cutoffCurrent_apply χ α x
  funext y
  refine (cutoffCurrent_apply _ _ y).trans ?_
  rw [cutoffPhaseForm_pullback (hα.mdifferentiable (by simp)) f χ,
    ← mpullback_mextDeriv_at ((f.contMDiff y).of_le (by simp)) ((hτ (f y)).of_le (by simp)),
    hL.lineCurvatureForm_pullback f, hΘ, map_sub, Pi.sub_apply]

variable [SigmaCompactSpace N] [BoundarylessManifold IN N]

/-- **The disc charge along a smooth map.** Let `f : N → M` be a smooth map from an oriented
boundaryless surface into the base of a Hermitian line, and let `g` be an oriented parametrization
of a neighbourhood of `g (closedBall 0 b)` in `N`, `C²` on `closedBall 0 b`. Let `ψ` be a `C¹`
cutoff on `N` supported in `g (ball 0 b)` and equal to `1` on `g (closedBall 0 r)`, `α` a smooth
section and `χ` a smooth cutoff vanishing near `0`, such that on the image under `f ∘ g` of the
annulus `r ≤ ‖x‖ ≤ b`, `α` does not vanish and `χ(|α|²) = 1`. Let `e` be a smooth section of `V`
along `f`, of length one near `g (closedBall 0 b)`. Then the pulled-back cutoff current satisfies

`∫ ψ f^*Θ = 2π deg d`,

where `d` is the loop of coordinates `⟪e, α / |α|⟫ + i ⟪J e, α / |α|⟫` of `α ∘ f / |α ∘ f|` in the
frame `(e, J e)` along the circle of radius `r`. -/
theorem integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree
    (o : Manifold.Orientation IN N (Fin 2)) (hL : cov.IsHermitianLine J) (f : C^∞⟮IN, N; I, M⟯)
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → N}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g x)
    {r b : ℝ} (hr : 0 < r) (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U)
    (hg₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IN 2 g x)
    {ψ : N → ℝ} (hψ : ContMDiff IN 𝓘(ℝ) 1 ψ) (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1)
    (hψb : tsupport ψ ⊆ g '' ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, r ≤ ‖x‖ →
      α (f (g x)) ≠ 0 ∧ χ (‖α (f (g x))‖ ^ 2) = 1)
    {e : Π y : N, V (f y)}
    (he : ContMDiff IN (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F (E := V) (f y) (e y)))
    {W : Set N} (hW : IsOpen W) (hbW : g '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1)
    (d : C(Circle, Circle))
    (hd : ∀ (ζ : Circle) (y : N), y = g (Complex.orthonormalBasisOneI.repr (r * ζ)) →
      (d ζ : ℂ) = inner ℝ (e y) (‖α (f y)‖⁻¹ • α (f y)) +
        inner ℝ (J (f y) (e y)) (‖α (f y)‖⁻¹ • α (f y)) * Complex.I) :
    integralTopForm o (fun y ↦ ψ y • mpullback IN I f (cov.cutoffCurrent J χ α) y) =
      2 * π * Circle.degree d.toBasedLoop := by
  let αf : Π y, (ContinuousMap.ofClass f *ᵖ V) y := fun y ↦ α (f y)
  let ef : Π y, (ContinuousMap.ofClass f *ᵖ V) y := e
  have hαf : ContMDiff IN (IN.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := ContinuousMap.ofClass f *ᵖ V) y (αf y)) :=
    (Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).2
      ⟨contMDiff_id, by exact hα.comp f.contMDiff⟩
  -- Read in `V`, the sections `α ∘ f` and `e` of `f*V` are the given maps along `f`.
  have hef : ContMDiff IN (IN.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := ContinuousMap.ofClass f *ᵖ V) y (ef y)) :=
    (Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).2
      ⟨contMDiff_id, by exact he⟩
  rw [← hL.cutoffCurrent_pullback hα hχ hχ₀ f]
  exact (hL.pullback f).integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree o hg ho hr hbU
    hg₂ hψ hψr hψb (α := αf) hαf hχ hχ₀ hαr (e := ef) hef hW hbW he₁ d hd

/-- **A disc of nonzero charge along a smooth map meets the zeros of the section.** Under the
hypotheses of
`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree`
on `f`, `g`, `ψ`, `α` and `χ`, if `∫ ψ f^*Θ ≠ 0`, then `α ∘ f ∘ g` vanishes somewhere inside the
circle of radius `r`. -/
theorem exists_eq_zero_of_integralTopForm_smul_mpullback_cutoffCurrent_ne_zero
    (o : Manifold.Orientation IN N (Fin 2)) (hL : cov.IsHermitianLine J) (f : C^∞⟮IN, N; I, M⟯)
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → N}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g x)
    {r b : ℝ} (hr : 0 < r) (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U)
    (hg₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) IN 2 g x)
    {ψ : N → ℝ} (hψ : ContMDiff IN 𝓘(ℝ) 1 ψ) (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1)
    (hψb : tsupport ψ ⊆ g '' ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, r ≤ ‖x‖ →
      α (f (g x)) ≠ 0 ∧ χ (‖α (f (g x))‖ ^ 2) = 1)
    (hΘ : integralTopForm o (fun y ↦ ψ y • mpullback IN I f (cov.cutoffCurrent J χ α) y) ≠ 0) :
    ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r, α (f (g x)) = 0 := by
  let αf : Π y, (ContinuousMap.ofClass f *ᵖ V) y := fun y ↦ α (f y)
  have hαf : ContMDiff IN (IN.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := ContinuousMap.ofClass f *ᵖ V) y (αf y)) :=
    (Bundle.Pullback.contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).2
      ⟨contMDiff_id, by exact hα.comp f.contMDiff⟩
  rw [← hL.cutoffCurrent_pullback hα hχ hχ₀ f] at hΘ
  exact (hL.pullback f).exists_eq_zero_of_integralTopForm_smul_cutoffCurrent_ne_zero o hg ho hr
    hbU hg₂ hψ hψr hψb (α := αf) hαf hχ hχ₀ hαr hΘ

end IsHermitianLine

end CovariantDerivative
