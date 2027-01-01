/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RealProjectiveSpace
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Einstein.Covering
import TauCeti.Geometry.Sphere.Connected

/-!
# Backward reduced volume of spherical quotients

The backward reduced-volume limit for a finite smooth isometric quotient of the round
unit sphere is the sphere's limiting density divided by the degree. The Einstein limit
is applied on the quotient, so the degree enters through the reference volume.
At finite backward times the sphere's reduced volume divided by the same degree is
a lower bound for the quotient's reduced volume.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 1 and 6–7.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {G : Type*} [Group G] [Finite G]

local notation "S" => sphere (0 : E) 1
local notation "c" => ((n : ℝ) - 1)
local notation "gS" => ContMDiffRiemannianMetric.ofLE (m := ∞)
  (sphereRoundMetric (E := E) (n := n)) le_top

section Cover

variable [MulAction G (sphere (0 : E) 1)]
  {Q : Type*} [TopologicalSpace Q] [T2Space Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
  [IsManifold (𝓡 n) ∞ Q] [LindelofSpace Q] {q : sphere (0 : E) 1 → Q}
  {gQ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : Q ↦ TangentSpace (𝓡 n) x)}
  (hcover : IsQuotientCoveringMap q G)
  (hinner : ∀ (x : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) x),
    gQ.inner (q x) (mfderiv (𝓡 n) (𝓡 n) q x v) (mfderiv (𝓡 n) (𝓡 n) q x w) = inner ℝ v w)

include hcover hinner in
/-- If the round unit `n`-sphere, `n ≥ 2`, gives a finite locally isometric quotient cover,
the backward reduced-volume limit for the quotient's shrinking metric is
`((n - 1) / (2 π e))^(n / 2)` times the volume of the sphere divided by the covering degree.
The terminal time is before extinction. -/
theorem _root_.IsQuotientCoveringMap.tendsto_reducedVolume_einsteinFlow_atTop_of_sphere
    (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ((∞ : ℕ∞ω) + 1) q)
    (hn : 2 ≤ n)
    {T : ℝ} (hT : 2 * c * T < 1) (p : Q) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    Tendsto (fun τ ↦ TauCeti.Manifold.reducedVolume (𝓡 n) (gQ.einsteinFlow c)
      {t | 2 * c * t < 1} T p τ) atTop
      (𝓝 (ENNReal.ofReal ((c / (2 * Real.pi * Real.exp 1)) ^ ((n : ℝ) / 2)) *
        (riemannianVolume (𝓡 n) (WithMetric gS) univ / Nat.card G))) := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  let _ : CompactSpace Q := hcover.surjective.compactSpace hcover.continuous
  let _ : ConnectedSpace S := Subtype.connectedSpace
    (isConnected_sphere_of_one_le (E := E) (n := n) (by omega))
  let _ : PreconnectedSpace Q := hcover.surjective.denseRange.preconnectedSpace hcover.continuous
  have hc : 0 < c := sub_pos.2 (by exact_mod_cast (show 1 < n by omega))
  have hcurv := isConstantCurvatureTensor_of_sphere hinner hcover.surjective hf
  have hlim := hcover.tendsto_reducedVolume_einsteinFlow_atTop_div_card hf
    (g := gQ) (fun y ↦ by simpa only [finrank_euclideanSpace_fin, mul_one] using
      hcurv.ricciTensor_eq_smul_inner y) hc hT p
  have hvol := congrArg (fun g ↦ riemannianVolume (𝓡 n) (WithMetric g) univ)
    (pullback_eq_sphereRoundMetric hinner hf)
  dsimp only at hvol hlim ⊢
  simpa only [finrank_euclideanSpace_fin, hvol] using hlim

include hcover hinner in
/-- At each backward time, the reduced volume of the round sphere's Einstein family divided
by the covering degree is at most the reduced volume of the quotient's Einstein family at the
image basepoint. -/
theorem _root_.IsQuotientCoveringMap.reducedVolume_einsteinFlow_sphereRoundMetric_div_card_le
    (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ((∞ : ℕ∞ω) + 1) q)
    {T : ℝ} (p : S) (τ : ℝ) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    TauCeti.Manifold.reducedVolume (𝓡 n) ((gS).einsteinFlow c) {t | 2 * c * t < 1} T p τ /
      Nat.card G ≤
      TauCeti.Manifold.reducedVolume (𝓡 n) (gQ.einsteinFlow c) {t | 2 * c * t < 1} T (q p) τ := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  have hle := hcover.reducedVolume_einsteinFlow_pullback_div_card_le hf
    (g := gQ) («c» := c) («S» := {t | 2 * c * t < 1}) (T := T) p τ
  simpa only [pullback_eq_sphereRoundMetric hinner hf] using hle

end Cover

section Sphere

variable [MulAction G (sphere (0 : E) 1)]
  (h : ∀ (a : G) (x : sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) x),
    inner ℝ (mfderiv (𝓡 n) (𝓡 n) (a • ·) x u) (mfderiv (𝓡 n) (𝓡 n) (a • ·) x v) =
      inner ℝ u v)

variable [IsCancelSMul G (sphere (0 : E) 1)]
  [ContMDiffConstSMul (𝓡 n) ∞ G (sphere (0 : E) 1)]

/-- For the shrinking round sphere and any finite free smooth isometric quotient,
the sphere's reduced volume divided by the covering degree bounds the quotient's
reduced volume from below at each backward time. -/
theorem reducedVolume_einsteinFlow_sphereRoundMetric_div_card_le_sphereRoundQuotientMetric
    {T : ℝ} (p : S) (τ : ℝ) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    letI : ContinuousConstSMul G S :=
      ⟨fun a ↦ (contMDiff_const_smul (I := 𝓡 n) (n := ∞) a).continuous⟩
    TauCeti.Manifold.reducedVolume (𝓡 n) ((gS).einsteinFlow c) {t | 2 * c * t < 1} T p τ /
      Nat.card G ≤ TauCeti.Manifold.reducedVolume (𝓡 n)
        ((sphereRoundQuotientMetric h).einsteinFlow c) {t | 2 * c * t < 1} T
        (Quotient.mk (MulAction.orbitRel G S) p) τ := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  let _ : ContinuousConstSMul G S :=
    ⟨fun a ↦ (contMDiff_const_smul (I := 𝓡 n) (n := ∞) a).continuous⟩
  have hcover := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := S)
  exact hcover.reducedVolume_einsteinFlow_sphereRoundMetric_div_card_le
    (sphereRoundQuotientMetric_inner_mfderiv h)
    (by simpa using (isLocalDiffeomorph_quotientMk (I := 𝓡 n) (n := ∞) (G := G) (M := S)))
    (T := T) p τ

/-- The backward reduced-volume limit of a shrinking round spherical quotient is the round
sphere density divided by the covering degree. The terminal time is before extinction. -/
theorem tendsto_reducedVolume_einsteinFlow_sphereRoundQuotientMetric_atTop (hn : 2 ≤ n)
    {T : ℝ} (hT : 2 * c * T < 1) (p : MulAction.orbitRel.Quotient G S) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    letI : ContinuousConstSMul G S :=
      ⟨fun a ↦ (contMDiff_const_smul (I := 𝓡 n) (n := ∞) a).continuous⟩
    Tendsto (fun τ ↦ TauCeti.Manifold.reducedVolume (𝓡 n)
      ((sphereRoundQuotientMetric h).einsteinFlow c) {t | 2 * c * t < 1} T p τ) atTop
      (𝓝 (ENNReal.ofReal ((c / (2 * Real.pi * Real.exp 1)) ^ ((n : ℝ) / 2)) *
        (riemannianVolume (𝓡 n) (WithMetric gS) univ / Nat.card G))) := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  let _ : ContinuousConstSMul G S :=
    ⟨fun a ↦ (contMDiff_const_smul (I := 𝓡 n) (n := ∞) a).continuous⟩
  have hcover := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := S)
  exact hcover.tendsto_reducedVolume_einsteinFlow_atTop_of_sphere
    (sphereRoundQuotientMetric_inner_mfderiv h)
    (by simpa using (isLocalDiffeomorph_quotientMk (I := 𝓡 n) (n := ∞) (G := G) (M := S)))
    hn hT p

end Sphere

namespace RealProjectiveSpace

variable {n : ℕ}

local notation "Ambient" => EuclideanSpace ℝ (Fin (n + 1))
local notation "cP" => ((n : ℝ) - 1)

local instance (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Half the sphere's reduced volume bounds the reduced volume of the shrinking round projective
space from below at every backward time. -/
theorem reducedVolume_einsteinFlow_sphereRoundMetric_div_two_le_roundMetric
    {T : ℝ} (p : sphere (0 : Ambient) 1) (τ : ℝ) :
    TauCeti.Manifold.reducedVolume (𝓡 n) (((sphereRoundMetric (E := Ambient) (n := n)).ofLE
      (m := ∞) le_top).einsteinFlow cP) {t | 2 * cP * t < 1} T p τ / 2 ≤
      TauCeti.Manifold.reducedVolume (𝓡 n) ((roundMetric n).einsteinFlow cP)
        {t | 2 * cP * t < 1} T (mk n p) τ := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_units_int, Nat.cast_ofNat] using
    (isQuotientCoveringMap_mk n).reducedVolume_einsteinFlow_sphereRoundMetric_div_card_le
      (roundMetric_inner_mfderiv_mk n) (isLocalDiffeomorph_mk n _) (T := T) p τ

/-- The backward reduced-volume limit of the round real projective model is half the
corresponding sphere density. -/
theorem tendsto_reducedVolume_einsteinFlow_roundMetric_atTop (hn : 2 ≤ n)
    {T : ℝ} (hT : 2 * cP * T < 1) (p : RealProjectiveSpace n) :
    Tendsto (fun τ ↦ TauCeti.Manifold.reducedVolume (𝓡 n) ((roundMetric n).einsteinFlow cP)
      {t | 2 * cP * t < 1} T p τ) atTop
      (𝓝 (ENNReal.ofReal ((cP / (2 * Real.pi * Real.exp 1)) ^ ((n : ℝ) / 2)) *
        (riemannianVolume (𝓡 n) (WithMetric ((sphereRoundMetric (E := Ambient) (n := n)).ofLE
          (m := ∞) le_top)) univ / 2))) := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_units_int, Nat.cast_ofNat] using
    (isQuotientCoveringMap_mk n).tendsto_reducedVolume_einsteinFlow_atTop_of_sphere
      (roundMetric_inner_mfderiv_mk n) (isLocalDiffeomorph_mk n _) hn hT p

end RealProjectiveSpace

end TauCeti
