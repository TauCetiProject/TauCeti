/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.ModTwo
public import TauCeti.AlgebraicTopology.DGLocalSystem.ViterboTwist.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.StiefelWhitney

/-!
# The Viterbo twist of a manifold

Let `M` be a `C¹` manifold of dimension `d`, modelled on `E`, with a continuous Riemannian
metric `g`. We construct `η₀` without assuming compactness. For `M` closed, the degree-zero twist
of the Viterbo isomorphism with DG coefficients for the cotangent
bundle of `M` (Barraud–Damian–Humilière–Oancea, §§1.5 and 4.1) is the rank-one local system

`η₀ = σ ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})`

on the free loop space `𝓛M`, where a loop `Λ` of free loops acts on `σ` by the sign
`(-1) ^ ⟨w₂(TM), a⟩` for the class `a ∈ H₂(M; ℤ)` of the torus it sweeps out. It is the twist
`TauCeti.RankOneLocalSystem.viterboTwist` of the additive map `c = ⟨w₂(TM), ρ -⟩ : H₂(M; ℤ) → ℤ/2`,
the evaluation (`TopCat.modTwoKronecker`) of the second Stiefel–Whitney class of the tangent
bundle (`TauCeti.tangentStiefelWhitneyClass`) on the reductions modulo two of integral classes
(`TauCeti.RankOneLocalSystem.tangentViterboTwist`). The Stiefel–Whitney class, and so the twist,
is computed with the metric `g`, but does not depend on it: any two continuous Riemannian metrics
give the same `w₂(TM)` (`TauCeti.tangentStiefelWhitneyClass_eq`), hence the same twist
(`TauCeti.RankOneLocalSystem.tangentViterboTwist_eq`), so `η₀` involves no choice of metric.

* A loop `Λ` of free loops acts on `η₀` by `(-1) ^ ⟨w₂(TM), ρ a⟩` times its action on the
  orientation part, `a` its torus class
  (`TauCeti.RankOneLocalSystem.tangentViterboTwist_ρ_apply`).
* Along the constant loops the twist is the orientation local system, `i_M^* η₀ = o_M`
  (`TauCeti.RankOneLocalSystem.pullback_constMap_tangentViterboTwist`). It is trivial along the
  rotation of every loop, it is its own inverse, and it is defined over `ℤ`
  (`TauCeti.RankOneLocalSystem.tangentViterboTwist_ρ_rotationLoop`,
  `TauCeti.RankOneLocalSystem.inv_tangentViterboTwist`,
  `TauCeti.RankOneLocalSystem.mapRingHom_tangentViterboTwist`).
* When `w₂(TM) = 0` the sign `σ` is trivial and `η₀` is its orientation part
  (`TauCeti.RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist`). This is so in
  dimension at most one
  (`TauCeti.RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist_of_finrank_lt_two`)
  and when the tangent bundle has a continuous orthonormal frame
  (`RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist_of_linearIsometryEquiv`).
* On an orientable manifold the twist is trivial exactly when `w₂(TM)` vanishes on the reductions
  of the torus classes, or `2 = 0` in the coefficients
  (`TauCeti.HomologicalOrientation.tangentViterboTwist_eq_one_iff`). In particular it is trivial
  on an orientable manifold with `w₂(TM) = 0`, for instance an orientable spin manifold
  (`TauCeti.HomologicalOrientation.tangentViterboTwist_eq_one`).

## Main definitions

* `TauCeti.RankOneLocalSystem.tangentViterboTwist R hd g γ`: the degree-zero Viterbo twist `η₀`
  of `M` on the free loop space based at `γ`.

## Main results

* `TauCeti.RankOneLocalSystem.tangentViterboTwist_eq`: `η₀` does not depend on the metric.
* `TauCeti.RankOneLocalSystem.tangentViterboTwist_ρ_apply`: the action of a loop of free loops.
* `TauCeti.RankOneLocalSystem.pullback_constMap_tangentViterboTwist`: `i_M^* η₀ = o_M`.
* `TauCeti.RankOneLocalSystem.tangentViterboTwist_eq_viterboOrientationTwist`: if `w₂(TM) = 0`,
  then `η₀` is its orientation part.
* `TauCeti.HomologicalOrientation.tangentViterboTwist_eq_one_iff`,
  `TauCeti.HomologicalOrientation.tangentViterboTwist_eq_one`: on an orientable manifold `η₀` is
  trivial exactly when `w₂(TM)` vanishes on the torus classes or `2 = 0`, in particular when
  `w₂(TM) = 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, EMS (2015), §§5–6.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold

namespace TauCeti

open MooreFreeLoopSpace

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {d : ℕ} (R : Type*) [CommRing R] (hd : finrank ℝ E = d)
  (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type))

namespace RankOneLocalSystem

/-- The **degree-zero Viterbo twist** `η₀ = σ ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})` of a
`C¹` manifold `M` on its free loop space, based at a free loop `γ`: the Viterbo twist of the
pairing `⟨w₂(TM), ρ -⟩ : H₂(M; ℤ) → ℤ/2` of the second Stiefel–Whitney class of the tangent
bundle, computed with the continuous Riemannian metric `g`, with integral classes. -/
def tangentViterboTwist (γ : MooreFreeLoopSpace M) :
    RankOneLocalSystem (MooreFreeLoopSpace M) γ R :=
  viterboTwist R hd ((TopCat.of M).modTwoKronecker 2 (tangentStiefelWhitneyClass g 2)) γ

variable {R}

theorem tangentViterboTwist_def (γ : MooreFreeLoopSpace M) :
    tangentViterboTwist R hd g γ =
      viterboTwist R hd ((TopCat.of M).modTwoKronecker 2 (tangentStiefelWhitneyClass g 2)) γ :=
  (rfl)

/-- **The Viterbo twist of a manifold does not depend on the metric**: any two continuous
Riemannian metrics `g` and `h` on `TM` give the same twist, since they give the same `w₂(TM)`. -/
theorem tangentViterboTwist_eq
    (h : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type))
    (γ : MooreFreeLoopSpace M) : tangentViterboTwist R hd g γ = tangentViterboTwist R hd h γ := by
  rw [tangentViterboTwist_def, tangentViterboTwist_def, tangentStiefelWhitneyClass_eq g h]

/-- **The action on the Viterbo twist of a manifold**: a Moore loop `Λ` of free loops acts by
`(-1) ^ ⟨w₂(TM), ρ a⟩`, read in `Rˣ`, times its action on the orientation part, where `a` is the
torus class of `Λ` and `ρ a` its reduction modulo two. -/
theorem tangentViterboTwist_ρ_apply (γ : MooreFreeLoopSpace M)
    (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (tangentViterboTwist R hd g γ).ρ Λ =
      Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^
        (TopCat.of M).modTwoKronecker 2 (tangentStiefelWhitneyClass g 2)
          (γ.torusClassHom (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ)))) *
        (viterboOrientationTwist R hd γ).ρ Λ := by
  rw [tangentViterboTwist_def, viterboTwist_ρ_apply, torusSign_ρ_apply]

/-- **Along the constant loops the Viterbo twist of a manifold is its orientation local system**,
`i_M^* η₀ = o_M`. -/
@[simp]
theorem pullback_constMap_tangentViterboTwist (x : M) :
    pullback (constMap M) (constMap_apply x) (tangentViterboTwist R hd g (const x)) =
      orientation R hd x :=
  pullback_constMap_viterboTwist hd _ x

/-- **The Viterbo twist of a manifold is trivial along the rotation of every loop.** -/
@[simp]
theorem tangentViterboTwist_ρ_rotationLoop (γ : MooreFreeLoopSpace M) :
    (tangentViterboTwist R hd g γ).ρ γ.rotationLoop = 1 :=
  viterboTwist_ρ_rotationLoop hd _ γ

/-- **The Viterbo twist of a manifold is its own inverse.** -/
@[simp]
theorem inv_tangentViterboTwist (γ : MooreFreeLoopSpace M) :
    (tangentViterboTwist R hd g γ)⁻¹ = tangentViterboTwist R hd g γ :=
  inv_viterboTwist hd _ γ

/-- **The Viterbo twist of a manifold is defined over `ℤ`**: extending its coefficients along a
ring homomorphism `φ : R →+* R'` gives the twist with coefficients in `R'`. -/
@[simp]
theorem mapRingHom_tangentViterboTwist {R' : Type*} [CommRing R'] (φ : R →+* R')
    (γ : MooreFreeLoopSpace M) :
    mapRingHom φ (tangentViterboTwist R hd g γ) = tangentViterboTwist R' hd g γ :=
  mapRingHom_viterboTwist hd _ φ γ

/-- **If `w₂(TM) = 0`, the Viterbo twist of `M` is its orientation part**: the sign `σ` is
trivial. -/
theorem tangentViterboTwist_eq_viterboOrientationTwist (h : tangentStiefelWhitneyClass g 2 = 0)
    (γ : MooreFreeLoopSpace M) : tangentViterboTwist R hd g γ = viterboOrientationTwist R hd γ := by
  rw [tangentViterboTwist_def, h, map_zero, viterboTwist_zero]

/-- **In dimension at most one the Viterbo twist is its orientation part**, since `w₂(TM)`
vanishes above the dimension. -/
theorem tangentViterboTwist_eq_viterboOrientationTwist_of_finrank_lt_two (h : finrank ℝ E < 2)
    (γ : MooreFreeLoopSpace M) : tangentViterboTwist R hd g γ = viterboOrientationTwist R hd γ :=
  tangentViterboTwist_eq_viterboOrientationTwist hd g
    (tangentStiefelWhitneyClass_eq_zero_of_finrank_lt g h) γ

/-- **On a manifold whose tangent bundle has a continuous orthonormal frame, the Viterbo twist is
its orientation part**, since `w₂(TM) = 0`. -/
theorem tangentViterboTwist_eq_viterboOrientationTwist_of_linearIsometryEquiv {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : ∀ x : M, WithFiberMetric g x ≃ₗᵢ[ℝ] F)
    (hΦ : Continuous fun v : TotalSpace E (WithFiberMetric g) ↦ Φ v.proj v.snd)
    (γ : MooreFreeLoopSpace M) : tangentViterboTwist R hd g γ = viterboOrientationTwist R hd γ :=
  tangentViterboTwist_eq_viterboOrientationTwist hd g
    (tangentStiefelWhitneyClass_eq_zero_of_linearIsometryEquiv g Φ hΦ two_ne_zero) γ

end RankOneLocalSystem

namespace HomologicalOrientation

open RankOneLocalSystem

variable {R}

/-- **On an orientable manifold the Viterbo twist is trivial exactly when `w₂(TM)` vanishes on the
reductions modulo two of the torus classes at `γ`, or `2 = 0` in `R`.** -/
theorem tangentViterboTwist_eq_one_iff (o : HomologicalOrientation M E d)
    (γ : MooreFreeLoopSpace M) :
    tangentViterboTwist R hd g γ = 1 ↔
      (∀ a, (TopCat.of M).modTwoKronecker 2 (tangentStiefelWhitneyClass g 2)
        (γ.torusClassHom (Additive.ofMul a)) = 0) ∨ (2 : R) = 0 := by
  rw [tangentViterboTwist_def, o.viterboTwist_eq_one_iff]

/-- **On an orientable manifold with `w₂(TM) = 0` the Viterbo twist is trivial**, for instance on
an orientable spin manifold. -/
theorem tangentViterboTwist_eq_one (o : HomologicalOrientation M E d)
    (h : tangentStiefelWhitneyClass g 2 = 0) (γ : MooreFreeLoopSpace M) :
    tangentViterboTwist R hd g γ = 1 := by
  rw [tangentViterboTwist_eq_viterboOrientationTwist hd g h, o.viterboOrientationTwist_eq_one R hd]

end HomologicalOrientation

end TauCeti
