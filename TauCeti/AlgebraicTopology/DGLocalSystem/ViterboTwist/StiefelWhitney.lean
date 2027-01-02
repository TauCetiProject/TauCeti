/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.ModTwo
public import TauCeti.AlgebraicTopology.DGLocalSystem.ViterboTwist.Basic
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric

/-!
# The Viterbo twist of the second Stiefel–Whitney class of the tangent bundle

Let `M` be a `C¹` manifold of dimension `d`, modelled on a real normed space `E` without
boundary, and `R` a commutative ring. The construction of `η₀` here does not require compactness.
For `M` closed, the Viterbo isomorphism with DG coefficients for the
cotangent bundle of `M` identifies symplectic homology with the homology of the free loop space
`𝓛M` twisted by the degree-zero rank-one local system

`η₀ = σ ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})`

of Barraud–Damian–Humilière–Oancea (§§1.5 and 4.1), where a loop of free loops `Λ` acts on `σ` by
`(-1) ^ ⟨w₂(TM), a⟩` for the class `a ∈ H₂(M; ℤ)` of the torus that `Λ` sweeps out. The twist
`TauCeti.RankOneLocalSystem.viterboTwist R hd c` is this local system for an arbitrary additive map
`c : H₂(M; ℤ) → ℤ/2` in place of the pairing with `w₂(TM)`. This file takes for `c` the pairing
`⟨w₂(TM), ρ -⟩` (`TopCat.modTwoKronecker`) of the second Stiefel–Whitney class of the tangent
bundle (`TauCeti.stiefelWhitneyClass`) with the reductions modulo two of integral classes, and so
constructs `η₀` itself (`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist`).

The Stiefel–Whitney classes are defined for bundles with fibre inner products. The tangent bundle
carries none of its own, so they are formed with a continuous Riemannian metric `g`, through the
copy `TauCeti.WithFiberMetric g` of the tangent bundle on which `g` is the inner product, and with
an auxiliary model space `V` for the projectivization, as for `TauCeti.stiefelWhitneyClass`. Such a
metric exists on every compact manifold (`TauCeti.nonempty_continuousRiemannianMetric`).

On top of the laws of `TauCeti.RankOneLocalSystem.viterboTwist`, which apply through
`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_def`:

* a loop of free loops acts by `(-1) ^ ⟨w₂(TM), ρ a⟩` times its action on the orientation part
  (`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_ρ_apply`), and trivially when it rotates
  a loop around itself (`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_ρ_rotationLoop`);
* the twist is its own inverse and is defined over `ℤ`
  (`TauCeti.RankOneLocalSystem.inv_stiefelWhitneyViterboTwist`,
  `TauCeti.RankOneLocalSystem.mapRingHom_stiefelWhitneyViterboTwist`);
* along the constant loops the twist is the orientation local system, `i_M^* η₀ = o_M`
  (`TauCeti.RankOneLocalSystem.pullback_constMap_stiefelWhitneyViterboTwist`);
* when `w₂(TM) = 0`, in particular in dimension at most one, where the tangent bundle has rank
  below two, the twist is its orientation part
  (`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_eq_viterboOrientationTwist`,
  `RankOneLocalSystem.stiefelWhitneyViterboTwist_eq_viterboOrientationTwist_of_finrank_le_one`);
* on an orientable manifold it is trivial exactly when `w₂(TM)` vanishes on the torus classes, or
  `2 = 0` in `R` (`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one_iff`). So it is
  trivial on an orientable spin manifold, where `w₂(TM) = 0`
  (`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one`), and on every orientable
  manifold of dimension at most one, such as the circle
  (`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one_of_finrank_le_one`);
* at a constant loop of an orientable manifold it is trivial exactly when `w₂(TM)` vanishes on
  the spherical classes, the Hurewicz images of `π₂(M)`, or `2 = 0` in `R`
  (`TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_const_eq_one_iff`): on the component
  of the contractible loops `η₀` sees `w₂(TM)` only through the spheres in `M`.

## Main definitions

* `TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist R hd g V γ`: the degree-zero Viterbo
  twist `η₀ = σ ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})` on the free loop space based at `γ`, with `σ`
  the torus sign of `⟨w₂(TM), ρ -⟩`.

## Main results

* `TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist_ρ_apply`: the action of a loop of free
  loops.
* `TauCeti.RankOneLocalSystem.pullback_constMap_stiefelWhitneyViterboTwist`: `i_M^* η₀ = o_M`.
* `RankOneLocalSystem.stiefelWhitneyViterboTwist_eq_viterboOrientationTwist_of_finrank_le_one`:
  in dimension at most one the twist is its orientation part.
* `TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one_iff`: on an orientable
  manifold the twist is trivial exactly when `w₂(TM)` vanishes on the torus classes or `2 = 0`.
* `TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_eq_one`: it is trivial on an
  orientable manifold with `w₂(TM) = 0`.
* `TauCeti.HomologicalOrientation.stiefelWhitneyViterboTwist_const_eq_one_iff`: at a constant
  loop of an orientable manifold it is trivial exactly when `w₂(TM)` vanishes on the spherical
  classes or `2 = 0`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, EMS (2015), §§5–6.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Bundle
open scoped Manifold

namespace TauCeti

open MooreFreeLoopSpace

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {d : ℕ}
  (R : Type*) [CommRing R] (hd : finrank ℝ E = d)
  (g : ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type))
  (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = finrank ℝ E)]

namespace RankOneLocalSystem

/-- The **degree-zero Viterbo twist** `η₀ = σ ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})` of a
`C¹` manifold `M`, on its free loop space based at a free loop `γ`: the Viterbo twist
`TauCeti.RankOneLocalSystem.viterboTwist` of the pairing `⟨w₂(TM), ρ -⟩ : H₂(M; ℤ) → ℤ/2` of the
second Stiefel–Whitney class of the tangent bundle with the reductions modulo two of integral
classes. The Stiefel–Whitney class is that of the tangent bundle carrying the continuous
Riemannian metric `g`, with the auxiliary model space `V` for its projectivization. -/
def stiefelWhitneyViterboTwist (γ : MooreFreeLoopSpace M) :
    RankOneLocalSystem (MooreFreeLoopSpace M) γ R :=
  viterboTwist R hd
    ((TopCat.of M).modTwoKronecker 2 (stiefelWhitneyClass E (WithFiberMetric g) V 2)) γ

variable {R}

theorem stiefelWhitneyViterboTwist_def (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = viterboTwist R hd
      ((TopCat.of M).modTwoKronecker 2 (stiefelWhitneyClass E (WithFiberMetric g) V 2)) γ :=
  (rfl)

/-- **The action on the Viterbo twist**: a Moore loop `Λ` of free loops acts by
`(-1) ^ ⟨w₂(TM), ρ a⟩`, read in `Rˣ`, where `a` is the torus class of `Λ`, times its action on the
orientation part `ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})`. -/
theorem stiefelWhitneyViterboTwist_ρ_apply (γ : MooreFreeLoopSpace M)
    (Λ : MooreLoopSpace (MooreFreeLoopSpace M) γ) :
    (stiefelWhitneyViterboTwist R hd g V γ).ρ Λ =
      Units.map (Int.castRingHom R).toMonoidHom
          ((-1 : ℤˣ) ^ (TopCat.of M).modTwoKronecker 2
            (stiefelWhitneyClass E (WithFiberMetric g) V 2)
            (γ.torusClassHom (Additive.ofMul (MooreLoopSpace.fundamentalGroupHom γ Λ)))) *
        (viterboOrientationTwist R hd γ).ρ Λ := by
  rw [stiefelWhitneyViterboTwist_def, viterboTwist_ρ_apply, torusSign_ρ_apply]

/-- **The Viterbo twist is trivial along the rotation of every loop**: rotating a loop once around
itself sweeps out a torus that factors through the circle, on whose class `w₂(TM)` vanishes, and
the orientation part is trivial along it. -/
@[simp]
theorem stiefelWhitneyViterboTwist_ρ_rotationLoop (γ : MooreFreeLoopSpace M) :
    (stiefelWhitneyViterboTwist R hd g V γ).ρ γ.rotationLoop = 1 :=
  viterboTwist_ρ_rotationLoop hd _ γ

/-- **The Viterbo twist is its own inverse.** -/
@[simp]
theorem inv_stiefelWhitneyViterboTwist (γ : MooreFreeLoopSpace M) :
    (stiefelWhitneyViterboTwist R hd g V γ)⁻¹ = stiefelWhitneyViterboTwist R hd g V γ :=
  inv_viterboTwist hd _ γ

/-- **The Viterbo twist is defined over `ℤ`**: extending its coefficients along a ring
homomorphism `φ : R →+* R'` gives the Viterbo twist with coefficients in `R'`. -/
@[simp]
theorem mapRingHom_stiefelWhitneyViterboTwist {R' : Type*} [CommRing R'] (φ : R →+* R')
    (γ : MooreFreeLoopSpace M) :
    mapRingHom φ (stiefelWhitneyViterboTwist R hd g V γ) =
      stiefelWhitneyViterboTwist R' hd g V γ :=
  mapRingHom_viterboTwist hd _ φ γ

/-- **Along the constant loops the Viterbo twist is the orientation local system**:
`i_M^* η₀ = o_M`. -/
@[simp]
theorem pullback_constMap_stiefelWhitneyViterboTwist (x : M) :
    pullback (constMap M) (constMap_apply x) (stiefelWhitneyViterboTwist R hd g V (const x)) =
      orientation R hd x :=
  pullback_constMap_viterboTwist hd _ x

/-- **When `w₂(TM) = 0` the Viterbo twist is its orientation part**
`ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})`: the torus sign of the zero pairing is trivial. -/
theorem stiefelWhitneyViterboTwist_eq_viterboOrientationTwist
    (hw : stiefelWhitneyClass E (WithFiberMetric g) V 2 = 0) (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = viterboOrientationTwist R hd γ := by
  rw [stiefelWhitneyViterboTwist_def, hw, map_zero, viterboTwist_zero]

/-- **In dimension at most one the Viterbo twist is its orientation part**: the tangent bundle has
rank below two, so `w₂(TM) = 0`. -/
theorem stiefelWhitneyViterboTwist_eq_viterboOrientationTwist_of_finrank_le_one
    (hE : finrank ℝ E ≤ 1) (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = viterboOrientationTwist R hd γ :=
  stiefelWhitneyViterboTwist_eq_viterboOrientationTwist hd g V
    (stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega)) γ

end RankOneLocalSystem

namespace HomologicalOrientation

open RankOneLocalSystem

variable {R}

/-- **On an orientable manifold the Viterbo twist is trivial exactly when `w₂(TM)` vanishes on the
torus classes at `γ`, or `2 = 0` in `R`**: the orientation part is trivial, so the twist is the
torus sign of `⟨w₂(TM), ρ -⟩`. -/
theorem stiefelWhitneyViterboTwist_eq_one_iff (o : HomologicalOrientation M E d)
    (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = 1 ↔
      (∀ a, (TopCat.of M).modTwoKronecker 2 (stiefelWhitneyClass E (WithFiberMetric g) V 2)
        (γ.torusClassHom (Additive.ofMul a)) = 0) ∨ (2 : R) = 0 := by
  rw [stiefelWhitneyViterboTwist_def, o.viterboTwist_eq_one_iff]

/-- **On an orientable spin manifold the Viterbo twist is trivial**: an orientable manifold with
`w₂(TM) = 0` has `η₀ = 1`. -/
theorem stiefelWhitneyViterboTwist_eq_one (o : HomologicalOrientation M E d)
    (hw : stiefelWhitneyClass E (WithFiberMetric g) V 2 = 0) (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = 1 := by
  rw [stiefelWhitneyViterboTwist_eq_viterboOrientationTwist hd g V hw,
    o.viterboOrientationTwist_eq_one R hd]

/-- **On an orientable manifold of dimension at most one the Viterbo twist is trivial**, as on the
circle. -/
theorem stiefelWhitneyViterboTwist_eq_one_of_finrank_le_one (o : HomologicalOrientation M E d)
    (hE : finrank ℝ E ≤ 1) (γ : MooreFreeLoopSpace M) :
    stiefelWhitneyViterboTwist R hd g V γ = 1 :=
  o.stiefelWhitneyViterboTwist_eq_one hd g V
    (stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega)) γ

/-- **At a constant loop of an orientable manifold the Viterbo twist sees only the spherical
classes**: the twist based at the constant loop at `x` is trivial exactly when `w₂(TM)` vanishes on
the Hurewicz images of `π₂(M, x)`, or `2 = 0` in `R`. -/
theorem stiefelWhitneyViterboTwist_const_eq_one_iff (o : HomologicalOrientation M E d) (x : M) :
    stiefelWhitneyViterboTwist R hd g V (const x) = 1 ↔
      (∀ a : HomotopyGroup (Fin 2) M x,
        (TopCat.of M).modTwoKronecker 2 (stiefelWhitneyClass E (WithFiberMetric g) V 2)
          (HomotopyGroup.hurewiczIntHom M x 1 (Additive.ofMul a)) = 0) ∨ (2 : R) = 0 := by
  rw [stiefelWhitneyViterboTwist_def, o.viterboTwist_eq_torusSign, torusSign_const_eq_one_iff]

end HomologicalOrientation

end TauCeti
