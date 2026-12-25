/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Symplectic.AtiyahBott.TwoFormFunctional

/-!
# The Atiyah–Bott form on `H¹_A` is symplectic for a curvature fixed by the adjoint action

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
nondegenerate bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a
connection form whose curvature `F_A` takes values fixed by the adjoint action of `G`: a flat
connection, or a connection of constant central curvature `F_A = X ⊗ vol_Σ` with `X` fixed by the
adjoint action. The Atiyah–Bott form `Ω([a], [b]) = ∫_Σ κ(a ∧ b)` on the first cohomology
`H¹_A(Σ; ad P) = ker d_A / im d_A` of the deformation complex
(`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm`) is alternating. This file proves that it
is nondegenerate, with no hypothesis on the structure group
(`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_nondegenerate`), hence a symplectic form.
For a flat connection, `H¹_A(Σ; ad P)` is the space of first-order deformations of `A` among flat
connections modulo the infinitesimal gauge action. The curvature of the connection that `A` induces
on `ad P` is `[F_A, ·] = 0`, so this is twisted Poincaré duality in the middle degree for the flat
local system `ad P`.

Equivalently, the tensorial one-forms in `ker d_A` that are Ω-orthogonal to all of `ker d_A` are
exactly the infinitesimal gauge directions `d_A ξ`
(`TauCeti.PrincipalBundle.forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq`). Indeed, if
`Ω(a, ·)` vanishes on `ker d_A`, then it factors through `d_A : Ω¹ → Ω²`, that is,
`Ω(a, b) = -λ(d_A b)` for a linear functional `λ` on the tensorial two-forms, and
`TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_forall_apply_eq` represents `λ` by a section
`ξ` with `d_A ξ = a`. No elliptic theory or Hodge decomposition is used.

## Main results

* `TauCeti.PrincipalBundle.forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq`: the null
  directions of `Ω` on `ker d_A` are the infinitesimal gauge directions.
* `TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_nondegenerate`: the Atiyah–Bott form on
  `H¹_A(Σ; ad P)` is nondegenerate.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9 (the symplectic form on the tangent
  spaces `H¹` of the moduli space of flat connections).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), §1.2 (the nondegenerate alternating pairing on `H¹_A(Σ; ad P)`).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality, and cohomology with values in a flat bundle).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The null directions of the Atiyah–Bott form on `ker d_A` are the gauge directions.** For a
connection form `A` over a closed oriented surface whose curvature takes values fixed by the adjoint
action, for instance a flat connection, and for a symmetric nondegenerate invariant `κ`, a
tensorial one-form `a` with `d_A a = 0` has `Ω(a, b) = 0` for every tensorial one-form `b` with
`d_A b = 0` exactly when `a = d_A ξ` for a section `ξ` of `ad P`, a tangent vector of the gauge
orbit. -/
theorem forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    (a : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    (∀ b : LinearMap.ker (adCovariantExtDeriv hβ hA),
        atiyahBottForm hκ o (a : adTensorialForms G P IB IG 1) b = 0) ↔
      ∃ ξ, adCovariantDeriv hβ hA ξ = a := by
  refine ⟨fun h ↦ ?_, fun ⟨ξ, hξ⟩ b ↦ ?_⟩
  · -- `Ω(a, ·)` kills `ker d_A`, so it factors through `d_A`.
    have hmem : atiyahBottForm hκ o (a : adTensorialForms G P IB IG 1) ∈
        LinearMap.range (adCovariantExtDeriv hβ hA).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun b hb ↦ h ⟨b, hb⟩
    obtain ⟨l, hl⟩ := hmem
    obtain ⟨ξ, hξ, -⟩ := exists_adCovariantDeriv_eq_forall_apply_eq hκ o hβ hκs hκ' hA hF
      a.property (-l) fun b ↦ by rw [← hl, LinearMap.neg_apply, LinearMap.dualMap_apply]
    exact ⟨ξ, hξ⟩
  · rw [← hξ]
    exact atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker hκ o hβ hκs hA b.property ξ

/-- **The Atiyah–Bott form on `H¹_A` is symplectic.** For a connection form `A` on a principal
bundle over a closed oriented surface whose curvature takes values fixed by the adjoint action, for
instance a flat connection, and for a symmetric nondegenerate invariant bilinear form `κ`, the
Atiyah–Bott form `Ω([a], [b]) = ∫_Σ κ(a ∧ b)` on `H¹_A(Σ; ad P)` is nondegenerate. -/
theorem adCohomologyOne.atiyahBottForm_nondegenerate
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    (adCohomologyOne.atiyahBottForm hκ o hβ hκs hA).Nondegenerate := by
  refine (adCohomologyOne.atiyahBottForm_isAlt hκ o hβ hκs hA).isRefl
    |>.nondegenerate_iff_separatingLeft.2 fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := adCohomologyOne.mk_surjective hβ hA x
  refine (adCohomologyOne.mk_eq_zero_iff hβ hA a).2 <|
    (forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq hκ o hβ hκs hκ' hA hF a).1
      fun b ↦ ?_
  rw [← adCohomologyOne.atiyahBottForm_mk_mk hκ o hβ hκs hA, hx]

end TauCeti.PrincipalBundle
