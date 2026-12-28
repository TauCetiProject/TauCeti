/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel
import TauCeti.Geometry.Symplectic.AtiyahBott.TwoFormFunctional

/-!
# Duality `H²_A ≃ (H⁰_A)*` for a central curvature over a closed surface

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
nondegenerate bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a
connection form whose curvature `F_A` takes values in the centre `𝔷` of `𝔤`: a flat connection, a
connection of constant central curvature `F_A = X ⊗ vol_Σ`, or, for a disconnected `G`, one with
curvature `(π^* vol_Σ) ξ` for a parallel section `ξ` of the flat bundle `P ×_Ad 𝔷`, whose values
need not be fixed by the adjoint action. The second cohomology
`H²_A(Σ; ad P) = Ω²(Σ; ad P) / im d_A` (`TauCeti.PrincipalBundle.adCohomologyTwo`) pairs with
the parallel sections `H⁰_A(Σ; ad P) = ker d_A` by `([c], ξ) ↦ ∫_Σ κ(c, ξ)`
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing`). This file proves that the map
`H²_A → (H⁰_A)*` of the pairing is injective, and bijective when `Σ` is preconnected, with no
further hypothesis on the structure group
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_injective`,
`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective`).
The curvature of the connection that `A` induces on `ad P` is `[F_A, ·] = 0`, so this is twisted
Poincaré duality in top degree for the flat local system `ad P`. For a commutative structure group
the Lie algebra is its own centre, so it holds for every connection
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective_of_isMulCommutative`).

Surjectivity holds for every connection once `H⁰_A` is finite-dimensional, as it is over a
preconnected base (`adCohomologyTwo.poincarePairing_surjective`). Injectivity follows from a
representation theorem: **every linear functional `λ` on `H²_A` is integration against a parallel
section**, `λ [c] = ∫_Σ κ(c, ξ)` for some `ξ ∈ H⁰_A`
(`TauCeti.PrincipalBundle.adCohomologyTwo.exists_mem_ker_forall_apply_mk_eq`). So a class pairing
to zero with every parallel section is killed by every functional, and is zero. The representation
theorem is the case `a = 0` of `TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_forall_apply_eq`,
applied to the functional `c ↦ λ [c]` on the tensorial two-forms, which vanishes on the image of
`d_A`.

## Main results

All in the namespace `TauCeti.PrincipalBundle.adCohomologyTwo`, for a connection form whose
curvature takes central values.

* `exists_mem_ker_forall_apply_mk_eq`: every functional on `H²_A` is integration against a
  parallel section.
* `poincarePairing_injective`: the pairing `H²_A → (H⁰_A)*` is injective.
* `poincarePairing_bijective`, `poincarePairingEquiv`: over a closed preconnected oriented surface
  it is a linear isomorphism.
* `finrank_eq_finrank_ker_adCovariantDeriv`, `subsingleton_iff`: for a compact structure group,
  `dim H²_A = dim H⁰_A`, and `H²_A = 0` exactly when `H⁰_A = 0`.
* `poincarePairing_bijective_of_isMulCommutative`: for a commutative structure group it is
  bijective for every connection form.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the duality
  `H²_A ≅ (H⁰_A)*` of the deformation complex of a flat connection, and the central constant
  curvature `X_P ⊗ vol_Σ` of a central Yang–Mills connection).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality in top degree, and cohomology with values in a flat bundle).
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

namespace adCohomologyTwo

/-- **Every functional on `H²_A` is integration against a parallel section.** For a connection
form `A` over a closed oriented surface whose curvature takes central values, for instance a flat
connection, and for a symmetric nondegenerate invariant `κ`, every linear functional `λ` on
`H²_A(Σ; ad P)` is `[c] ↦ ∫_Σ κ(c, ξ)` for a parallel section `ξ ∈ H⁰_A(Σ; ad P)`. -/
theorem exists_mem_ker_forall_apply_mk_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)
    (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) :
    ∃ ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA), ∀ c : adTensorialForms G P IB IG 2,
      l (mk hβ hA c) = integralTopForm o (adPairing κ hκ c ξ).val := by
  obtain ⟨ξ, hξ, hl⟩ := exists_adCovariantDeriv_eq_forall_apply_eq hκ o hβ hκs hκ' hA hF
    (a := 0) (zero_mem _) (l ∘ₗ mk hβ hA) fun b ↦ by
      rw [LinearMap.comp_apply, (mk_eq_zero_iff hβ hA _).2 ⟨b, rfl⟩, map_zero, map_zero,
        LinearMap.zero_apply, neg_zero]
  exact ⟨ξ, hξ, fun c ↦ (hl c).trans (SmoothForm.integralTopFormₗ_apply _ _)⟩

/-- **Injectivity of the pairing for a central curvature.** For a connection form over a closed
oriented surface whose curvature takes central values, for instance a flat connection, and for a
symmetric nondegenerate invariant `κ`, a class of `H²_A(Σ; ad P)` pairing to zero with every
parallel section is zero. -/
theorem poincarePairing_injective (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    Injective (poincarePairing hκ o hβ hκs hA) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := mk_surjective hβ hA x
  -- Every functional kills the class, since it is integration against a parallel section.
  -- Instance search for the projectivity of this quotient times out; supply its freeness.
  have : Module.Free ℝ (adCohomologyTwo hβ hA) := Module.Free.of_divisionRing ℝ _
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun l ↦ ?_
  obtain ⟨ξ, hξ, hl⟩ := exists_mem_ker_forall_apply_mk_eq hκ o hβ hκs hκ' hA hF l
  rw [hl, ← poincarePairing_mk_apply hκ o hβ hκs hA c ⟨ξ, hξ⟩, hx, LinearMap.zero_apply]

/-- **Duality `H²_A ≃ (H⁰_A)*` for a central curvature**: over a closed preconnected oriented
surface, for a connection form whose curvature takes central values, for instance a flat
connection, and for a symmetric nondegenerate invariant `κ`, the pairing
`H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`, is bijective. -/
theorem poincarePairing_bijective [PreconnectedSpace B]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    Bijective (poincarePairing hκ o hβ hκs hA) := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  have : FiniteDimensional ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
    hA.finiteDimensional_ker_adCovariantDeriv hβ
  exact ⟨poincarePairing_injective hκ o hβ hκs hκ' hA hF,
    poincarePairing_surjective hκ o hβ hκs hκ' hA⟩

/-- The **duality isomorphism `H²_A ≃ (H⁰_A)*` for a central curvature**, given by the pairing
`[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))` over a closed preconnected oriented surface, for a connection form whose
curvature takes central values and a symmetric nondegenerate invariant `κ`. -/
def poincarePairingEquiv [PreconnectedSpace B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  .ofBijective _ (poincarePairing_bijective hκ o hβ hκs hκ' hA hF)

@[simp]
theorem poincarePairingEquiv_apply [PreconnectedSpace B]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)
    (x : adCohomologyTwo hβ hA) :
    poincarePairingEquiv hκ o hβ hκs hκ' hA hF x = poincarePairing hκ o hβ hκs hA x :=
  (rfl)

include o in
/-- **`dim H²_A = dim H⁰_A` for a central curvature**: over a closed preconnected orientable
surface, for a compact structure group and a connection form whose curvature takes central values,
for instance a flat connection. -/
theorem finrank_eq_finrank_ker_adCovariantDeriv [CompactSpace G] [PreconnectedSpace B]
    (hA : IsConnectionForm A) (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    finrank ℝ (adCohomologyTwo hβ hA) = finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) := by
  obtain ⟨κ, hκs, -, hκ', hκ⟩ :=
    Lie.exists_isSymm_posDef_separatingLeft_adjoint_invariant (I := IG) (G := G)
  rw [(poincarePairingEquiv hκ o hβ hκs hκ' hA hF).finrank_eq, Subspace.dual_finrank_eq]

include o in
/-- **`H²_A = 0` exactly when `H⁰_A = 0`, for a central curvature**: over a closed orientable
surface and for a compact structure group, the linearised curvature `d_A : Ω¹ → Ω²` of a connection
form whose curvature takes central values is onto exactly when the adjoint bundle has no nonzero
parallel section. -/
theorem subsingleton_iff [CompactSpace G] (hA : IsConnectionForm A)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    Subsingleton (adCohomologyTwo hβ hA) ↔ LinearMap.ker (adCovariantDeriv hβ hA) = ⊥ := by
  obtain ⟨κ, hκs, -, hκ', hκ⟩ :=
    Lie.exists_isSymm_posDef_separatingLeft_adjoint_invariant (I := IG) (G := G)
  refine ⟨fun h ↦ (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ ?_, fun h ↦ ?_⟩
  · refine congrArg Subtype.val
      (poincarePairing_separatingRight hκ o hβ hκs hκ' hA ⟨ξ, hξ⟩ fun x ↦ ?_)
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have := Submodule.subsingleton_iff_eq_bot.2 h
    exact (poincarePairing_injective hκ o hβ hκs hκ' hA hF).subsingleton

/-- **Duality `H²_A ≃ (H⁰_A)*` for a commutative structure group**: its Lie algebra is abelian,
so the curvature of every connection form takes central values, and over a closed preconnected
oriented surface the pairing `H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*` is bijective. -/
theorem poincarePairing_bijective_of_isMulCommutative [PreconnectedSpace B] [IsMulCommutative G]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) :
    Bijective (poincarePairing hκ o hβ hκs hA) := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  exact poincarePairing_bijective hκ o hβ hκs hκ' hA fun x v z ↦ by
    simp [Lie.eq_zero_of_forall_eq_lie_of_isMulCommutative hβ]

end adCohomologyTwo

end TauCeti.PrincipalBundle
