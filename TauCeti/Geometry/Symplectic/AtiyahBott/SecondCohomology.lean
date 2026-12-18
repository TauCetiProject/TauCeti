/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.SecondCohomology.Commutative
public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel

/-!
# The pairing of `H²_A` with the parallel sections

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a connection
form. The second cohomology `H²_A(Σ; ad P) = Ω²(Σ; ad P) / im d_A`
(`TauCeti.PrincipalBundle.adCohomologyTwo`) is the cokernel of the differential `b ↦ d_A b` at `A`
of the Atiyah–Bott momentum map `A ↦ F_A`, and the parallel sections `H⁰_A(Σ; ad P) = ker d_A`
of `ad P` are the Lie algebra of the stabilizer of `A` in the gauge group. This file pairs them
by wedge, `κ` and integration:

`H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`

(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing`). It is well defined since
`∫_Σ κ(d_A b, ξ) = 0` when `d_A ξ = 0`, by the covariant Leibniz rule and Stokes' theorem
(`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker`). It
is the restriction to the stabilizer of the momentum map pairing `c ↦ ∫_Σ κ(c, ·)`, and it is
invariant under gauge transformations
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_gaugeEquiv`).

* **Surjectivity.** For a nondegenerate `κ`, every nonzero parallel section `ξ` pairs nontrivially
  with some class: some two-form `c` has `∫_Σ κ(c, ξ) ≠ 0`, by the nondegeneracy of the integrated
  pairing of tensorial forms (`TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero`).
  So the pairing separates the parallel sections
  (`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_separatingRight`), and since
  `H⁰_A(Σ; ad P)` is finite-dimensional, `H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*` is onto
  (`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_surjective`).
* **Commutative structure group.** For a commutative group, `dim H²_A = dim 𝔤 = dim H⁰_A` on a
  closed connected oriented surface
  (`finrank_adCohomologyTwo_eq_finrank_ker_adCovariantDeriv_of_isMulCommutative`, in the namespace
  `TauCeti.PrincipalBundle`), so the surjective pairing is an isomorphism
  (`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairingEquivOfIsMulCommutative`): this is
  the duality `H²_A ≃ (H⁰_A)*` of the deformation complex. For `U(1)` both sides are lines
  (`TauCeti.PrincipalBundle.finrank_adCohomologyTwo_circle`).

Injectivity for a nonabelian structure group, which is twisted Poincaré duality for the flat local
system `ad P`, is not proved here.

## Main definitions

* `TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing`: the pairing
  `H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`.
* `TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairingEquivOfIsMulCommutative`: for a
  commutative structure group, the pairing as an isomorphism `H²_A ≃ (H⁰_A)*`.

## Main results

* `TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_mk_apply`:
  `⟨[c], ξ⟩ = ∫_Σ κ(c, ξ)`.
* `TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_separatingRight`: for a nondegenerate
  `κ`, every nonzero parallel section pairs nontrivially with some class.
* `TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_surjective`: for a nondegenerate `κ`,
  `H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*` is surjective.
* `TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective_of_isMulCommutative`: for a
  commutative structure group over a closed connected oriented surface, it is bijective.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, (1.2.3) (the duality
  `H²_A ≅ (H⁰_A)*` given by `κ`, wedge and integration).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the curvature as momentum map of the gauge action
  and the deformation complex of a flat connection).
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

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG] in
/-- For a symmetric `κ`, the pairing of a section `ξ` of the adjoint bundle with a tensorial
two-form `c` does not depend on the order: `κ(ξ ∧ c)_B = κ(c ∧ ξ)_B`. -/
private theorem adPairing_zero_two_eq (hκs : ∀ u v, κ u v = κ v u)
    (ξ : adTensorialForms G P IB IG 0) (c : adTensorialForms G P IB IG 2) :
    adPairing κ hκ ξ c = adPairing κ hκ c ξ := by
  refine (eq_adPairing_iff (η := c) (η' := ξ)).2
    ((mpullback_proj_adPairing (κ := κ) (hκ := hκ) (η := ξ) (η' := c)).trans ?_)
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [SmoothForm.wedgeWith_comm κ hκs]
  simp only [zero_mul, pow_zero, Nat.add_zero, Nat.reduceAdd, Fin.cast_refl, CompTriple.comp_eq,
    SmoothForm.wedgeWith_apply_zero_right, Matrix.zero_empty, smul_eq_mul, one_mul]

namespace adCohomologyTwo

/-- The **pairing of `H²_A` with the parallel sections**: the linear map
`H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`, on a closed oriented surface `Σ`. It is
well defined since `∫_Σ κ(d_A b, ξ) = 0` for a parallel section `ξ`
(`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker`). -/
def poincarePairing (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A) :
    adCohomologyTwo hβ hA →ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  (LinearMap.range (adCovariantExtDeriv hβ hA)).liftQ
    (((adPairing (k := 2) (l := 0) κ hκ).compr₂ (SmoothForm.integralTopFormₗ o)).compl₂
      (LinearMap.ker (adCovariantDeriv hβ hA)).subtype) fun c hc ↦ by
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hc
    refine LinearMap.mem_ker.2 (LinearMap.ext fun ξ ↦ ?_)
    rw [LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.zero_apply,
      Submodule.coe_subtype]
    exact integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker hκ o hβ hκs hA
      ξ.property b

/-- The pairing of the class of a tensorial two-form `c` with a parallel section `ξ` is
`∫_Σ κ(c, ξ)`. -/
@[simp]
theorem poincarePairing_mk_apply (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A)
    (c : adTensorialForms G P IB IG 2) (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    poincarePairing hκ o hβ hκs hA (mk hβ hA c) ξ =
      integralTopForm o (adPairing κ hκ c (ξ : adTensorialForms G P IB IG 0)).val := by
  rw [mk_apply, poincarePairing, Submodule.liftQ_apply, LinearMap.compl₂_apply,
    LinearMap.compr₂_apply, Submodule.coe_subtype, SmoothForm.integralTopFormₗ_apply]

/-- **The pairing is gauge invariant**: pairing the image of a class under the isomorphism
`H²_A ≃ H²_(Φ_u^* A)` induced by a gauge transformation `u` with the pullback `Φ_u^* ξ` of a
parallel section `ξ` gives the pairing of the class with `ξ`. -/
@[simp]
theorem poincarePairing_gaugeEquiv (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) (x : adCohomologyTwo hβ hA)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    poincarePairing hκ o hβ hκs (hA.mpullback_gaugeMap u.property) (gaugeEquiv hβ hA u x)
        ((gaugePullbackEquiv (k := 0) u).ofSubmodules _ _
          (map_gaugePullbackEquiv_ker_adCovariantDeriv hβ hA u) ξ) =
      poincarePairing hκ o hβ hκs hA x ξ := by
  obtain ⟨c, rfl⟩ := mk_surjective hβ hA x
  rw [gaugeEquiv_mk, poincarePairing_mk_apply, poincarePairing_mk_apply,
    LinearEquiv.ofSubmodules_apply, gaugePullbackEquiv_apply, adPairing_gaugePullback]

/-- **Every nonzero parallel section pairs nontrivially with `H²_A`**: for a symmetric
nondegenerate `κ`, if `∫_Σ κ(c, ξ) = 0` for every tensorial two-form `c`, then `ξ = 0`. -/
theorem poincarePairing_separatingRight (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) :
    (poincarePairing hκ o hβ hκs hA).SeparatingRight := by
  intro ξ hξ
  by_contra hne
  obtain ⟨c, hc⟩ := exists_integralTopForm_adPairing_ne_zero o (show 0 + 2 = 2 from rfl) hκ'
    (η := (ξ : adTensorialForms G P IB IG 0)) fun h ↦ hne (Subtype.ext h)
  have h := hξ (mk hβ hA c)
  rw [poincarePairing_mk_apply, ← adPairing_zero_two_eq hκ hκs] at h
  exact hc (by rwa [LinearEquiv.cast_refl_apply])

/-- **The pairing `H²_A → (H⁰_A)*` is surjective** for a symmetric nondegenerate `κ`, whenever the
space `H⁰_A(Σ; ad P)` of parallel sections is finite-dimensional, as it is on a connected surface
(`TauCeti.PrincipalBundle.IsConnectionForm.finiteDimensional_ker_adCovariantDeriv`). -/
theorem poincarePairing_surjective (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    [FiniteDimensional ℝ (LinearMap.ker (adCovariantDeriv hβ hA))] :
    Surjective (poincarePairing hκ o hβ hκs hA) :=
  LinearMap.flip_injective_iff₂.1
    (poincarePairing_separatingRight hκ o hβ hκs hκ' hA).flip_injective

/-! ### Commutative structure group -/

section Commutative

variable [ConnectedSpace B] [IsMulCommutative G]

/-- **Duality `H²_A ≃ (H⁰_A)*` for a commutative structure group**: over a closed connected
oriented surface, for a symmetric nondegenerate `κ`, the pairing
`H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`, is bijective. -/
theorem poincarePairing_bijective_of_isMulCommutative (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) :
    Bijective (poincarePairing hκ o hβ hκs hA) := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  have : FiniteDimensional ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
    hA.finiteDimensional_ker_adCovariantDeriv hβ
  have := finiteDimensional_adCohomologyTwo_of_isMulCommutative hβ o hA
  have : FiniteDimensional ℝ (Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA))) :=
    Subspace.instModuleDualFiniteDimensional
  have hsurj := poincarePairing_surjective hκ o hβ hκs hκ' hA
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  rw [Subspace.dual_finrank_eq,
    finrank_adCohomologyTwo_eq_finrank_ker_adCovariantDeriv_of_isMulCommutative hβ o hA]

/-- The **duality isomorphism `H²_A ≃ (H⁰_A)*` for a commutative structure group**, given by the
pairing `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))` over a closed connected oriented surface, for a symmetric
nondegenerate `κ`. -/
def poincarePairingEquivOfIsMulCommutative (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  .ofBijective _ (poincarePairing_bijective_of_isMulCommutative hκ o hβ hκs hκ' hA)

@[simp]
theorem poincarePairingEquivOfIsMulCommutative_apply (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) (x : adCohomologyTwo hβ hA) :
    poincarePairingEquivOfIsMulCommutative hκ o hβ hκs hκ' hA x =
      poincarePairing hκ o hβ hκs hA x :=
  (rfl)

end Commutative

end adCohomologyTwo

end TauCeti.PrincipalBundle
