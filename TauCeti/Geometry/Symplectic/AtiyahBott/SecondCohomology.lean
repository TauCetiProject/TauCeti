/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Commutative
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel

/-!
# The second cohomology of a connection and the parallel sections of the adjoint bundle

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a connection
form. The deformation complex `Ω⁰(Σ; ad P) → Ω¹(Σ; ad P) → Ω²(Σ; ad P)` of `A` has second cohomology
`H²_A(Σ; ad P) = Ω²(Σ; ad P) / im d_A` (`TauCeti.PrincipalBundle.adCohomologyTwo`), the cokernel
of the derivative `b ↦ d_A b` of the curvature moment map at `A`, and its degree-zero cohomology is
the space `H⁰_A(Σ; ad P) = ker d_A` of parallel sections of `ad P`, the Lie algebra of the
stabilizer of `A` in the gauge group. This file pairs them by wedge, `κ` and integration.

* **The integration pairing.** A parallel section `ξ` pairs to zero with every exact two-form,
  `∫_Σ κ(d_A b, ξ) = 0`
  (`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker`),
  so `([c], ξ) ↦ ∫_Σ κ(c, ξ)` is a well-defined pairing of `H²_A(Σ; ad P)` with `H⁰_A(Σ; ad P)`
  (`TauCeti.PrincipalBundle.adCohomologyTwo.integralPairing`). No flatness of `A` is needed.
* **It is onto the dual of `H⁰_A`.** When `κ` is nondegenerate, every nonzero parallel section
  `ξ` pairs nontrivially with some class: by the nondegeneracy of the integrated pairing of
  tensorial forms of complementary degrees
  (`TauCeti.PrincipalBundle.exists_integralTopForm_adPairing_ne_zero`) there is a tensorial
  two-form `c` with `∫_Σ κ(c, ξ) ≠ 0`
  (`TauCeti.PrincipalBundle.adCohomologyTwo.exists_integralPairing_ne_zero`). Over a connected
  surface `H⁰_A(Σ; ad P)` is finite-dimensional, since a parallel section is determined by its
  value at one point (`TauCeti.PrincipalBundle.finiteDimensional_ker_adCovariantDeriv`). So the
  map `H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*` is surjective
  (`TauCeti.PrincipalBundle.adCohomologyTwo.integralPairing_surjective`). This is half of the
  duality `H²_A(Σ; ad P) ≃ H⁰_A(Σ; ad P)*`; its injectivity for a nonabelian structure group is
  twisted Poincaré duality for the flat local system `ad P` and is not proved here.
* **The commutative case.** For a commutative structure group, `H²_A(Σ; ad P) ≃ H²_dR(Σ)^(dim 𝔤)`
  (`TauCeti.PrincipalBundle.adCohomologyTwoEquivPi`) has dimension `dim 𝔤`, which is also the
  dimension of `H⁰_A(Σ; ad P)`
  (`finrank_adCohomologyTwo_eq_finrank_ker_adCovariantDeriv_of_isMulCommutative`, in the
  namespace `TauCeti.PrincipalBundle`). The surjection above is then a bijection
  (`TauCeti.PrincipalBundle.adCohomologyTwo.integralPairing_bijective_of_isMulCommutative`), and
  the pairing identifies `H²_A(Σ; ad P)` with the dual of `H⁰_A(Σ; ad P)`
  (`TauCeti.PrincipalBundle.adCohomologyTwo.integralPairingEquivOfIsMulCommutative`).

## Main definitions

* `TauCeti.PrincipalBundle.adCohomologyTwo.integralPairing`: the pairing
  `H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`.
* `TauCeti.PrincipalBundle.adCohomologyTwo.integralPairingEquivOfIsMulCommutative`: for a
  commutative structure group, the isomorphism `H²_A(Σ; ad P) ≃ H⁰_A(Σ; ad P)*` it induces.

## Main results

* `TauCeti.PrincipalBundle.adCohomologyTwo.integralPairing_mk`: `⟨[c], ξ⟩ = ∫_Σ κ(c, ξ)`.
* `TauCeti.PrincipalBundle.adCohomologyTwo.exists_integralPairing_ne_zero`: every nonzero
  parallel section pairs nontrivially with some class in `H²_A(Σ; ad P)`.
* `TauCeti.PrincipalBundle.adCohomologyTwo.integralPairing_surjective`: the pairing maps
  `H²_A(Σ; ad P)` onto the dual of `H⁰_A(Σ; ad P)`.
* `TauCeti.PrincipalBundle.adCohomologyTwo.integralPairing_bijective_of_isMulCommutative`: for a
  commutative structure group the pairing is perfect.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the deformation complex of a flat connection and
  the curvature moment map).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), §1.2 (the duality `H²_A(Σ; ad P) ≃ H⁰_A(Σ; ad P)*`).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section General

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
/-- For a symmetric `κ`, pairing a section `ξ` of the adjoint bundle with a tensorial two-form `c`
on either side gives the same two-form on the base: `κ(ξ ∧ c)_B = κ(c ∧ ξ)_B`. -/
private theorem adPairing_zero_two (hκs : ∀ u v, κ u v = κ v u)
    (c : adTensorialForms G P IB IG 2) (ξ : adTensorialForms G P IB IG 0) :
    (adPairing κ hκ ξ c : SmoothForm IB B ℝ 2) = adPairing κ hκ c ξ := by
  refine (eq_adPairing_iff (k := 2) (l := 0) (η := c) (η' := ξ)).2
    ((mpullback_proj_adPairing (κ := κ) (hκ := hκ) (η := ξ) (η' := c)).trans ?_)
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [SmoothForm.wedgeWith_comm κ hκs (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) x v, mul_zero, pow_zero,
    one_smul]
  simp

namespace adCohomologyTwo

/-- The **integration pairing** of the second cohomology `H²_A(Σ; ad P)` with the parallel
sections `H⁰_A(Σ; ad P)` of the adjoint bundle, `([c], ξ) ↦ ∫_Σ κ(c, ξ)`, as a linear map to the
dual of `H⁰_A(Σ; ad P)`. It is well defined since a parallel section pairs to zero with every
covariant exterior derivative `d_A b`
(`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker`). -/
def integralPairing (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A) :
    adCohomologyTwo hβ hA →ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  (LinearMap.range (adCovariantExtDeriv hβ hA)).liftQ
    (((adPairing (k := 2) (l := 0) κ hκ).compr₂ (SmoothForm.integralTopFormₗ o)).compl₂
      (LinearMap.ker (adCovariantDeriv hβ hA)).subtype)
    (fun c hc ↦ by
      obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hc
      refine LinearMap.mem_ker.2 (LinearMap.ext fun ξ ↦ ?_)
      exact integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker hκ o hβ hκs hA
        ξ.property b)

/-- The integration pairing of a class with a parallel section is the integral of the pairing of
a representative: `⟨[c], ξ⟩ = ∫_Σ κ(c, ξ)`. -/
@[simp]
theorem integralPairing_mk (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A)
    (c : adTensorialForms G P IB IG 2) (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    integralPairing hκ o hβ hκs hA (mk hβ hA c) ξ =
      SmoothForm.integralTopFormₗ o (adPairing κ hκ c (ξ : adTensorialForms G P IB IG 0)) := by
  rw [mk_apply, integralPairing, Submodule.liftQ_apply, LinearMap.compl₂_apply,
    LinearMap.compr₂_apply, Submodule.coe_subtype]

/-- **Every nonzero parallel section pairs nontrivially with the second cohomology**: for a
symmetric nondegenerate `κ`, if `ξ ≠ 0` is a parallel section of the adjoint bundle, then
`∫_Σ κ(c, ξ) ≠ 0` for some tensorial two-form `c`. -/
theorem exists_integralPairing_ne_zero (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    {ξ : LinearMap.ker (adCovariantDeriv hβ hA)} (hξ : ξ ≠ 0) :
    ∃ x : adCohomologyTwo hβ hA, integralPairing hκ o hβ hκs hA x ξ ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_integralTopForm_adPairing_ne_zero (hκ := hκ) o (k := 0) (l := 2)
    rfl hκ' (η := (ξ : adTensorialForms G P IB IG 0)) fun h ↦ hξ (Subtype.ext h)
  refine ⟨mk hβ hA c, fun h ↦ hc ?_⟩
  rw [integralPairing_mk, SmoothForm.integralTopFormₗ_apply, ← adPairing_zero_two hκ hκs] at h
  simpa only [LinearEquiv.cast_apply, cast_eq] using h

/-- **The second cohomology maps onto the dual of the parallel sections.** Over a closed
connected oriented surface, for a symmetric nondegenerate `κ` invariant under the adjoint action,
every linear functional on the parallel sections `H⁰_A(Σ; ad P)` of the adjoint bundle is
`ξ ↦ ∫_Σ κ(c, ξ)` for some tensorial two-form `c`. -/
theorem integralPairing_surjective [PreconnectedSpace B] [T2Space G] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) :
    Surjective (integralPairing hκ o hβ hκs hA) := by
  have := hA.finiteDimensional_ker_adCovariantDeriv hβ
  refine LinearMap.flip_injective_iff₂.1 ((injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_)
  by_contra hξ0
  obtain ⟨x, hx⟩ := exists_integralPairing_ne_zero hκ o hβ hκs hκ' hA hξ0
  exact hx (by rw [← LinearMap.flip_apply, hξ, LinearMap.zero_apply])

end adCohomologyTwo

end General

/-! ### Commutative structure groups -/

section Commutative

variable {B : Type} {G : Type*} {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace B] [ChartedSpace EB B] [T2Space B] [CompactSpace B]
  [ConnectedSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, EB) IG]
  [PrincipalBundle G P] [IG.Boundaryless] [FiniteDimensional ℝ EG] [T2Space G]
  [IsMulCommutative G]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation 𝓘(ℝ, EB) B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (𝓘(ℝ, EB).prod IG) (ManifoldTotalSpace G P) EG 1}

namespace adCohomologyTwo

/-- **For a commutative structure group the integration pairing is perfect**: over a closed
connected oriented surface, for a symmetric nondegenerate `κ`, the map
`H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`, is bijective. Both spaces have
dimension `dim 𝔤`. -/
theorem integralPairing_bijective_of_isMulCommutative (hn : finrank ℝ EB = 2)
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hA : IsConnectionForm A) :
    Bijective (integralPairing hκ o hβ hκs hA) := by
  have := hA.finiteDimensional_ker_adCovariantDeriv hβ
  have h₂ := finrank_deRhamCohomology_top o
  have : FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, EB) B 2) :=
    Module.finite_of_finrank_eq_succ h₂
  have : FiniteDimensional ℝ (adCohomologyTwo hβ hA) :=
    (adCohomologyTwoEquivPi hβ (Module.finBasis ℝ EG) hn.le hA).symm.finiteDimensional
  have : FiniteDimensional ℝ (Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA))) :=
    Module.dual_finite
  have hsurj := integralPairing_surjective hκ o hβ hκs hκ' hA
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  rw [Subspace.dual_finrank_eq,
    finrank_adCohomologyTwo_eq_finrank_ker_adCovariantDeriv_of_isMulCommutative hβ o hn hA]

/-- **For a commutative structure group `H²_A(Σ; ad P)` is the dual of `H⁰_A(Σ; ad P)`**: over a
closed connected oriented surface, for a symmetric nondegenerate `κ`, the integration pairing
`([c], ξ) ↦ ∫_Σ κ(c, ξ)` identifies the second cohomology of the deformation complex with the
dual of the space of parallel sections of the adjoint bundle. -/
def integralPairingEquivOfIsMulCommutative (hn : finrank ℝ EB = 2)
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hA : IsConnectionForm A) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  LinearEquiv.ofBijective _ (integralPairing_bijective_of_isMulCommutative hκ o hβ hn hκs hκ' hA)

@[simp]
theorem integralPairingEquivOfIsMulCommutative_apply (hn : finrank ℝ EB = 2)
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hA : IsConnectionForm A) (x : adCohomologyTwo hβ hA) :
    integralPairingEquivOfIsMulCommutative hκ o hβ hn hκs hκ' hA x =
      integralPairing hκ o hβ hκs hA x :=
  (rfl)

end adCohomologyTwo

end Commutative

end TauCeti.PrincipalBundle
