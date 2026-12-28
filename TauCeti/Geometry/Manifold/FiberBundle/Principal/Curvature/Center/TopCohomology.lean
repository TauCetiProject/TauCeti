/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Duality
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.ParallelSection

/-!
# The top cohomology of the central local system `𝔷_P`

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, over a closed oriented manifold `B` of dimension `n + 1`, and let `κ` be a
symmetric nondegenerate bilinear form on the Lie algebra `𝔨` invariant under the adjoint action.
Integration defines a pairing of the top cohomology of the flat bundle `𝔷_P = P ×_Ad 𝔷` with its
parallel sections,

`Hⁿ⁺¹(B; 𝔷_P) → H⁰(B; 𝔷_P)*`, `[η] ↦ (ξ ↦ ∫_B κ(η, ξ))`

(`TauCeti.PrincipalBundle.adCenterCohomology.poincarePairing`). This file proves that it is
injective, and an isomorphism over a preconnected base: twisted Poincaré duality in top degree for
`𝔷_P`. Injectivity is the description of the exact central top forms as the annihilator of
`H⁰(B; 𝔷_P)`
(`TauCeti.PrincipalBundle.mem_adCenterExactForms_iff_forall_integralTopFormₗ_adPairing_eq_zero`).
For surjectivity, no nonzero parallel section pairs to zero with every top form, and `κ(η, ξ)` only
depends on the central part of `η`, which is closed by degree.

No condition is imposed on the action of `K` on `𝔷`. When it is trivial, for instance for connected
`K`, `𝔷_P` is the trivial bundle and `Hⁿ⁺¹(B; 𝔷_P)` is a sum of copies of the top de Rham cohomology
(`TauCeti.PrincipalBundle.finrank_adCenterCohomology`), so it is not zero unless `𝔷 = 0`. In general
it vanishes exactly when `𝔷_P` has no nonzero parallel section
(`TauCeti.PrincipalBundle.adCenterCohomology.subsingleton_top_iff`).

**Curvature.** Over a closed oriented surface, the central curvature class of `P`
(`TauCeti.PrincipalBundle.adCenterCurvatureClass`) lies in the group `H²(Σ; 𝔷_P)`. So if
`H⁰(Σ; 𝔷_P) = 0` it vanishes, and if moreover `𝔨` is abelian then `P` carries a flat connection
(`exists_isConnectionForm_gaugeCurvature_eq_zero_of_adCenterClosedForms_zero_eq_bot`, in the
namespace `TauCeti.PrincipalBundle`).

## Main definitions

* `TauCeti.PrincipalBundle.adCenterCohomology.poincarePairing`: the pairing of `Hⁿ⁺¹(B; 𝔷_P)` with
  `H⁰(B; 𝔷_P)`.
* `TauCeti.PrincipalBundle.adCenterCohomology.poincarePairingEquiv`: the duality isomorphism.

## Main results

* `TauCeti.PrincipalBundle.adCenterCohomology.poincarePairing_injective`,
  `TauCeti.PrincipalBundle.adCenterCohomology.poincarePairing_bijective`: the duality.
* `TauCeti.PrincipalBundle.adCenterCohomology.finrank_top_eq_finrank_adCenterClosedForms_zero`:
  `dim Hⁿ⁺¹(B; 𝔷_P) = dim H⁰(B; 𝔷_P)`.
* `TauCeti.PrincipalBundle.adCenterCohomology.subsingleton_top_iff`: `Hⁿ⁺¹(B; 𝔷_P) = 0` exactly when
  `H⁰(B; 𝔷_P) = 0`.
* `exists_isConnectionForm_gaugeCurvature_eq_zero_of_adCenterClosedForms_zero_eq_bot`, in the
  namespace `TauCeti.PrincipalBundle`: flat connections for an abelian Lie algebra.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality in top degree, and cohomology with values in a flat bundle).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J. 80
  (1995), 737–756, §1.2 (the central part of the curvature and the pairing of `H²` with `H⁰`).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless]

namespace adCenterCohomology

section Pairing

variable {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  {n : ℕ} (o : Manifold.Orientation IB B (Fin (n + 1)))

/-- The **pairing of `Hⁿ⁺¹(B; 𝔷_P)` with the parallel sections of `𝔷_P`**: the linear map
`Hⁿ⁺¹(B; 𝔷_P) → H⁰(B; 𝔷_P)*`, `[η] ↦ (ξ ↦ ∫_B κ(η, ξ))`, on a closed oriented manifold `B` of
dimension `n + 1`. It is well defined since exact central forms pair to zero with parallel sections
(`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`). -/
def poincarePairing :
    adCenterCohomology G P IB IG (n + 1) →ₗ[ℝ] Dual ℝ (adCenterClosedForms G P IB IG 0) :=
  Submodule.liftQ _
    ((((adPairing (k := n + 1) (l := 0) κ hκ).compr₂ (SmoothForm.integralTopFormₗ o)).compl₂
      (adCenterClosedForms G P IB IG 0).subtype).comp
        (adCenterClosedForms G P IB IG (n + 1)).subtype) fun _ hη ↦
    LinearMap.mem_ker.2 <| LinearMap.ext fun ξ ↦
      integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o
        (Submodule.mem_comap.1 hη) ξ.property

/-- The pairing of the class of a closed central top form `η` with a parallel section `ξ` is
`∫_B κ(η, ξ)`. -/
@[simp]
theorem poincarePairing_mk_apply (η : adCenterClosedForms G P IB IG (n + 1))
    (ξ : adCenterClosedForms G P IB IG 0) :
    poincarePairing hκ o (mk G P IB IG (n + 1) η) ξ =
      integralTopForm o (adPairing κ hκ (η : adTensorialForms G P IB IG (n + 1))
        (ξ : adTensorialForms G P IB IG 0)).val := by
  rw [mk_apply, poincarePairing, Submodule.liftQ_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, LinearMap.compr₂_apply, Submodule.subtype_apply,
    Submodule.subtype_apply, SmoothForm.integralTopFormₗ_apply]

/-- **Injectivity of the pairing**: for a symmetric nondegenerate `κ`, a class of `Hⁿ⁺¹(B; 𝔷_P)`
pairing to zero with every parallel section of `𝔷_P` is zero. -/
theorem poincarePairing_injective (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) :
    Injective (poincarePairing (P := P) hκ o) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨η, rfl⟩ := mk_surjective (n + 1) x
  refine (mk_eq_zero_iff η).2 <|
    (mem_adCenterExactForms_iff_forall_integralTopFormₗ_adPairing_eq_zero hκ o hκs hκ'
      (mem_adCenterClosedForms.1 η.property).1).2 fun ξ hξ ↦ ?_
  rw [SmoothForm.integralTopFormₗ_apply, ← poincarePairing_mk_apply hκ o η ⟨ξ, hξ⟩, hx,
    LinearMap.zero_apply]

/-- **Every nonzero parallel section of `𝔷_P` pairs nontrivially with `Hⁿ⁺¹(B; 𝔷_P)`**, for a
symmetric nondegenerate `κ`. Some tensorial top form `c` has `∫_B κ(c, ξ) ≠ 0`, and the central part
of `c`, which is closed by degree, has the same pairing with `ξ`. -/
theorem poincarePairing_separatingRight (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) :
    (poincarePairing (P := P) hκ o).SeparatingRight := by
  intro ξ hξ
  by_contra hne
  obtain ⟨c, hc⟩ := exists_integralTopForm_adPairing_ne_zero (hκ := hκ) (l := n + 1) o
    (zero_add _) hκ' (η := (ξ : adTensorialForms G P IB IG 0)) fun h ↦ hne (Subtype.ext h)
  have h := hξ (mk G P IB IG (n + 1) ⟨adCenterProjection G P IB IG (n + 1) c,
    mem_adCenterClosedForms_of_finrank_le (o.card_eq.symm.trans (Fintype.card_fin _)).le
      (adCenterProjection_adCenterProjection c)⟩)
  rw [poincarePairing_mk_apply,
    adPairing_adCenterProjection_left _ (mem_adCenterClosedForms.1 ξ.property).1] at h
  rw [adPairing_swap_zero hκs] at hc
  simp only [Nat.add_zero, LinearEquiv.cast_apply, cast_cast, cast_eq, ne_eq] at hc
  exact hc h

/-- **Twisted Poincaré duality in top degree for `𝔷_P`**: over a closed preconnected oriented
manifold `B` of dimension `n + 1`, for a symmetric nondegenerate invariant `κ`, the pairing
`Hⁿ⁺¹(B; 𝔷_P) → H⁰(B; 𝔷_P)*`, `[η] ↦ (ξ ↦ ∫_B κ(η, ξ))`, is bijective. -/
theorem poincarePairing_bijective [PreconnectedSpace B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) : Bijective (poincarePairing (P := P) hκ o) :=
  have := finiteDimensional_adCenterClosedForms_zero G P IB IG
  ⟨poincarePairing_injective hκ o hκs hκ', LinearMap.flip_injective_iff₂.1
    (poincarePairing_separatingRight hκ o hκs hκ').flip_injective⟩

/-- The **duality isomorphism `Hⁿ⁺¹(B; 𝔷_P) ≃ H⁰(B; 𝔷_P)*`**, given by the pairing
`[η] ↦ (ξ ↦ ∫_B κ(η, ξ))` over a closed preconnected oriented manifold of dimension `n + 1`, for a
symmetric nondegenerate invariant `κ`. -/
def poincarePairingEquiv [PreconnectedSpace B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) :
    adCenterCohomology G P IB IG (n + 1) ≃ₗ[ℝ] Dual ℝ (adCenterClosedForms G P IB IG 0) :=
  .ofBijective _ (poincarePairing_bijective hκ o hκs hκ')

@[simp]
theorem poincarePairingEquiv_apply [PreconnectedSpace B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (x : adCenterCohomology G P IB IG (n + 1)) :
    poincarePairingEquiv hκ o hκs hκ' x = poincarePairing hκ o x :=
  (rfl)

end Pairing

variable {n : ℕ} (o : Manifold.Orientation IB B (Fin (n + 1)))

include o in
/-- **`dim Hⁿ⁺¹(B; 𝔷_P) = dim H⁰(B; 𝔷_P)`** over a closed preconnected orientable manifold `B` of
dimension `n + 1`, for a compact structure group, possibly disconnected. -/
theorem finrank_top_eq_finrank_adCenterClosedForms_zero [PreconnectedSpace B] :
    finrank ℝ (adCenterCohomology G P IB IG (n + 1)) =
      finrank ℝ (adCenterClosedForms G P IB IG 0) := by
  obtain ⟨κ, hκs, -, hκ', hκ⟩ :=
    Lie.exists_isSymm_posDef_separatingLeft_adjoint_invariant (I := IG) (G := G)
  rw [(poincarePairingEquiv hκ o hκs hκ').finrank_eq, Subspace.dual_finrank_eq]

include o in
/-- **`Hⁿ⁺¹(B; 𝔷_P) = 0` exactly when `H⁰(B; 𝔷_P) = 0`**, over a closed orientable manifold `B` of
dimension `n + 1`. -/
theorem subsingleton_top_iff :
    Subsingleton (adCenterCohomology G P IB IG (n + 1)) ↔
      adCenterClosedForms G P IB IG 0 = ⊥ := by
  obtain ⟨κ, hκs, -, hκ', hκ⟩ :=
    Lie.exists_isSymm_posDef_separatingLeft_adjoint_invariant (I := IG) (G := G)
  refine ⟨fun h ↦ (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ ?_, fun h ↦ ?_⟩
  · refine congrArg Subtype.val (poincarePairing_separatingRight hκ o hκs hκ' ⟨ξ, hξ⟩ fun x ↦ ?_)
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have := (Submodule.subsingleton_iff_eq_bot).2 h
    exact (poincarePairing_injective hκ o hκs hκ').subsingleton

end adCenterCohomology

/-! ### The central curvature class over a surface -/

section Surface

variable (o : Manifold.Orientation IB B (Fin 2)) {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

include o in
/-- **Without parallel sections of `𝔷_P` the central curvature class vanishes**: over a closed
orientable surface with `H⁰(Σ; 𝔷_P) = 0`, the class `[F^𝔷_A]` of every connection form is zero, as
it lies in `H²(Σ; 𝔷_P) = 0`. -/
theorem adCenterCurvatureClass_eq_zero_of_adCenterClosedForms_zero_eq_bot
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (h : adCenterClosedForms G P IB IG 0 = ⊥) : adCenterCurvatureClass hβ hA = 0 :=
  have := (adCenterCohomology.subsingleton_top_iff o).2 h
  Subsingleton.elim _ _

include o hβ in
/-- **Flat connections for an abelian Lie algebra.** A principal bundle over a closed orientable
surface whose compact structure group has an abelian Lie algebra carries a flat connection as soon
as `H⁰(Σ; 𝔷_P) = 0`. -/
theorem exists_isConnectionForm_gaugeCurvature_eq_zero_of_adCenterClosedForms_zero_eq_bot
    [IsLieAbelian (GroupLieAlgebra IG G)] (h : adCenterClosedForms G P IB IG 0 = ⊥) :
    ∃ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1,
      IsConnectionForm A ∧ gaugeCurvature β A = 0 := by
  obtain ⟨A, hA⟩ := exists_isConnectionForm (G := G) (P := P) (IB := IB) (IG := IG)
  exact (exists_isConnectionForm_gaugeCurvature_eq_zero_iff hβ hA).2
    (adCenterCurvatureClass_eq_zero_of_adCenterClosedForms_zero_eq_bot o hβ hA h)

end Surface

end TauCeti.PrincipalBundle
