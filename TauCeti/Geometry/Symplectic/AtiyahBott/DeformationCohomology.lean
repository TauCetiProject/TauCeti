/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Stabilizer
public import TauCeti.Geometry.Symplectic.AtiyahBott.PrincipalBundle
import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Integration

/-!
# The Atiyah–Bott form on the first cohomology of a connection

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a connection
form. The Atiyah–Bott form `Ω(a, b) = ∫_Σ κ(a ∧ b)` on the tensorial one-forms
(`TauCeti.PrincipalBundle.atiyahBottForm`) is the symplectic form of the space of connections.
This file shows that it descends to the first cohomology
`H¹_A(Σ; ad P) = ker d_A / im d_A` of the deformation complex
(`TauCeti.PrincipalBundle.adCohomologyOne`), which at a flat connection is the space of
first-order deformations of `A` among flat connections modulo the infinitesimal gauge action. The
descended form is the wedge-and-integration pairing `([a], [b]) ↦ ∫_Σ κ(a ∧ b)`.

* **Integration by parts.** For a tensorial one-form `b` and a section `ξ` of the adjoint bundle,
  `∫_Σ κ(d_A b, ξ) = -Ω(d_A ξ, b)`
  (`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv`): the case of a
  one-form and a section of integration by parts in all degrees
  (`TauCeti.PrincipalBundle.integralTopFormₗ_cast_adPairing_adCovariantExtDeriv`), as `κ` is
  symmetric.
* **The infinitesimal gauge directions are Ω-orthogonal to the closed forms.** If `d_A b = 0`,
  then `Ω(d_A ξ, b) = 0`
  (`TauCeti.PrincipalBundle.atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker`). Dually, if
  `d_A ξ = 0`, then `∫_Σ κ(d_A b, ξ) = 0` for every `b`
  (`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker`),
  so the pairing of two-forms with parallel sections, the moment map pairing, kills the image
  of `d_A`. No flatness is needed for either statement.
* **The descended form.** Hence `Ω` restricted to the closed tensorial one-forms descends to a
  bilinear form on `H¹_A(Σ; ad P)`
  (`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm`) with
  `Ω([a], [b]) = Ω(a, b)`. It is alternating
  (`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_isAlt`) and invariant under the
  isomorphisms `H¹_A ≃ H¹_(Φ_u^* A)` induced by gauge transformations
  (`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_gaugeEquiv`). In particular the
  stabilizer of `A` acts on `H¹_A(Σ; ad P)` by isometries of the form
  (`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_stabilizerRep`).

When the curvature of `A` takes values in the centre of `𝔤`, for instance for a flat
connection, and `κ` is nondegenerate, the descended form is nondegenerate, which is twisted Poincaré
duality for the flat local system `ad P`
(`TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology.Duality`). Its identification with
the cup product of that local system is not proved here.

## Main definitions

* `TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm`: the Atiyah–Bott form on
  `H¹_A(Σ; ad P)`.

## Main results

* `TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_adCovariantExtDeriv`:
  `∫_Σ κ(d_A b, ξ) = -Ω(d_A ξ, b)`.
* `TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_mk_mk`: `Ω([a], [b]) = Ω(a, b)`.
* `TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_isAlt`: the descended form is
  alternating.
* `TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_gaugeEquiv`: it is gauge invariant.
* `TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_stabilizerRep`: it is invariant under the
  representation of the stabilizer of `A`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the symplectic form on the tangent spaces `H¹` of
  the moduli space of flat connections).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), §1.2 (the alternating pairing on `H¹_A(Σ; ad P)` given by `κ`, wedge and integration).
-/

public section

noncomputable section

open Bundle Function Manifold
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

/-! ### Integration by parts -/

/-- **Integration by parts for the covariant derivative** on a closed oriented surface: for a
tensorial one-form `b` and a section `ξ` of the adjoint bundle,
`∫_Σ κ(d_A b, ξ) = -Ω(d_A ξ, b)`. This is the case `k = 1`, `l = 0` of
`TauCeti.PrincipalBundle.integralTopFormₗ_cast_adPairing_adCovariantExtDeriv`, with the last pairing
swapped by the symmetry of `κ`. -/
theorem integralTopFormₗ_adPairing_adCovariantExtDeriv (hκs : ∀ u v, κ u v = κ v u)
    (hA : IsConnectionForm A)
    (b : adTensorialForms G P IB IG 1) (ξ : adTensorialForms G P IB IG 0) :
    SmoothForm.integralTopFormₗ o (adPairing κ hκ (adCovariantExtDeriv hβ hA b) ξ) =
      -atiyahBottForm hκ o (adCovariantDeriv hβ hA ξ) b := by
  -- Integration by parts for `k = 1` and `l = 0`, where the degree transports are trivial.
  have h := integralTopFormₗ_cast_adPairing_adCovariantExtDeriv (k := 1) (l := 0) hκ o hβ hA b ξ
  rw [adCovariantExtDeriv_eq_adCovariantDeriv,
    adPairing_swap hκs (adCovariantDeriv hβ hA ξ) b] at h
  simp only [LinearEquiv.cast_apply, cast_eq] at h
  refine h.trans ?_
  rw [map_neg, atiyahBottForm_apply, SmoothForm.integralTopFormₗ_apply]
  ring

/-- **The infinitesimal gauge directions are Ω-orthogonal to the closed one-forms**: if
`d_A b = 0`, then `Ω(d_A ξ, b) = 0` for every section `ξ` of the adjoint bundle. -/
theorem atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker (hκs : ∀ u v, κ u v = κ v u)
    (hA : IsConnectionForm A)
    {b : adTensorialForms G P IB IG 1} (hb : b ∈ LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA))
    (ξ : adTensorialForms G P IB IG 0) :
    atiyahBottForm hκ o (adCovariantDeriv hβ hA ξ) b = 0 := by
  have h := integralTopFormₗ_adPairing_adCovariantExtDeriv hκ o hβ hκs hA b ξ
  rw [LinearMap.mem_ker.1 hb, map_zero, LinearMap.zero_apply, map_zero] at h
  exact neg_eq_zero.1 h.symm

/-- **Parallel sections annihilate the exact two-forms**: if `d_A ξ = 0`, then
`∫_Σ κ(d_A b, ξ) = 0` for every tensorial one-form `b`. So the moment map pairing
`c ↦ ∫_Σ κ(c, ξ)` of a parallel section factors through the two-forms modulo the image of
`d_A`. -/
theorem integralTopFormₗ_adPairing_adCovariantExtDeriv_eq_zero_of_mem_ker
    (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA)) (b : adTensorialForms G P IB IG 1) :
    SmoothForm.integralTopFormₗ o (adPairing κ hκ (adCovariantExtDeriv hβ hA b) ξ) = 0 := by
  rw [integralTopFormₗ_adPairing_adCovariantExtDeriv hκ o hβ hκs hA, LinearMap.mem_ker.1 hξ,
    map_zero, LinearMap.zero_apply, neg_zero]

/-! ### The Atiyah–Bott form on the first cohomology -/

namespace adCohomologyOne

/-- The **Atiyah–Bott form on the first cohomology** `H¹_A(Σ; ad P)`: the bilinear form
`([a], [b]) ↦ Ω(a, b) = ∫_Σ κ(a ∧ b)` on the classes of closed tensorial one-forms. It is well
defined since `Ω(d_A ξ, b) = 0` when `d_A b = 0`
(`TauCeti.PrincipalBundle.atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker`) and `Ω` is
antisymmetric. -/
def atiyahBottForm (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A) :
    LinearMap.BilinForm ℝ (adCohomologyOne hβ hA) :=
  ((PrincipalBundle.atiyahBottForm hκ o).compl₁₂
      (LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)).subtype
      (LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)).subtype).liftQ₂ _ _
    (fun a ha ↦ by
      obtain ⟨ξ, hξ⟩ := (mem_comap_range_adCovariantDeriv_iff hβ hA).1 ha
      refine LinearMap.mem_ker.2 (LinearMap.ext fun b ↦ ?_)
      rw [LinearMap.compl₁₂_apply, LinearMap.zero_apply, Submodule.coe_subtype, ← hξ]
      exact atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker hκ o hβ hκs hA b.property ξ)
    (fun b hb ↦ by
      obtain ⟨ξ, hξ⟩ := (mem_comap_range_adCovariantDeriv_iff hβ hA).1 hb
      refine LinearMap.mem_ker.2 (LinearMap.ext fun a ↦ ?_)
      rw [LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.zero_apply,
        Submodule.coe_subtype, ← hξ, atiyahBottForm_swap hκ o hκs,
        atiyahBottForm_adCovariantDeriv_eq_zero_of_mem_ker hκ o hβ hκs hA a.property ξ,
        neg_zero])

/-- The Atiyah–Bott form of two classes is the Atiyah–Bott form of representatives:
`Ω([a], [b]) = Ω(a, b)`. -/
@[simp]
theorem atiyahBottForm_mk_mk (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A)
    (a b : LinearMap.ker (adCovariantExtDeriv (k := 1) hβ hA)) :
    atiyahBottForm hκ o hβ hκs hA (mk hβ hA a) (mk hβ hA b) =
      PrincipalBundle.atiyahBottForm hκ o (a : adTensorialForms G P IB IG 1) b := by
  rw [mk_apply, mk_apply, atiyahBottForm, LinearMap.liftQ₂_mk, LinearMap.compl₁₂_apply,
    Submodule.coe_subtype]

/-- The Atiyah–Bott form on `H¹_A(Σ; ad P)` is alternating. -/
theorem atiyahBottForm_isAlt (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A) :
    (atiyahBottForm hκ o hβ hκs hA).IsAlt := by
  intro x
  obtain ⟨a, rfl⟩ := mk_surjective hβ hA x
  rw [atiyahBottForm_mk_mk]
  exact PrincipalBundle.atiyahBottForm_isAlt hκ o hκs (a : adTensorialForms G P IB IG 1)

/-- **The Atiyah–Bott form on the first cohomology is gauge invariant**: the isomorphism
`H¹_A ≃ H¹_(Φ_u^* A)` induced by a gauge transformation `u` preserves it. -/
@[simp]
theorem atiyahBottForm_gaugeEquiv (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG)
    (x y : adCohomologyOne hβ hA) :
    atiyahBottForm hκ o hβ hκs (hA.mpullback_gaugeMap u.property) (gaugeEquiv hβ hA u x)
        (gaugeEquiv hβ hA u y) =
      atiyahBottForm hκ o hβ hκs hA x y := by
  obtain ⟨a, rfl⟩ := mk_surjective hβ hA x
  obtain ⟨b, rfl⟩ := mk_surjective hβ hA y
  rw [gaugeEquiv_mk, gaugeEquiv_mk, atiyahBottForm_mk_mk, atiyahBottForm_mk_mk]
  exact PrincipalBundle.atiyahBottForm_gaugePullback hκ o u a b

/-- **The stabilizer of a connection preserves the Atiyah–Bott form on its first cohomology**:
`Ω(u · x, u · y) = Ω(x, y)` for `x`, `y` in `H¹_A(Σ; ad P)` and `u` in the stabilizer of `A`. -/
@[simp]
theorem atiyahBottForm_stabilizerRep (hκs : ∀ u v, κ u v = κ v u) (hA : IsConnectionForm A)
    (u : gaugeStabilizer A) (x y : adCohomologyOne hβ hA) :
    atiyahBottForm hκ o hβ hκs hA (stabilizerRep hβ hA u x) (stabilizerRep hβ hA u y) =
      atiyahBottForm hκ o hβ hκs hA x y := by
  obtain ⟨a, rfl⟩ := mk_surjective hβ hA x
  obtain ⟨b, rfl⟩ := mk_surjective hβ hA y
  rw [stabilizerRep_mk, stabilizerRep_mk, atiyahBottForm_mk_mk, atiyahBottForm_mk_mk]
  exact PrincipalBundle.atiyahBottForm_gaugePullback hκ o (u : gaugeGroup G P IB IG)⁻¹ a b

end adCohomologyOne

end TauCeti.PrincipalBundle
