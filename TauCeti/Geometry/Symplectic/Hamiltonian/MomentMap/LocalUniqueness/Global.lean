/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Stabilizer
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Isomorphisms of symplectic toric manifolds over the whole polytope

Let a torus `G` act smoothly and effectively on two compact connected symplectic manifolds
`(M₁, σ₁)` and `(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`,
and with `dim M₁ = 2 dim G` and `dim M₂ ≤ 2 dim G`: two symplectic toric manifolds for the same
torus. Let `Θ : M₁ → M₂` be a smooth map which pulls `σ₂` back to `σ₁`, commutes with the action
and satisfies `μ₂ ∘ Θ = μ₁` at every point: a local isomorphism over all of `𝔤*`, in the language
of `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Glue`. This file proves that
`Θ` is an equivariant symplectomorphism intertwining the moment maps
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_diffeomorph_coe_eq_of_isSymplecticMap`).

The uniqueness half of Delzant's classification builds local isomorphisms over the pieces of a
cover of the moment polytope and glues them into one map `Θ` defined over the whole polytope. This
file supplies the last step: such a map needs no further inverse construction.

* **Local diffeomorphism.** The differential of a symplectic map out of a nondegenerate form is
  injective (`TauCeti.SmoothTwoForm.IsSymplecticMap.mfderiv_injective`). This forces
  `dim M₁ ≤ dim M₂ ≤ 2 dim G = dim M₁`, so the dimensions agree and `Θ` is a local diffeomorphism
  by the inverse function theorem.
* **Surjectivity.** The image of `Θ` is open, as `Θ` is a local diffeomorphism, and compact, hence
  closed in the Hausdorff space `M₂`. As `M₂` is connected and `M₁` is nonempty, `Θ` is onto.
* **Injectivity.** If `Θ x = Θ y`, then `μ₁ x = μ₁ y`, so `y = g • x` for some `g ∈ G`, because
  the fibres of the moment map of a symplectic toric manifold are orbits
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_eq_apply_iff_exists_smul_eq`). Then
  `g • Θ x = Θ x`, so `g` fixes `Θ x`. Stabilizers of a symplectic toric manifold are exponentials
  of isotropy algebras, and the injective equivariant differential of `Θ` identifies the isotropy
  algebras of `x` and `Θ x`, so `x` and `Θ x` have the same stabilizer
  (`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_of_map_smul`), and `g` fixes `x`
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.injective_of_isSymplecticMap`).

For injectivity, only `M₁` needs its fibres to be orbits; `M₂` enters only through its
stabilizers. The other two steps use the bound `dim M₂ ≤ 2 dim G`, the connectedness of `M₂` and
its Hausdorff property.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `injective_of_isSymplecticMap`: a differentiable equivariant symplectic map between symplectic
  toric manifolds intertwining the moment maps is injective.
* `exists_diffeomorph_coe_eq_of_isSymplecticMap`: a smooth one is an equivariant
  symplectomorphism intertwining the moment maps.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (uniqueness by gluing local models
  over the faces of the polytope).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 28–29.
-/

public section

noncomputable section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  [FaithfulSMul G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I I₂ ∞ G M₂]
  [FaithfulSMul G M₂]
  {σ₁ : SmoothTwoForm I₁ M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm I₂ M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)} {Θ : M₁ → M₂}

/-- **Equivariant symplectic maps of symplectic toric manifolds are injective.** Let a torus `G`
act smoothly and effectively on compact connected symplectic manifolds `(M₁, σ₁)` and `(M₂, σ₂)`
without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`, and with
`dim M₁ = 2 dim G` and `dim M₂ ≤ 2 dim G`. A differentiable map `Θ : M₁ → M₂` which pulls `σ₂`
back to `σ₁`, commutes with the action and satisfies `μ₂ ∘ Θ = μ₁` is injective. -/
theorem injective_of_isSymplecticMap (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ ≤ 2 * finrank ℝ E)
    (hΘ : MDifferentiable I₁ I₂ Θ) (hΘσ : σ₁.IsSymplecticMap σ₂ Θ)
    (hΘg : ∀ (g : G) (x : M₁), Θ (g • x) = g • Θ x) (hμΘ : ∀ x, μ₂ (Θ x) = μ₁ x) :
    Injective Θ := by
  intro x y hxy
  -- Points with the same image lie over the same point of `𝔤*`, so in the same orbit.
  obtain ⟨g, rfl⟩ := (h₁.apply_eq_apply_iff_exists_smul_eq hσ₁ hdim₁ x y).1
    (by rw [← hμΘ x, ← hμΘ y, hxy])
  -- `g` fixes `Θ x`, so it fixes `x`, which has the same stabilizer.
  have hg : g ∈ MulAction.stabilizer G (Θ x) := by
    rw [MulAction.mem_stabilizer_iff, ← hΘg, hxy]
  rw [← h₂.toIsMomentMap.stabilizer_eq_of_map_smul hσ₂ h₂.mpullback_smul hdim₂ (hΘ x)
    (hΘg · x) (hΘσ.mfderiv_injective hσ₁.isNondegenerate x)] at hg
  exact (MulAction.mem_stabilizer_iff.1 hg).symm

/-- **Isomorphisms of symplectic toric manifolds over the whole polytope.** Let a torus `G` act
smoothly and effectively on nonempty compact connected symplectic manifolds `(M₁, σ₁)` and
`(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`, and with
`dim M₁ = 2 dim G` and `dim M₂ ≤ 2 dim G`. A smooth map `Θ : M₁ → M₂` which pulls `σ₂` back to
`σ₁`, commutes with the action and satisfies `μ₂ ∘ Θ = μ₁` is a symplectomorphism, whose inverse
also commutes with the action and intertwines the moment maps. -/
theorem exists_diffeomorph_coe_eq_of_isSymplecticMap [Nonempty M₁]
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ ≤ 2 * finrank ℝ E)
    (hΘ : ContMDiff I₁ I₂ ∞ Θ) (hΘσ : σ₁.IsSymplecticMap σ₂ Θ)
    (hΘg : ∀ (g : G) (x : M₁), Θ (g • x) = g • Θ x) (hμΘ : ∀ x, μ₂ (Θ x) = μ₁ x) :
    ∃ Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂, ⇑Φ = Θ ∧ σ₁.IsSymplectomorphism σ₂ Φ ∧
      (∀ (g : G) (y : M₂), Φ.symm (g • y) = g • Φ.symm y) ∧ ∀ y, μ₁ (Φ.symm y) = μ₂ y := by
  have hinj (x : M₁) : Injective (mfderiv I₁ I₂ Θ x) := hΘσ.mfderiv_injective hσ₁.isNondegenerate x
  -- An injective differential forces `dim M₁ ≤ dim M₂ ≤ 2 dim G = dim M₁`.
  have hdim : finrank ℝ E₁ = finrank ℝ E₂ := by
    have : finrank ℝ E₁ ≤ finrank ℝ E₂ := LinearMap.finrank_le_finrank_of_injective
      (f := (mfderiv I₁ I₂ Θ (Classical.arbitrary M₁) : E₁ →L[ℝ] E₂).toLinearMap)
      (hinj (Classical.arbitrary M₁))
    omega
  have hloc : IsLocalDiffeomorph I₁ I₂ ∞ Θ := fun x ↦
    isLocalDiffeomorphAt_of_injective_mfderiv hΘ.contMDiffOn isOpen_univ (mem_univ x)
      BoundarylessManifold.isInteriorPoint (by simp) (hinj x) hdim
  -- The image is open and compact, hence all of the connected space `M₂`.
  have hsurj : Surjective Θ := range_eq_univ.1 <|
    IsClopen.eq_univ ⟨(isCompact_range hΘ.continuous).isClosed, hloc.isOpen_range⟩
      (range_nonempty Θ)
  have hΘinj : Injective Θ := injective_of_isSymplecticMap h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂
    (hΘ.mdifferentiable (by simp)) hΘσ hΘg hμΘ
  set Φ := hloc.diffeomorphOfBijective ⟨hΘinj, hsurj⟩
  have hΦ : ⇑Φ = Θ := hloc.coe_diffeomorphOfBijective _
  refine ⟨Φ, hΦ, by rwa [isSymplectomorphism_iff, hΦ], fun g y ↦ hΘinj ?_, fun y ↦ ?_⟩
  · rw [← hΦ, Φ.apply_symm_apply, hΦ, hΘg, ← hΦ, Φ.apply_symm_apply]
  · rw [← hμΘ, ← hΦ, Φ.apply_symm_apply]

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
