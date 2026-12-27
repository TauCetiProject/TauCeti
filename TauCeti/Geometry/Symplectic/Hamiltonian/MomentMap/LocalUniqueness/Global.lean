/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Slice
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Stabilizer
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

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

The local diffeomorphism and injectivity arguments are pointwise, so they also apply to a *local
isomorphism over* an open set `V ⊆ 𝔤*`: a map with these properties at the points of `μ₁⁻¹(V)`. It
is injective there (`TauCeti.SmoothTwoForm.HamiltonianTorusData.injOn_of_isSymplecticMapOn`), and
when every value of `μ₂` is a value of `μ₁` it is a partial diffeomorphism from `μ₁⁻¹(V)` onto
`μ₂⁻¹(V)`
(`exists_partialDiffeomorph_coe_eq_of_isSymplecticMapOn`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`):
a point of `M₂` over `V` lies in the orbit of the image of a point of `M₁` over the same value.
So local isomorphisms assembled by gluing can be compared with each other as local models are.

The pieces to be glued are local models defined over full preimages of open sets of `𝔤*`. A
`G`-invariant open set contains the full preimage of a neighbourhood of the moment image of each of
its points (`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_isOpen_preimage_subset_of_smul_mem`).
Applied to the source and the target of an equivariant partial diffeomorphism intertwining the
moment maps, this shows that they contain the preimages in `M₁` and in `M₂` of one open set `W`
of `𝔤*`. In particular, when the two moment maps have the same image, the local model at any point
(`exists_partialDiffeomorph_of_convexHull_range_eventuallyEq` in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`) is defined over such a full preimage
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_partialDiffeomorph_preimage_subset`).

## Main results

All in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `injOn_of_isSymplecticMapOn`, `injective_of_isSymplecticMap`: a differentiable equivariant
  symplectic map between symplectic toric manifolds intertwining the moment maps is injective, on
  a set where it has these properties, or everywhere.
* `exists_diffeomorph_coe_eq_of_isSymplecticMap`: a smooth one is an equivariant
  symplectomorphism intertwining the moment maps.
* `exists_partialDiffeomorph_coe_eq_of_isSymplecticMapOn`: a local isomorphism over an open set
  `V` is a partial diffeomorphism from `μ₁⁻¹(V)` onto `μ₂⁻¹(V)`.
* `exists_isOpen_preimage_subset_source_target`: an equivariant partial diffeomorphism of symplectic
  toric manifolds intertwining the moment maps is defined over a neighbourhood of the moment image
  of each point of its source.
* `exists_partialDiffeomorph_preimage_subset`: over every point of the common moment image, there
  is a local model defined over the full preimages of a neighbourhood.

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

/-- **Equivariant symplectic maps of symplectic toric manifolds are injective on a set.** Let a
torus `G` act smoothly and effectively on compact connected symplectic manifolds `(M₁, σ₁)` and
`(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`, and with
`dim M₁ = 2 dim G` and `dim M₂ ≤ 2 dim G`. A map `Θ : M₁ → M₂` which at every point of a set `s`
is differentiable, pulls `σ₂` back to `σ₁`, commutes with the action and satisfies
`μ₂ (Θ x) = μ₁ x` is injective on `s`. -/
theorem injOn_of_isSymplecticMapOn (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ ≤ 2 * finrank ℝ E) {s : Set M₁}
    (hΘ : ∀ x ∈ s, MDifferentiableAt I₁ I₂ Θ x) (hΘσ : σ₁.IsSymplecticMapOn σ₂ Θ s)
    (hΘg : ∀ x ∈ s, ∀ g : G, Θ (g • x) = g • Θ x) (hμΘ : ∀ x ∈ s, μ₂ (Θ x) = μ₁ x) :
    InjOn Θ s := by
  intro x hx y hy hxy
  -- Points with the same image lie over the same point of `𝔤*`, so in the same orbit.
  obtain ⟨g, rfl⟩ := (h₁.apply_eq_apply_iff_exists_smul_eq hσ₁ hdim₁ x y).1
    (by rw [← hμΘ x hx, ← hμΘ _ hy, hxy])
  -- `g` fixes `Θ x`, so it fixes `x`, which has the same stabilizer.
  have hg : g ∈ MulAction.stabilizer G (Θ x) := by
    rw [MulAction.mem_stabilizer_iff, ← hΘg x hx, hxy]
  rw [← h₂.toIsMomentMap.stabilizer_eq_of_map_smul hσ₂ h₂.mpullback_smul hdim₂ (hΘ x hx)
    (hΘg x hx) (hΘσ.mfderiv_injective hσ₁.isNondegenerate hx)] at hg
  exact (MulAction.mem_stabilizer_iff.1 hg).symm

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
    Injective Θ :=
  injOn_univ.1 <| injOn_of_isSymplecticMapOn h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂
    (fun x _ ↦ hΘ x) (hΘσ.isSymplecticMapOn univ) (fun x _ g ↦ hΘg g x) fun x _ ↦ hμΘ x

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

/-- **Local isomorphisms of symplectic toric manifolds are partial diffeomorphisms.** Let a torus
`G` act smoothly and effectively on two nonempty compact connected symplectic manifolds `(M₁, σ₁)`
and `(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`, with
`dim M₁ = dim M₂ = 2 dim G`, and such that every value of `μ₂` is a value of `μ₁`. Let `V` be an
open set of `𝔤*`, and let `Θ : M₁ → M₂` be smooth, pull `σ₂` back to `σ₁`, commute with the
action and satisfy `μ₂ (Θ x) = μ₁ x` at every point `x` over `V`. Then `Θ` is a partial
diffeomorphism from `μ₁⁻¹(V)` onto `μ₂⁻¹(V)`. -/
theorem exists_partialDiffeomorph_coe_eq_of_isSymplecticMapOn [Nonempty M₁]
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (hμ : range μ₂ ⊆ range μ₁)
    {V : Set (StrongDual ℝ E)} (hV : IsOpen V)
    (hΘ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ V →
      ContMDiffAt I₁ I₂ ∞ Θ x)
    (hΘσ : σ₁.IsSymplecticMapOn σ₂ Θ
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' V))
    (hΘg : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ V →
      ∀ g : G, Θ (g • x) = g • Θ x)
    (hμΘ : ∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ V → μ₂ (Θ x) = μ₁ x) :
    ∃ Ψ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, ⇑Ψ = Θ ∧
      Ψ.source = (fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' V ∧
      Ψ.target = (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' V := by
  set p₁ : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  have hs : IsOpen (p₁ ⁻¹' V) :=
    hV.preimage h₁.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  -- `Θ` is a local diffeomorphism over `V`, since its differential is injective, and injective
  -- there, since it is an equivariant symplectic map intertwining the moment maps.
  have hloc : IsLocalDiffeomorphOn I₁ I₂ ∞ Θ (p₁ ⁻¹' V) := fun x ↦
    isLocalDiffeomorphAt_of_injective_mfderiv (fun y hy ↦ (hΘ y hy).contMDiffWithinAt) hs x.property
      BoundarylessManifold.isInteriorPoint (by simp)
      (hΘσ.mfderiv_injective hσ₁.isNondegenerate x.property) (by omega)
  have hinj : InjOn Θ (p₁ ⁻¹' V) := injOn_of_isSymplecticMapOn h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂.le
    (fun x hx ↦ (hΘ x hx).mdifferentiableAt (by simp)) hΘσ hΘg hμΘ
  refine ⟨hloc.partialDiffeomorphOfInjOn hs hinj, hloc.coe_partialDiffeomorphOfInjOn hs hinj,
    hloc.partialDiffeomorphOfInjOn_source hs hinj, ?_⟩
  rw [hloc.partialDiffeomorphOfInjOn_target hs hinj]
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [mem_preimage, hμΘ x hx]
  -- A point over `V` in `M₂` lies in the orbit of the image of a point over the same value.
  obtain ⟨x, hx⟩ := hμ (mem_range_self y)
  have hxV : p₁ x ∈ V := by rwa [mem_preimage, ← hx] at hy
  obtain ⟨g, hg⟩ := (h₂.apply_eq_apply_iff_exists_smul_eq hσ₂ hdim₂ (Θ x) y).1
    (by rw [hμΘ x hxV, hx])
  refine ⟨g • x, ?_, by rw [hΘg x hxV, hg]⟩
  rwa [mem_preimage, show p₁ (g • x) = p₁ x by simp only [p₁, h₁.apply_smul_eq]]

omit [T2Space G] [IsTopologicalGroup G] in
/-- **Local models of symplectic toric manifolds are defined over full preimages.** Let a torus `G`
act smoothly and effectively on two compact connected symplectic manifolds `(M₁, σ₁)` and
`(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`, and with
`dim M₁ = dim M₂ = 2 dim G`. Let `Ψ` be a partial diffeomorphism from `M₁` to `M₂` which is
`G`-equivariant and intertwines the moment maps on its source. Then for every `x` in the source of
`Ψ` there is an open neighbourhood `W` of `μ₁(x)` whose preimages `μ₁⁻¹(W)` and `μ₂⁻¹(W)` lie in
the source and in the target of `Ψ`. -/
theorem exists_isOpen_preimage_subset_source_target (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (Ψ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞)
    (hΨg : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x)
    (hμΨ : ∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) {x : M₁} (hx : x ∈ Ψ.source) :
    ∃ W : Set (StrongDual ℝ E), IsOpen W ∧
      (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.source ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.target := by
  obtain ⟨W₁, hW₁, hxW₁, hW₁s⟩ := h₁.exists_isOpen_preimage_subset_of_smul_mem hσ₁ hdim₁
    Ψ.open_source (fun g x hx ↦ (hΨg g x hx).1) hx
  -- The target is invariant, since `Ψ` is equivariant on its source.
  have htg (g : G) (y : M₂) (hy : y ∈ Ψ.target) : g • y ∈ Ψ.target := by
    obtain ⟨hgs, hgΨ⟩ := hΨg g _ (Ψ.map_target hy)
    rw [Ψ.right_inv hy] at hgΨ
    exact hgΨ ▸ Ψ.map_source hgs
  obtain ⟨W₂, hW₂, hxW₂, hW₂t⟩ := h₂.exists_isOpen_preimage_subset_of_smul_mem hσ₂ hdim₂
    Ψ.open_target htg (Ψ.map_source hx)
  rw [hμΨ x hx] at hxW₂
  exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hxW₁, hxW₂⟩, fun y hy ↦ hW₁s hy.1, fun y hy ↦ hW₂t hy.2⟩

end SmoothTwoForm.HamiltonianTorusData

/-! ### Local models over full preimages -/

namespace SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G] [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I 𝓘(ℝ, E₂) ∞ G M₂]
  [FaithfulSMul G M₂]
  {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Local models over full preimages.** Let `M₁` and `M₂` be symplectic toric manifolds for the
same torus whose moment maps have the same image. Every point `x₁ ∈ M₁` lies over an equivariant
partial diffeomorphism `Ψ` intertwining the moment maps whose source and target contain the
preimages in `M₁` and in `M₂` of an open neighbourhood `W` of `μ₁(x₁)`. -/
theorem exists_partialDiffeomorph_preimage_subset (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (hμ : range μ₁ = range μ₂) (x₁ : M₁) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞,
      (∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x) ∧
      σ₁.IsSymplecticMapOn σ₂ Ψ Ψ.source ∧ (∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) ∧
      ∃ W : Set (StrongDual ℝ E), IsOpen W ∧
        (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E) ∈ W ∧
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.source ∧
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.target := by
  have hrange : (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E) := by
    -- Both ranges are images under `LinearMap.toContinuousLinearMap`, which `range_comp` needs
    -- written as composites.
    change range (LinearMap.toContinuousLinearMap ∘ μ₁) =
      range (LinearMap.toContinuousLinearMap ∘ μ₂)
    rw [range_comp, range_comp, hμ]
  -- Compare `x₁` with a point `x₂` of `M₂` over the same value; the polytopes agree everywhere.
  obtain ⟨x₂, hx₂⟩ : μ₁ x₁ ∈ range μ₂ := hμ ▸ mem_range_self x₁
  obtain ⟨Ψ, hxΨ, -, hg, hσ, hμΨ⟩ := exists_partialDiffeomorph_of_convexHull_range_eventuallyEq
    h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hx₂.symm (by rw [hrange])
  obtain ⟨W, hW, hxW, hs, ht⟩ :=
    exists_isOpen_preimage_subset_source_target h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ Ψ hg hμΨ hxΨ
  exact ⟨Ψ, hg, isSymplecticMapOn_iff.2 hσ, hμΨ, W, hW, hxW, hs, ht⟩

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
