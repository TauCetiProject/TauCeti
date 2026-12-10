/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Face.Submanifold
import TauCeti.Geometry.Manifold.GroupAction.Restrict

/-!
# The torus action on the preimage of a face of a moment polytope

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, with Hamiltonian
torus data and moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and suppose
that `dim M = 2 dim G`, so that `(M, σ, μ)` is a symplectic toric manifold. Write the moment
polytope `Δ = conv μ(M)` as the Delzant polytope of a facet presentation `c j ≤ ⟨y, i (u j)⟩` in an
integral lattice `i : N →+ 𝔤`. For a set `s` of facets let `F_s` be the face of `Δ` cut out by
them, `W_s = span {i (u j) | j ∈ s}`, of dimension `#s`, and `T_s = exp W_s` the corresponding
subtorus.

The preimage `Z_s = μ⁻¹(F_s)` of a nonempty face is an embedded symplectic submanifold of dimension
`2 (dim G - #s)`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_isSymplecticSubmanifoldEmbedding_preimage_facetFace`).
This file equips it with the residual torus action, which makes it a symplectic toric manifold for
the quotient torus `G ⧸ T_s`:

* **The action.** The moment map of Hamiltonian torus data is invariant, so `G` preserves the
  preimage of every subset of `𝔤*` and acts on it
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.preimageMulAction`).
* **Hamiltonian torus data on the face.** For the submanifold structure of `Z_s`, the action of
  `G` on `Z_s` is smooth, and the restricted form `σ|_{Z_s}`, which is symplectic, carries
  Hamiltonian torus data with moment map `μ|_{Z_s}`
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hamiltonianTorusData_preimage_facetFace`).
* **The kernel is the subtorus of the face.** An element of `G` fixes every point of `Z_s` exactly
  when it lies in `T_s`
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.coe_ker_toPermHom_preimage_facetFace`): every
  point over `F_s` is fixed by `T_s`, and `T_s` is the whole stabilizer of a point over the
  relative interior of `F_s`. So the action descends to an effective action of `G ⧸ T_s`, of
  dimension `dim G - #s`, with Hamiltonian torus data
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.existsUnique_quotientKerToPermHom`), and `Z_s` has
  twice the dimension of this quotient torus.
* **The moment image is the face.** The image of `Z_s` under `μ` is `F_s`
  (`TauCeti.SmoothTwoForm.IsMomentMap.image_preimage_facetFace`), since `μ(M)` is convex and so
  is all of `Δ`.

The face submanifolds `μ⁻¹(F_s)`, with their residual torus actions, are the pieces of the
face-by-face description of a symplectic toric manifold used in Delzant's classification: the
neighbourhood of `μ⁻¹(F_s)` is modelled on its symplectic normal bundle, on which `T_s` acts.

## Main definitions

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.preimageMulAction`: the action of `G` on the
  preimage under the moment map of a subset of `𝔤*`.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_hamiltonianTorusData_preimage_facetFace`:
  the preimage of a face is a symplectic submanifold with a smooth action of `G` carrying
  Hamiltonian torus data.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.coe_ker_toPermHom_preimage_facetFace`: the kernel of
  that action is the subtorus `T_s`.
* `TauCeti.SmoothTwoForm.IsMomentMap.image_preimage_facetFace`: its moment image is the face.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–29.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The action on a preimage of the moment map -/

namespace HamiltonianTorusData

section Preimage

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The action on a preimage of the moment map.** The moment map of Hamiltonian torus data is
invariant (`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_smul_eq`), so `G` preserves the
preimage `μ⁻¹(F)` of every set `F` of covectors, read in the continuous dual `𝔤*`, and acts on it
by `g • y = g • (y : M)`. -/
@[instance_reducible]
def preimageMulAction (h : σ.HamiltonianTorusData μ) (F : Set (StrongDual ℝ E)) :
    MulAction G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F) where
  smul g y := ⟨g • (y : M), by
    rw [mem_preimage, h.apply_smul_eq]
    exact y.property⟩
  one_smul y := Subtype.ext (one_smul G (y : M))
  mul_smul g g' y := Subtype.ext (mul_smul g g' (y : M))

/-- `G` acts on a preimage of the moment map as it acts on `M`. -/
@[simp]
theorem coe_smul_preimageMulAction (h : σ.HamiltonianTorusData μ) (F : Set (StrongDual ℝ E))
    (g : G) (y : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F) :
    letI := h.preimageMulAction F
    ((g • y : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F) : M) =
      g • (y : M) :=
  (rfl)

end Preimage

/-! ### The torus action on the preimage of a face -/

section Face

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  [FaithfulSMul G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ι N : Type*} [Finite ι] [AddCommGroup N] {i : N →+ E} {u : ι → N} {c : ι → ℝ} {s : Set ι}

omit [PreconnectedSpace G] in
/-- **The kernel of the torus action on the preimage of a face is its subtorus.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, with Hamiltonian torus data and moment map `μ`, and with
`dim M ≤ 2 dim G`. Suppose that the moment polytope is the Delzant polytope of a facet presentation
`c j ≤ ⟨y, i (u j)⟩` in an integral lattice. Then an element of `G` fixes every point of the
preimage of a nonempty face `F_s` exactly when it lies in the subtorus
`T_s = exp (span {i (u j) | j ∈ s})`. So `G ⧸ T_s` acts effectively on `μ⁻¹(F_s)`. -/
theorem coe_ker_toPermHom_preimage_facetFace (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E)
    (hi : Toric.IsIntegralLattice i) (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) :
    letI := h.preimageMulAction (Toric.facetFace i u c s)
    ((MulAction.toPermHom G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s)).ker : Set G) =
      mulInvariantExp (I := I) (G := G) ''
        (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E) := by
  let := h.preimageMulAction (Toric.facetFace i u c s)
  -- The subtorus `T_s` is the stabilizer of a point `y₀` over the relative interior of `F_s`.
  obtain ⟨y₀, hy₀⟩ := h.toIsMomentMap.exists_activeSet_eq hσ h.mpullback_smul hi hD hΔ hs
  have hy₀Δ : (LinearMap.toContinuousLinearMap (μ y₀) : StrongDual ℝ E) ∈
      Toric.facetPolyhedron i u c := hΔ ▸ subset_convexHull ℝ _ (mem_range_self y₀)
  have hstab := by
    open IsMomentMap in
    exact coe_stabilizer_eq_image_mulInvariantExp_span_image_of_mem_intrinsicInterior_facetFace
      h.toIsMomentMap hσ h.mpullback_smul hdim hi hD hΔ
      ((hD.mem_intrinsicInterior_facetFace_iff hi hs).2 ⟨hy₀Δ, hy₀⟩)
  ext g
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · -- An element of the kernel fixes `y₀`, which lies over `F_s`.
    have hgy₀ := congrArg Subtype.val
      (Equiv.Perm.ext_iff.1 hg ⟨y₀, hy₀ ▸ Toric.mem_facetFace_activeSet hy₀Δ⟩)
    rw [← hstab]
    exact MulAction.mem_stabilizer_iff.2 hgy₀
  · -- Every point over `F_s` is fixed by `T_s`.
    rintro ⟨ξ, hξ, rfl⟩
    refine Equiv.ext fun y ↦ Subtype.ext ?_
    exact h.toIsMomentMap.mulInvariantExp_smul_eq_of_mem_facetFace hσ h.mpullback_smul hdim hΔ
      y.property hξ

/-- **The preimage of a face is a Hamiltonian torus manifold.** Let a compact commutative Lie
group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, with Hamiltonian torus data and moment map `μ`, and with `dim M = 2 dim G`. Suppose that
the moment polytope is the Delzant polytope of a facet presentation `c j ≤ ⟨y, i (u j)⟩` in an
integral lattice. Then the preimage of a nonempty face `F_s` is a smooth manifold of dimension
`2 (dim G - #s)`, modelled on any subspace `L` of the model of that dimension, whose inclusion into
`M` is a symplectic submanifold embedding, with tangent space at `y` the tangent vectors fixed by
the differential of `exp ξ` for every `ξ ∈ span {i (u j) | j ∈ s}`, and on which the action of `G`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.preimageMulAction`) is smooth. The restricted form
`σ|_{μ⁻¹(F_s)}` is symplectic and carries Hamiltonian torus data with moment map `μ|_{μ⁻¹(F_s)}`.

The kernel of this action is the subtorus `T_s` of the face
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.coe_ker_toPermHom_preimage_facetFace`), of dimension
`#s`, and its moment image is `F_s` (`TauCeti.SmoothTwoForm.IsMomentMap.image_preimage_facetFace`).
-/
theorem exists_hamiltonianTorusData_preimage_facetFace (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    (hi : Toric.IsIntegralLattice i) (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (hs : (Toric.facetFace i u c s).Nonempty) {L : Submodule ℝ E'}
    (hL : finrank ℝ L = 2 * (finrank ℝ E - s.ncard)) :
    ∃ C : ChartedSpace L ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s), letI := C
      letI := h.preimageMulAction (Toric.facetFace i u c s)
      ∃ (_ : IsManifold 𝓘(ℝ, L) ∞ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
          StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s))
        (hZ : hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
          (Subtype.val : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
            Toric.facetFace i u c s → M))
        (_ : ContMDiffSMul I 𝓘(ℝ, L) ∞ G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
          StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s)),
        (∀ (y : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
            Toric.facetFace i u c s) (v : TangentSpace 𝓘(ℝ, E') (y : M)),
          v ∈ LinearMap.range (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E') Subtype.val y).toLinearMap ↔
            ∀ ξ ∈ Submodule.span ℝ ((fun j ↦ i (u j)) '' s),
              mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun x : M ↦ mulInvariantExp (I := I) (G := G) ξ • x) y v =
                v) ∧
        SmoothTwoForm.IsSymplectic
          (SmoothForm.mpullback Subtype.val hZ.isSmoothEmbedding.contMDiff σ) ∧
          HamiltonianTorusData (SmoothForm.mpullback Subtype.val hZ.isSmoothEmbedding.contMDiff σ)
            (μ ∘ Subtype.val) := by
  obtain ⟨C, hman, hZ, hT⟩ :=
    h.toIsMomentMap.exists_isSymplecticSubmanifoldEmbedding_preimage_facetFace hσ h.mpullback_smul
      hdim hi hD hΔ hs hL
  let := C
  let := h.preimageMulAction (Toric.facetFace i u c s)
  -- The action is smooth because the inclusion is a smooth embedding intertwining the actions.
  have hsmul : ContMDiffSMul I 𝓘(ℝ, L) ∞ G ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
      StrongDual ℝ E)) ⁻¹' Toric.facetFace i u c s) :=
    hZ.isSmoothEmbedding.contMDiffSMul contMDiff_id fun _ _ ↦ rfl
  exact ⟨C, hman, hZ, hsmul, hT, hZ.isSymplectic_mpullback hσ,
    h.mpullback hZ.isSmoothEmbedding.contMDiff fun _ _ ↦ rfl⟩

end Face

end HamiltonianTorusData

/-! ### The moment image of the preimage of a face -/

namespace IsMomentMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ι N : Type*} [AddCommGroup N] {i : N →+ E} {u : ι → N} {c : ι → ℝ}

/-- **The moment image of the preimage of a face is the face.** Let a compact commutative Lie group
`G` act smoothly on a compact connected symplectic manifold `(M, σ)` without boundary, preserving
`σ`, with moment map `μ`, and suppose that the moment polytope `conv μ(M)` is cut out by the
inequalities `c j ≤ ⟨y, i (u j)⟩`. Then `μ` maps the preimage of every face `F_s` onto `F_s`: the
image of `μ` is convex, so it is the whole moment polytope. -/
theorem image_preimage_facetFace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (s : Set ι) :
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ''
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
          Toric.facetFace i u c s) =
      Toric.facetFace i u c s := by
  refine image_preimage_eq_of_subset fun x hx ↦ ?_
  rw [← (h.convex_range_toContinuousLinearMap hσ hG).convexHull_eq, ← hΔ]
  exact Toric.facetFace_subset_facetPolyhedron s hx

end IsMomentMap

end TauCeti.SmoothTwoForm
