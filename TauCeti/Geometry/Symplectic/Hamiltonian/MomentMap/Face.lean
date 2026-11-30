/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Interior
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Stabilizer
public import TauCeti.Geometry.Toric.Delzant.NormalFan
import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy

/-!
# Isotropy subtori over the faces of the moment polytope

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic
toric manifold; the results below only use `dim M ≤ 2 dim G`. Write the moment polytope
`Δ = conv μ(M)` by finitely many inequalities `c j ≤ ⟨y, i (u j)⟩` with inward normals
`i (u j) ∈ 𝔤`, as every symplectic toric moment polytope can be
(`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isDelzant_facetPolyhedron_eq_convexHull_range`).
This file proves that **the isotropy algebra of a point is spanned by the normals of the facets
through its image**:

`𝔤_x = span {i (u j) | ⟨μ(x), i (u j)⟩ = c j}`

(`TauCeti.SmoothTwoForm.IsMomentMap.toSubmodule_isotropy_eq_span_image_activeSet`). As
stabilizers of a symplectic toric manifold are the exponentials of their isotropy algebras
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp`), the stabilizer of
`x` is the subtorus `exp (span {i (u j)})` spanned by these normals. For a Delzant presentation the
points over the relative interior of the face `F_s` cut out by a set `s` of facets are exactly the
points lying on the facets in `s` and no others, so all of them have the same isotropy algebra
`span {i (u j) | j ∈ s}`, of dimension `#s`, the codimension of the face. Over the interior of `Δ`
(`s = ∅`) this is the freeness of the action
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_mem_interior_convexHull_range`), and over
a vertex (`#s = dim G`) the point is fixed.

* **Active normals lie in `𝔤_x`.** If the facet `j` passes through `μ(x)`, the component
  `μ^{i (u j)}` attains its minimum `c j` at `x`, so `x` is a critical point of it, and
  `i (u j) ∈ 𝔤_x` (`TauCeti.SmoothTwoForm.IsMomentMap.mem_criticalPoints_iff_mem_isotropy`).
* **The linearized isotropy action is faithful.** If `ξ ∈ 𝔤_x` acts trivially on `T_x M`, the
  Hessians of `μ^ξ` and `μ^{-ξ}` at `x` vanish, so `x` is a minimum of both
  (`TauCeti.SmoothTwoForm.IsMomentMap.isMinOn_of_forall_criticalHessian_nonneg`) and `μ^ξ` is
  constant. Then `ξ_M` vanishes everywhere, every `exp (t ξ)` acts trivially, and effectiveness
  forces `ξ = 0` (`TauCeti.SmoothTwoForm.IsMomentMap.isotropyLinearization_injective`).
* **`𝔤_x` is spanned by minimized directions.** Since the linearized action is faithful, the
  `ξ ∈ 𝔤_x` with a positive semidefinite Hessian of `μ^ξ` at `x` span `𝔤_x`
  (`TauCeti.SmoothTwoForm.IsMomentMap.span_setOf_forall_criticalHessian_nonneg`), and for each of
  them `x` is a global minimum of `μ^ξ`. So `μ(x)` minimizes the pairing with `ξ` over `μ(M)`,
  hence over `Δ`, and `ξ` is a linear combination of the normals of the facets through `μ(x)`
  (`TauCeti.Toric.mem_span_image_activeSet_of_forall_le`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `isotropyLinearization_injective`: for an effective action, the isotropy algebra acts faithfully
  on the tangent space.
* `toSubmodule_isotropy_eq_span_image_activeSet`: the isotropy algebra of `x` is spanned by the
  normals of the facets through `μ(x)`.
* `coe_stabilizer_eq_image_mulInvariantExp_span_image_activeSet`: the stabilizer of `x` is the
  exponential of that span.
* `finrank_isotropy_eq_ncard_activeSet`: for a Delzant presentation, the isotropy algebra of `x`
  has dimension the number of facets through `μ(x)`.
* `toSubmodule_isotropy_eq_span_image_of_mem_intrinsicInterior_facetFace`,
  `coe_stabilizer_eq_image_mulInvariantExp_span_image_of_mem_intrinsicInterior_facetFace`: for a
  Delzant presentation, all points over the relative interior of the face `F_s` have isotropy
  algebra `span {i (u j) | j ∈ s}` and stabilizer its exponential.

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

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ι N : Type*} [AddCommGroup N] {i : N →+ E} {u : ι → N} {c : ι → ℝ}

/-- **The isotropy algebra acts faithfully on the tangent space.** Let a compact commutative Lie
group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`. The linearized action
`ξ ↦ A_ξ = d/dt|₀ d(exp (t ξ))_x` of the isotropy algebra `𝔤_x` on `T_x M` is injective. -/
theorem isotropyLinearization_injective [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    Function.Injective (isotropyLinearization (I := I) (G := G) 𝓘(ℝ, E') x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
  -- The Hessians of `μ^ξ` and `μ^(-ξ)` at `x` vanish, so `x` is a minimum of both.
  have hH (η : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x)
      (hη : isotropyLinearization 𝓘(ℝ, E') x η = 0) (v : TangentSpace 𝓘(ℝ, E') x) :
      0 ≤ criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y η) x v v := by
    rw [h.criticalHessian_apply_eq_eval₂_isotropyLinearization hσ.isNondegenerate, hη]
    exact (SmoothBundleForm.eval₂_zero_left σ x v).ge
  have hmin := h.isMinOn_of_forall_criticalHessian_nonneg hσ hG ξ.property (hH ξ hξ)
  have hmax := h.isMinOn_of_forall_criticalHessian_nonneg hσ hG (-ξ).property
    (hH (-ξ) (by rw [map_neg, hξ, neg_zero]))
  -- So `μ^ξ` is constant: every point minimizes it, and `ξ_M` vanishes everywhere.
  have hiso (y : M) :
      (ξ : GroupLieAlgebra I G) ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy y := by
    refine (h.mem_criticalPoints_iff_mem_isotropy
      (hσ.isNondegenerate.nondegenerate_bilinFormAt y) _).1 ?_
    refine IsMinOn.mem_criticalPoints (s := univ) (fun z _ ↦ ?_)
      BoundarylessManifold.isInteriorPoint
    have h₁ := isMinOn_univ_iff.1 hmin z
    have h₂ := isMinOn_univ_iff.1 hmax y
    simp only [NegMemClass.coe_neg, map_neg, neg_le_neg_iff] at h₂
    exact h₂.trans h₁
  -- Hence `ξ` lies in the kernel of `ξ ↦ ξ_M`, which is trivial by effectiveness.
  have hker : (ξ : GroupLieAlgebra I G) ∈
      LinearMap.ker (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).toLinearMap :=
    LinearMap.mem_ker.2 (funext fun y ↦ (InfinitesimalAction.mem_isotropy_iff _ y).1 (hiso y))
  rw [InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot] at hker
  exact Subtype.ext hker

/-- **Isotropy algebras over the faces of the moment polytope.** Let a compact commutative Lie group
`G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope
`conv μ(M)` is cut out by finitely many inequalities `c j ≤ ⟨y, i (u j)⟩`, then the isotropy
algebra `𝔤_x` is spanned by the normals `i (u j)` of the facets through `μ(x)`. -/
theorem toSubmodule_isotropy_eq_span_image_activeSet [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (x : M) :
    ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule =
      Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet (Toric.facetPairing i u) c
        (LinearMap.toContinuousLinearMap (μ x))) := by
  set f : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  -- `ξ : GroupLieAlgebra I G` is a tangent vector at `1`, a vector of `E` by definition.
  have hf (y : M) (ξ : GroupLieAlgebra I G) : f y ξ = μ y ξ :=
    congrFun (LinearMap.coe_toContinuousLinearMap' (μ y)) ξ
  have hfΔ (y : M) : f y ∈ Toric.facetPolyhedron i u c :=
    hΔ ▸ subset_convexHull ℝ _ (mem_range_self y)
  -- A direction `ξ` whose component `μ^ξ` is minimized at `x` is minimized over the polytope at
  -- `μ(x)`, so it is spanned by the normals of the facets through `μ(x)`.
  have hspan (ξ : GroupLieAlgebra I G) (hξ : IsMinOn (fun y ↦ μ y ξ) univ x) :
      (show E from ξ) ∈
        Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet (Toric.facetPairing i u) c (f x)) := by
    refine Toric.mem_span_image_activeSet_of_forall_le (hfΔ x) fun z hz ↦ ?_
    set φ : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (show E from ξ)
    have hφ (y : M) : φ (f y) = μ y ξ := (ContinuousLinearMap.apply_apply _ _).trans (hf y ξ)
    have hhull : convexHull ℝ (range f) ⊆ {ν | φ (f x) ≤ φ ν} :=
      convexHull_min (range_subset_iff.2 fun y ↦ by
        simpa only [mem_ofPred_eq, hφ] using isMinOn_univ_iff.1 hξ y)
        (convex_halfSpace_ge φ.isLinear _)
    exact hhull (hΔ ▸ hz)
  refine le_antisymm (fun ξ hξ ↦ ?_) (Submodule.span_le.2 ?_)
  -- The isotropy algebra is spanned by the `ξ` with a semidefinite Hessian of `μ^ξ` at `x`, and
  -- each of these is minimized at `x`.
  · have hmem : (⟨ξ, hξ⟩ : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) ∈
        Submodule.span ℝ {η : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x |
          ∀ v, 0 ≤ criticalHessian 𝓘(ℝ, E') (fun y ↦ μ y η) x v v} := by
      rw [h.span_setOf_forall_criticalHessian_nonneg hσ hG hdim
        (h.isotropyLinearization_injective hσ hG x)]
      exact Submodule.mem_top
    exact Submodule.span_induction
      (p := fun (η : (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) _ ↦
        (show E from (η : GroupLieAlgebra I G)) ∈ Submodule.span ℝ
          ((fun j ↦ i (u j)) '' activeSet (Toric.facetPairing i u) c (f x)))
      (fun η hη ↦ hspan η (h.isMinOn_of_forall_criticalHessian_nonneg hσ hG η.property hη))
      (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun a _ _ ↦ Submodule.smul_mem _ a) hmem
  -- The normal of a facet through `μ(x)` gives a component minimized at `x`, hence critical there.
  · rintro _ ⟨j, hj, rfl⟩
    rw [mem_activeSet, Toric.facetPairing_apply] at hj
    have hmin : IsMinOn (fun y ↦ μ y (i (u j))) univ x := fun y _ ↦
      ((hf x (i (u j))).symm.trans hj).le.trans
        ((Toric.mem_facetPolyhedron.1 (hfΔ y) j).trans_eq (hf y (i (u j))))
    exact (h.mem_criticalPoints_iff_mem_isotropy
      (hσ.isNondegenerate.nondegenerate_bilinFormAt x) _).1
        (hmin.mem_criticalPoints BoundarylessManifold.isInteriorPoint)

/-- **Stabilizers over the faces of the moment polytope.** Let a compact commutative Lie group `G`
act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope
`conv μ(M)` is cut out by finitely many inequalities `c j ≤ ⟨y, i (u j)⟩`, then the stabilizer of
`x` is the exponential of the span of the normals `i (u j)` of the facets through `μ(x)`. -/
theorem coe_stabilizer_eq_image_mulInvariantExp_span_image_activeSet [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (x : M) :
    (MulAction.stabilizer G x : Set G) =
      mulInvariantExp (I := I) (G := G) '' (Submodule.span ℝ ((fun j ↦ i (u j)) '' activeSet
        (Toric.facetPairing i u) c (LinearMap.toContinuousLinearMap (μ x))) : Set E) := by
  rw [h.coe_stabilizer_eq_image_mulInvariantExp hσ hG hdim x,
    ← h.toSubmodule_isotropy_eq_span_image_activeSet hσ hG hdim hΔ x]
  -- The carrier of `𝔤_x`, read in `GroupLieAlgebra I G` or in its model space `E`, is the same
  -- set; `LieSubalgebra.coe_toSubmodule` cannot be rewritten across this change of type.
  rfl

/-- **Isotropy dimension over a Delzant polytope.** Let a compact commutative Lie group `G` act
smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope is the
Delzant polytope of a facet presentation in an integral lattice, then the isotropy algebra `𝔤_x`
has dimension the number of facets through `μ(x)`. -/
theorem finrank_isotropy_eq_ncard_activeSet [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    (x : M) :
    finrank ℝ ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x) =
      (activeSet (Toric.facetPairing i u) c (LinearMap.toContinuousLinearMap (μ x))).ncard := by
  have hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      Toric.facetPolyhedron i u c := hΔ ▸ subset_convexHull ℝ _ (mem_range_self x)
  rw [← hD.finrank_span_image_of_nonempty hi ⟨_, Toric.mem_facetFace_activeSet hx⟩,
    ← h.toSubmodule_isotropy_eq_span_image_activeSet hσ hG hdim hΔ x]
  -- `𝔤_x` and its underlying submodule are the same real vector space.
  rfl

/-- **Isotropy subalgebras over the relative interior of a face.** Let a compact commutative Lie
group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope
is the Delzant polytope of a facet presentation in an integral lattice, then every point `x` with
`μ(x)` in the relative interior of the face `F_s` cut out by a set `s` of facets has isotropy
algebra `span {i (u j) | j ∈ s}`. -/
theorem toSubmodule_isotropy_eq_span_image_of_mem_intrinsicInterior_facetFace
    [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    {s : Set ι} {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      intrinsicInterior ℝ (Toric.facetFace i u c s)) :
    ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule =
      Submodule.span ℝ ((fun j ↦ i (u j)) '' s) := by
  rw [h.toSubmodule_isotropy_eq_span_image_activeSet hσ hG hdim hΔ x,
    ((hD.mem_intrinsicInterior_facetFace_iff hi ⟨_, intrinsicInterior_subset hx⟩).1 hx).2]

/-- **Isotropy subtori over the relative interior of a face.** Let a compact commutative Lie group
`G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If the moment polytope
is the Delzant polytope of a facet presentation in an integral lattice, then every point `x` with
`μ(x)` in the relative interior of the face `F_s` cut out by a set `s` of facets has stabilizer the
subtorus `exp (span {i (u j) | j ∈ s})`. -/
theorem coe_stabilizer_eq_image_mulInvariantExp_span_image_of_mem_intrinsicInterior_facetFace
    [FaithfulSMul G M] [Finite ι]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    {s : Set ι} {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      intrinsicInterior ℝ (Toric.facetFace i u c s)) :
    (MulAction.stabilizer G x : Set G) =
      mulInvariantExp (I := I) (G := G) '' (Submodule.span ℝ ((fun j ↦ i (u j)) '' s) : Set E) := by
  rw [h.coe_stabilizer_eq_image_mulInvariantExp hσ hG hdim x,
    ← h.toSubmodule_isotropy_eq_span_image_of_mem_intrinsicInterior_facetFace hσ hG hdim hi hD hΔ
      hx]
  -- As above, the two carriers of `𝔤_x` agree as sets.
  rfl

end TauCeti.SmoothTwoForm.IsMomentMap
