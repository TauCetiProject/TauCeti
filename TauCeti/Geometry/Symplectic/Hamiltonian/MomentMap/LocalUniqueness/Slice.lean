/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Face
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Orbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Lattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Reindex
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# The symplectic slices of a symplectic toric manifold over a point of its polytope

Let a compact connected commutative Lie group `G`, such as a torus, act smoothly and effectively on
a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map
`μ : M → 𝔤*` and `dim M = 2 dim G`: a symplectic toric manifold. At a point `x` with stabilizer
`K = G_x` and isotropy algebra `𝔨 = 𝔤_x`, the orbit tangent space `W = 𝔤 · x` is isotropic, and
`K` acts on the symplectic slice `V = W^σ ⧸ W`
(`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSlice`) by linear symplectomorphisms
(`TauCeti.SmoothTwoForm.IsNondegenerate.symplecticSliceRepresentation`). This file shows that this
representation is determined by the moment polytope near `μ(x)`.

**The slice in weight coordinates.** In a weight chart of `K` at `x`, in which `K` rotates the
coordinates `z_k` of `ℂⁿ` by characters `χ_k` with real weights `β_k ∈ 𝔨*`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_localCone_eq_add_range_weightMomentMap`), the orbit
directions have no coordinates of nonzero weight. So the coordinate space `ℂ^ι` of the nonzero
weights lies in `W^σ`, and the standard symplectic form restricts to `σ_x` on it. There are
`dim 𝔨` nonzero weights, forming a basis of `𝔨*` (`TauCeti.bijective_pi_of_weightChart`), and
`dim V = 2 dim 𝔨`, so `ℂ^ι` maps isomorphically onto the slice: `V` is the weight model `ℂ^ι` with
characters `χ_k`, `k ∈ ι`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_linearEquiv_symplecticSlice_weightRotation`).
Effectiveness makes `K` act faithfully on it, and the local cone of Hilgert, Neeb and Plank at `x`
(`TauCeti.localCone`) restricts on `𝔨` to the image of the weight moment map.

**Comparing two points.** Let `x₁ ∈ M₁` and `x₂ ∈ M₂` be points of two symplectic toric manifolds
for the same group, with the same moment image `c`, near which the two polytopes agree. Then
`x₁` and `x₂` have the same isotropy algebra, stabilizer and local cone
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.isotropy_eq_of_convexHull_range_eventuallyEq`,
`TauCeti.SmoothTwoForm.HamiltonianTorusData.localCone_eq_of_convexHull_range_eventuallyEq`). So
the two weight bases of `𝔨*` have the same moment image, and since both actions are faithful, the
same elements of `𝔨` act trivially through them. A weight basis is determined by these two data
(`TauCeti.exists_equiv_apply_eq_of_range_weightMomentMap_eq`), so the weights at `x₁` and `x₂`
agree up to relabelling, hence so do the characters, as `K` is the exponential of `𝔨`. Relabelling
the coordinates gives a `K`-equivariant linear symplectomorphism between the two symplectic slices
(`exists_linearEquiv_symplecticSlice_of_convexHull_range_eventuallyEq` in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`).

**Local uniqueness at every point.** This is the linear datum that
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_partialDiffeomorph_apply_eq_of_symplecticSlice`
takes to compare neighbourhoods of the orbits of `x₁` and `x₂`. Together with the common
stabilizer and moment value, it gives a `G`-equivariant symplectomorphism from an invariant
neighbourhood of `x₁` into `M₂`, sending `x₁` to `x₂` and intertwining the moment maps
(`exists_partialDiffeomorph_of_convexHull_range_eventuallyEq` in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`). So a symplectic toric manifold is determined near
each orbit by its moment polytope near the image of that orbit, at vertices, over the interior and
over the relative interiors of all other faces alike: these are the local models glued in the
uniqueness half of Delzant's classification.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `finrank_symplecticSlice`: the symplectic slice at `x` has dimension `2 dim 𝔤_x`.
* `exists_linearEquiv_symplecticSlice_weightRotation`: the symplectic slice at a point of a
  symplectic toric manifold is a faithful weight model whose weights form a basis of the dual of
  the isotropy algebra, and whose moment image is the local cone on the isotropy algebra.
* `exists_linearEquiv_symplecticSlice_of_convexHull_range_eventuallyEq`: polytopes agreeing near a
  common value give equivariantly symplectomorphic symplectic slices there.
* `exists_partialDiffeomorph_of_convexHull_range_eventuallyEq`: polytopes agreeing near a common
  value give equivariantly symplectomorphic neighbourhoods of the orbits over it, compatibly with
  the moment maps.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (local models over the faces of the
  polytope).
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Theorem 4.1 (the local cones of a moment map).
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped Manifold ContDiff Pointwise

namespace TauCeti

namespace SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]

/-! ### The symplectic slice at a point, in weight coordinates -/

section Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  [FaithfulSMul G M] {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {x : M} {n : ℕ} {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle}
  {chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [CompactSpace G]
  [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] [FaithfulSMul G M] in
include I in
/-- **The differential of an equivariant weight chart.** If the stabilizer of `x` acts in a chart
at `x` by the rotations of characters `χ_k`, the differential of the chart at `x` intertwines the
tangent action of `g ∈ G_x` with the rotation by `χ(g)`. -/
private theorem mfderiv_chart_mfderiv_smul (hx : x ∈ chart.source)
    (hequiv : ∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
      chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y))
    (g : MulAction.stabilizer G x) (v : TangentSpace I' x) :
    mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (mfderiv I' I' (fun y : M ↦ (g : G) • y) x v) =
      weightRotation (fun k ↦ Complex.arg (χ k g))
        (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x v) := by
  have hgx : (g : G) • x = x := g.property
  have hc : MDifferentiableAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      chart x :=
    ((chart.contMDiffOn_toFun x hx).contMDiffAt (chart.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hs : MDifferentiableAt I' I' (fun y : M ↦ (g : G) • y) x :=
    ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) (g : G) x
  -- Both sides are differentials at `x` of the same map near `x`.
  have hL : HasMFDerivAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (fun y ↦ chart ((g : G) • y)) x
      ((mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x).comp
        (mfderiv I' I' (fun y : M ↦ (g : G) • y) x)) := by
    have hc' := hc.hasMFDerivAt
    rw [← hgx] at hc'
    have := hc'.comp x hs.hasMFDerivAt
    rwa [hgx] at this
  have hR : HasMFDerivAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (fun y ↦ chart ((g : G) • y)) x
      ((weightRotation fun k ↦ Complex.arg (χ k g)).comp
        (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x)) :=
    ((weightRotation fun k ↦ Complex.arg (χ k g)).hasMFDerivAt.comp x
      hc.hasMFDerivAt).congr_of_eventuallyEq
        (eventually_of_mem (chart.open_source.mem_nhds hx) fun y hy ↦ (hequiv g y hy).2)
  exact congr($(hL.mfderiv.symm.trans hR.mfderiv) v)

omit [I.Boundaryless] [CompactSpace G] [I'.Boundaryless] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] [FaithfulSMul G M] in
/-- **The symplectic slice in a weight chart.** Let `chart` be a symplectic chart at `x` in which
the stabilizer of `x` acts by the rotations of characters `χ_k`, and let `s` be a set of
coordinates on which the orbit directions `d chart (ξ_M x)` vanish. If `ℂ^s` has the dimension of
the symplectic slice, then `z ↦ [d chart⁻¹ z]` identifies `ℂ^s`, extended by zero, with the slice,
symplectically and equivariantly for the rotations by `χ_k`, `k ∈ s`. -/
private theorem exists_linearEquiv_symplecticSlice_of_weightChart (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (hx : x ∈ chart.source)
    (hequiv : ∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
      chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y))
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (s : Finset (Fin n))
    (horbit : ∀ (ξ : GroupLieAlgebra I G), ∀ k ∈ s,
      (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)).1 k = 0 ∧
      (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)).2 k = 0)
    (hd : 2 * s.card =
      finrank ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x)) :
    ∃ S : (EuclideanSpace ℝ s × EuclideanSpace ℝ s) ≃ₗ[ℝ]
        hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x,
      SymplecticForm.IsSymplectomorphism stdSymplecticForm
        ((hσ.symplecticFormAt x).reduction ((hσ.symplecticFormAt x).orthogonal
          ((InfinitesimalAction.fundamental I G I' M).orbitTangent x))) S ∧
      ∀ g z, S (weightRotation (fun k : s ↦ Complex.arg (χ k g)) z) =
        hσ.symplecticSliceRepresentation (fun g _ ↦ hG g) g (S z) := by
  obtain ⟨D, hD⟩ := chart.isInvertible_mfderiv (by simp) hx
  -- The extension by zero `ℂ^s → ℂⁿ`, read back in `T_x M` through the chart.
  let ext : (EuclideanSpace ℝ s × EuclideanSpace ℝ s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    let e := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ s))
    e.toLinearMap.prodMap e.toLinearMap
  have hext (z) : ext z = realExtension (A := (s : Set (Fin n))) 0 z := by
    ext k <;> by_cases hk : k ∈ s <;> simp [ext, hk, Function.extend_val_apply]
  let j : (EuclideanSpace ℝ s × EuclideanSpace ℝ s) →ₗ[ℝ] TangentSpace I' x :=
    D.symm.toLinearMap ∘ₗ ext
  have hDj (z) : mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
      (j z) = realExtension (A := (s : Set (Fin n))) 0 z := by
    rw [← hD]
    exact (D.apply_symm_apply (ext z)).trans (hext z)
  -- `ℂ^s` lies in `W^σ`, since the orbit directions have no coordinates in `s`.
  have hjU (z) : j z ∈ (hσ.symplecticFormAt x).orthogonal
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) := by
    rw [SymplecticForm.mem_orthogonal_iff]
    intro y hy
    obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hy
    rw [InfinitesimalAction.fundamental_apply, IsNondegenerate.symplecticFormAt_apply, hform,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, hDj]
    refine stdSymplecticForm_eq_zero_of_mem_coordSubmodule (s := (s : Set (Fin n))ᶜ)
      (mem_coordSubmodule.2 fun k hk ↦ horbit ξ k (by simpa using hk)) ?_
    rw [compl_compl]
    exact mem_coordSubmodule.2 fun k hk ↦
      ⟨realExtension_fst_of_notMem 0 z hk, realExtension_snd_of_notMem 0 z hk⟩
  -- On `ℂ^s`, `σ_x` is the standard symplectic form.
  have hjω (z w) : hσ.symplecticFormAt x (j z) (j w) = stdSymplecticForm z w := by
    rw [IsNondegenerate.symplecticFormAt_apply, hform,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      hDj, hDj, stdSymplecticForm_realExtension]
  have hd' : finrank ℝ (EuclideanSpace ℝ s × EuclideanSpace ℝ s) =
      finrank ℝ (hσ.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x) := by
    rw [finrank_prod, finrank_euclideanSpace, Fintype.card_coe, ← hd, two_mul]
  refine ⟨SymplecticForm.reducedSpaceEquivOfSlice _ _ stdSymplecticForm j hjU hjω hd',
    SymplecticForm.isSymplectomorphism_reducedSpaceEquivOfSlice _ _ _, fun g z ↦ ?_⟩
  rw [SymplecticForm.reducedSpaceEquivOfSlice_apply,
    SymplecticForm.reducedSpaceEquivOfSlice_apply, IsNondegenerate.symplecticSliceRepresentation_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  -- In the chart, both sides are the rotation of the extension by zero of `z`.
  refine (chart.isInvertible_mfderiv (by simp) hx).injective ?_
  have h₁ := mfderiv_chart_mfderiv_smul (I := I) hx hequiv g (j z)
  rw [hDj] at h₁
  simp only [tangentRepresentation_apply]
  rw [hDj]
  refine Eq.trans (Prod.ext (PiLp.ext fun k ↦ ?_) (PiLp.ext fun k ↦ ?_)) h₁.symm <;>
    by_cases hk : k ∈ s <;> simp [hk]

omit [CompactSpace G] [T2Space M] [FaithfulSMul G M] in
/-- **The dimension of the symplectic slice of a symplectic toric manifold.** Let a commutative
Lie group `G` act smoothly on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with invariant moment map `μ` and `dim M = 2 dim G`. Then the symplectic slice at
every point `x` has dimension `2 dim 𝔤_x`. -/
theorem finrank_symplecticSlice (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) :
    finrank ℝ (hσ.isNondegenerate.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x) =
      2 * finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h₁ := h.toIsMomentMap.finrank_symplecticSlice_add_finrank_add_finrank hσ.isNondegenerate
    (h.toIsMomentMap.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x)
  -- The coadjoint action of the commutative Lie algebra `𝔤` is trivial.
  have hann : lieAnnihilator ℝ (GroupLieAlgebra I G) (μ x) = ⊤ :=
    (lieAnnihilator_eq_top_iff ℝ _).2 fun ξ ↦ by ext η; simp [trivial_lie_zero]
  rw [hann, ← LieSubalgebra.finrank_toSubmodule, LieSubalgebra.top_toSubmodule, finrank_top] at h₁
  have : finrank ℝ (GroupLieAlgebra I G) = finrank ℝ E := finrank_tangentSpace (I := I) (1 : G)
  omega

omit [CompactSpace G] [T2Space M] [FaithfulSMul G M] in
/-- **The weights of nonzero weight form a basis.** In a weight chart at `x` of the stabilizer of
`x`, in which the characters of nonzero weight separate the elements of the stabilizer, the
nonzero weights read on the isotropy algebra `F` form a basis of `F*`. -/
private theorem bijective_pi_of_weightChart_stabilizer [T2Space G] (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {F : Submodule ℝ E}
    (hF : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ξ ∈ F)
    {β : Fin n → StrongDual ℝ F} {exp : F → MulAction.stabilizer G x}
    (hexp : ∀ η, (exp η : G) = mulInvariantExp (I := I) (η : E))
    (hχexp : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source)
    (hequiv : ∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
      chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y))
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    {s : Finset (Fin n)} (hs : ∀ k, k ∈ s ↔ β k ≠ 0)
    (hfaith : ∀ g, (∀ k ∈ s, χ k g = 1) → g = 1) :
    Bijective (LinearMap.pi fun k : s ↦ (β k : F →ₗ[ℝ] ℝ)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hbij := bijective_pi_of_weightChart (I := I) (G := G) (σ := σ) (exp := exp)
    (χ := fun k g ↦ χ k g) (β := β) hdim (ι := (F.subtypeL : F →L[ℝ] GroupLieAlgebra I G))
    Subtype.val_injective (by
      ext ξ
      rw [LieSubalgebra.mem_toSubmodule, hF]
      exact ⟨fun hξ ↦ by obtain ⟨η, rfl⟩ := LinearMap.mem_range.1 hξ; exact η.property,
        fun hξ ↦ LinearMap.mem_range.2 ⟨⟨ξ, hξ⟩, rfl⟩⟩) hχexp hx
    (fun g y hy ↦ (hequiv g y hy).2) (fun g g' ↦
      MulAction.le_stabilizer_smul_right g' x g.property)
    hform (fun η hη ↦ Subtype.ext <| forall_mulInvariantExp_smul_eq_one_iff.1 fun t ↦
      (hexp (t • η)).symm.trans (congrArg Subtype.val (hfaith (exp (t • η)) fun k _ ↦ by
        rw [hχexp, map_smul, hη k, smul_zero, Circle.exp_zero]))) fun ξ η ↦ by
    simpa [InfinitesimalAction.fundamental_apply, trivial_lie_zero] using
      momentCocycle_eq_zero_iff.1
        (h.toIsMomentMap.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x) ξ η
  -- Reindex from the subtype of nonzero weights to the coordinates in `s`.
  let e : s ≃ {k // β k ≠ 0} := Equiv.subtypeEquivRight hs
  have hcomp : (LinearMap.pi fun k : s ↦ (β k : F →ₗ[ℝ] ℝ)) =
      (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap ∘ₗ
        LinearMap.pi fun k : {k // β k ≠ 0} ↦ (β k : F →ₗ[ℝ] ℝ) := by
    ext η k
    simp [LinearEquiv.funCongrLeft_apply, e]
  rw [hcomp, LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp hbij

omit [I.Boundaryless] [CompactSpace G] [I'.Boundaryless] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] [FaithfulSMul G M] in
/-- **The local cone read on the isotropy algebra.** If the local cone at `x` is the annihilator
of the isotropy algebra `F` plus the image of the weight moment map of weights `βₖ ∈ 𝔤*`, then a
covector lies in it exactly when its restriction to `F` lies in the image of the weight moment map
of the restricted weights `βₖ|_F`, of which only those with `k ∈ s` need to be kept when the others
vanish. -/
private theorem mem_localCone_iff_comp_mem_range {F : Submodule ℝ E}
    (hF : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ξ ∈ F)
    {βE : Fin n → StrongDual ℝ E} (hcone : localCone I' μ x =
      {ν : StrongDual ℝ E | ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0} +
        range (weightMomentMap βE))
    {s : Finset (Fin n)} (hs : ∀ k ∉ s, (βE k).comp F.subtypeL = 0) (ν : StrongDual ℝ E) :
    ν ∈ localCone I' μ x ↔
      ν.comp F.subtypeL ∈ range (weightMomentMap fun k : s ↦ (βE k).comp F.subtypeL) := by
  have hann : {ν : StrongDual ℝ E |
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0} =
      ((ContinuousLinearMap.precomp ℝ F.subtypeL : StrongDual ℝ E →L[ℝ] StrongDual ℝ F).ker :
        Set (StrongDual ℝ E)) := by
    ext ν
    simp only [mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.ext_iff,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, zero_apply, Subtype.forall, hF]
    exact Iff.rfl
  have hrange : range (weightMomentMap fun k : s ↦ (βE k).comp F.subtypeL) =
      range (weightMomentMap fun k ↦ (βE k).comp F.subtypeL) :=
    range_weightMomentMap_of_forall_notMem_eq_zero (s : Set (Fin n)) hs
  rw [hcone, hann, coe_ker_precomp_add_range_weightMomentMap_comp, hrange]
  exact Iff.rfl

/-- **The symplectic slice of a symplectic toric manifold is a faithful weight model.** Let a
compact commutative Lie group `G` act smoothly and effectively on a compact connected symplectic
manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ` and `dim M = 2 dim G`, and
let `x ∈ M`, with isotropy algebra `𝔤_x` given as a subspace `F` of the model space of `𝔤`. Then
there are characters `χ_k` of the stabilizer `G_x` and weights `β_k ∈ F*`, indexed by a finite type
`ι`, and a linear symplectomorphism `S` from `ℂ^ι` onto the symplectic slice at `x`, such that:

* `S` intertwines the rotation of `ℂ^ι` by the characters `χ_k(g)` with the action of `g ∈ G_x`
  on the slice;
* `χ_k (exp η) = e^{i β_k(η)}` for `η ∈ F`;
* the characters separate the elements of `G_x`: only `1` is in the kernel of all of them;
* the weights form a basis of `F*`;
* a covector `ν ∈ 𝔤*` lies in the local cone at `x` exactly when its restriction to `F` lies in
  the image of the weight moment map of the `β_k`. -/
theorem exists_linearEquiv_symplecticSlice_weightRotation [T2Space G]
    (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) {F : Submodule ℝ E}
    (hF : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ξ ∈ F) :
    ∃ (ι : Type) (_ : Fintype ι) (χ : ι → MulAction.stabilizer G x →ₜ* Circle)
      (β : ι → StrongDual ℝ F)
      (S : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ₗ[ℝ]
        hσ.isNondegenerate.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x),
      SymplecticForm.IsSymplectomorphism stdSymplecticForm
        ((hσ.isNondegenerate.symplecticFormAt x).reduction
          ((hσ.isNondegenerate.symplecticFormAt x).orthogonal
            ((InfinitesimalAction.fundamental I G I' M).orbitTangent x))) S ∧
      (∀ g z, S (weightRotation (fun k ↦ Complex.arg (χ k g)) z) =
        hσ.isNondegenerate.symplecticSliceRepresentation (fun g _ ↦ h.mpullback_smul g) g
          (S z)) ∧
      (∀ k (g : MulAction.stabilizer G x) (η : F), (g : G) = mulInvariantExp (I := I) (η : E) →
        χ k g = Circle.exp (β k η)) ∧
      (∀ g, (∀ k, χ k g = 1) → g = 1) ∧
      Bijective (LinearMap.pi fun k ↦ (β k : F →ₗ[ℝ] ℝ)) ∧
      ∀ ν : StrongDual ℝ E, ν ∈ localCone I' μ x ↔
        ν.comp F.subtypeL ∈ range (weightMomentMap β) := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  obtain ⟨n, χ, βE, chart, hχ, hx, -, hequiv, hform, -, hcone⟩ :=
    h.toIsMomentMap.exists_localCone_eq_add_range_weightMomentMap hσ h.mpullback_smul x
  -- The weights read on `F`, and the coordinates `s` of nonzero weight.
  set β : Fin n → StrongDual ℝ F := fun k ↦ (βE k).comp F.subtypeL
  set s : Finset (Fin n) := Finset.univ.filter fun k ↦ β k ≠ 0 with hs
  have hβs (k : Fin n) (hk : k ∉ s) : β k = 0 := by simpa [hs] using hk
  -- The exponential of `F` lands in the stabilizer and fills it.
  let exp : F → MulAction.stabilizer G x := fun η ↦ ⟨mulInvariantExp (I := I) (η : E),
    mulInvariantExp_mem_stabilizer (I' := I') ⟨(η : E), (hF (η : E)).2 η.property⟩⟩
  have hχexp (k : Fin n) (η : F) : χ k (exp η) = Circle.exp (β k η) :=
    hχ k _ (η : E) ((hF (η : E)).2 η.property) rfl
  have hstab (g : MulAction.stabilizer G x) : ∃ η : F, exp η = g := by
    obtain ⟨ξ, hξ, hgξ⟩ := h.toIsMomentMap.exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer
      hσ h.mpullback_smul hdim.le g.property
    exact ⟨⟨ξ, (hF ξ).1 hξ⟩, Subtype.ext hgξ⟩
  -- The characters of nonzero weight separate the elements of the stabilizer.
  have hfaith (g : MulAction.stabilizer G x) (hg : ∀ k ∈ s, χ k g = 1) : g = 1 := by
    have hg' (k : Fin n) : χ k g = 1 := by
      by_cases hk : k ∈ s
      · exact hg k hk
      · obtain ⟨η, rfl⟩ := hstab g
        rw [hχexp, hβs k hk, zero_apply, Circle.exp_zero]
    refine Subtype.ext (eq_one_of_weightRotation_eq_id (I := I) (I' := I')
      (chart := chart.toOpenPartialHomeomorph) hx (hequiv g) ?_)
    exact (weightRotation_eq_id_iff _).2 fun k ↦ ⟨0, by simp [hg']⟩
  have hbij := bijective_pi_of_weightChart_stabilizer h hσ hdim hF (fun _ ↦ rfl) hχexp hx hequiv
    (hform x hx) (fun k ↦ by simp [hs]) hfaith
  -- The slice is `ℂ^s`, of dimension `2 dim 𝔤_x`.
  have hd : 2 * s.card = finrank ℝ
      (hσ.isNondegenerate.SymplecticSlice (InfinitesimalAction.fundamental I G I' M) x) := by
    rw [finrank_symplecticSlice h hσ hdim x, ← LieSubalgebra.finrank_toSubmodule,
      show ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule = F from
        Submodule.ext hF]
    exact congrArg (2 * ·) ((LinearEquiv.ofBijective _ hbij).finrank_eq.trans (by simp)).symm
  obtain ⟨S, hS, hSg⟩ := exists_linearEquiv_symplecticSlice_of_weightChart hσ.isNondegenerate
    h.mpullback_smul hx hequiv (hform x hx) s (fun ξ k hk ↦
      IsMomentMap.coord_mfderiv_fundamentalVectorField_eq_zero (G := G) hχexp hx
        (fun g y hy ↦ (hequiv g y hy).2) (fun g g' ↦
          MulAction.le_stabilizer_smul_right g' x g.property) (by simpa [hs] using hk) ξ) hd
  refine ⟨s, inferInstance, fun k ↦ χ k, fun k ↦ β k, S, hS, hSg,
    fun k g η hg ↦ hχ k g (η : E) ((hF (η : E)).2 η.property) hg,
    fun g hg ↦ hfaith g fun k hk ↦ hg ⟨k, hk⟩, hbij,
    mem_localCone_iff_comp_mem_range hF hcone hβs⟩

end Slice

/-! ### Comparing the symplectic slices at two points -/

section Compare

omit [TopologicalSpace G] [CompactSpace G] in
/-- If the characters at a first point separate the elements of its stabilizer, an element `η` of
the common isotropy algebra whose weights at the first point all lie in `2πℤ` has all its weights
at a second point in `2πℤ`: its exponential is `1`. -/
private theorem circleExp_eq_one_of_forall_circleExp_eq_one {F : Type*} {K₁ K₂ : Subgroup G}
    {ι₁ ι₂ : Type*} {χ₁ : ι₁ → K₁ →* Circle} {χ₂ : ι₂ → K₂ →* Circle} {β₁ : ι₁ → F → ℝ}
    {β₂ : ι₂ → F → ℝ} {exp : F → G} (h₁ : ∀ η, exp η ∈ K₁) (h₂ : ∀ η, exp η ∈ K₂)
    (hχ₁ : ∀ k η, χ₁ k ⟨exp η, h₁ η⟩ = Circle.exp (β₁ k η))
    (hχ₂ : ∀ l η, χ₂ l ⟨exp η, h₂ η⟩ = Circle.exp (β₂ l η))
    (hfaith : ∀ g, (∀ k, χ₁ k g = 1) → g = 1) {η : F} (hη : ∀ k, Circle.exp (β₁ k η) = 1)
    (l : ι₂) : Circle.exp (β₂ l η) = 1 := by
  have h : (⟨exp η, h₁ η⟩ : K₁) = 1 := hfaith _ fun k ↦ (hχ₁ k η).trans (hη k)
  have hv : exp η = 1 := congrArg Subtype.val h
  have h' : (⟨exp η, h₂ η⟩ : K₂) = 1 := Subtype.ext hv
  rw [← hχ₂, h', map_one]

omit [TopologicalSpace G] [CompactSpace G] in
/-- **Faithful weight models with a common exponential have the same kernel.** If the characters
at two points separate the elements of their stabilizers, and are read on a common space `F`
through the same exponential with real weights `β₁` and `β₂`, then the same elements of `F` act
trivially through the two weight models. -/
private theorem weightRotation_eq_id_iff_of_faithful {F : Type*} {K₁ K₂ : Subgroup G}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {χ₁ : ι₁ → K₁ →* Circle} {χ₂ : ι₂ → K₂ →* Circle}
    {β₁ : ι₁ → F → ℝ} {β₂ : ι₂ → F → ℝ} {exp : F → G} (h₁ : ∀ η, exp η ∈ K₁)
    (h₂ : ∀ η, exp η ∈ K₂) (hχ₁ : ∀ k η, χ₁ k ⟨exp η, h₁ η⟩ = Circle.exp (β₁ k η))
    (hχ₂ : ∀ l η, χ₂ l ⟨exp η, h₂ η⟩ = Circle.exp (β₂ l η))
    (hfaith₁ : ∀ g, (∀ k, χ₁ k g = 1) → g = 1) (hfaith₂ : ∀ g, (∀ l, χ₂ l g = 1) → g = 1)
    (η : F) : weightRotation (fun k ↦ β₁ k η) = ContinuousLinearMap.id ℝ _ ↔
      weightRotation (fun l ↦ β₂ l η) = ContinuousLinearMap.id ℝ _ := by
  have key (θ : ℝ) : (∃ m : ℤ, m * (2 * Real.pi) = θ) ↔ Circle.exp θ = 1 := by
    rw [Circle.exp_eq_one]
    exact exists_congr fun m ↦ eq_comm
  simp only [weightRotation_eq_id_iff, key]
  exact ⟨circleExp_eq_one_of_forall_circleExp_eq_one h₁ h₂ hχ₁ hχ₂ hfaith₁,
    circleExp_eq_one_of_forall_circleExp_eq_one h₂ h₁ hχ₂ hχ₁ hfaith₂⟩

variable [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁] {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁}
  {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I 𝓘(ℝ, E₂) ∞ G M₂]
  [FaithfulSMul G M₂] {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂}
  {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Polytopes agreeing near a common value have isomorphic symplectic slices there.** Let a
compact connected commutative Lie group `G` act smoothly and effectively on compact connected
symplectic manifolds `M₁` and `M₂` without boundary, preserving the forms, with moment maps `μ₁` and
`μ₂` and `dim M₁ = dim M₂ = 2 dim G`, and let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same moment image
`c`, near which the two moment polytopes agree. Then there is a linear symplectomorphism `B` from
the symplectic slice at `x₁` onto the symplectic slice at `x₂` which intertwines the actions of
their common stabilizer. -/
theorem exists_linearEquiv_symplecticSlice_of_convexHull_range_eventuallyEq
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) {x₁ : M₁} {x₂ : M₂}
    (hμ : μ₁ x₁ = μ₂ x₂)
    (hconv :
      convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))
        =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E)]
        convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ E))) :
    ∃ B : hσ₁.isNondegenerate.SymplecticSlice
        (InfinitesimalAction.fundamental I G 𝓘(ℝ, E₁) M₁) x₁ ≃ₗ[ℝ]
        hσ₂.isNondegenerate.SymplecticSlice (InfinitesimalAction.fundamental I G 𝓘(ℝ, E₂) M₂) x₂,
      SymplecticForm.IsSymplectomorphism
        ((hσ₁.isNondegenerate.symplecticFormAt x₁).reduction
          ((hσ₁.isNondegenerate.symplecticFormAt x₁).orthogonal
            ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E₁) M₁).orbitTangent x₁)))
        ((hσ₂.isNondegenerate.symplecticFormAt x₂).reduction
          ((hσ₂.isNondegenerate.symplecticFormAt x₂).orthogonal
            ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E₂) M₂).orbitTangent x₂))) B ∧
      ∀ (g : G) (hg₁ : g ∈ MulAction.stabilizer G x₁) (hg₂ : g ∈ MulAction.stabilizer G x₂) v,
        B (hσ₁.isNondegenerate.symplecticSliceRepresentation (fun g _ ↦ h₁.mpullback_smul g)
            ⟨g, hg₁⟩ v) =
          hσ₂.isNondegenerate.symplecticSliceRepresentation (fun g _ ↦ h₂.mpullback_smul g)
            ⟨g, hg₂⟩ (B v) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The two points have the same isotropy algebra `F` and the same local cone.
  have hiso := isotropy_eq_of_convexHull_range_eventuallyEq h₁ hσ₁ hdim₁.le h₂ hσ₂ hdim₂.le hμ
    hconv
  have hcone := localCone_eq_of_convexHull_range_eventuallyEq h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hμ hconv
  set F : Submodule ℝ E :=
    ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E₁) M₁).isotropy x₁).toSubmodule
  have hF₁ (ξ) : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E₁) M₁).isotropy x₁ ↔ ξ ∈ F :=
    Iff.rfl
  have hF₂ (ξ) : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E₂) M₂).isotropy x₂ ↔ ξ ∈ F :=
    hiso ▸ Iff.rfl
  -- The slices at the two points are faithful weight models.
  obtain ⟨ι₁, _, χ₁, β₁, S₁, hS₁, hS₁g, hχ₁, hfaith₁, hbij₁, hcone₁⟩ :=
    h₁.exists_linearEquiv_symplecticSlice_weightRotation hσ₁ hdim₁ x₁ hF₁
  obtain ⟨ι₂, _, χ₂, β₂, S₂, hS₂, hS₂g, hχ₂, hfaith₂, hbij₂, hcone₂⟩ :=
    h₂.exists_linearEquiv_symplecticSlice_weightRotation hσ₂ hdim₂ x₂ hF₂
  -- The same elements of `F` act trivially through the two weight models, as both are faithful.
  have hker := weightRotation_eq_id_iff_of_faithful (χ₁ := fun k ↦ (χ₁ k).toMonoidHom)
    (χ₂ := fun l ↦ (χ₂ l).toMonoidHom) (β₁ := fun k η ↦ β₁ k η) (β₂ := fun l η ↦ β₂ l η)
    (exp := fun η : F ↦ mulInvariantExp (I := I) (η : E))
    (fun η ↦ mulInvariantExp_mem_stabilizer (I' := 𝓘(ℝ, E₁)) ⟨(η : E), (hF₁ (η : E)).2 η.property⟩)
    (fun η ↦ mulInvariantExp_mem_stabilizer (I' := 𝓘(ℝ, E₂)) ⟨(η : E), (hF₂ (η : E)).2 η.property⟩)
    (fun k η ↦ hχ₁ k _ η rfl) (fun l η ↦ hχ₂ l _ η rfl) hfaith₁ hfaith₂
  -- The two weight models have the same moment image, the local cone read on `F`.
  have hrange : range (weightMomentMap β₁) = range (weightMomentMap β₂) := by
    ext w
    obtain ⟨ν, hν, -⟩ := exists_extension_norm_eq F w
    have hνw : ν.comp F.subtypeL = w := ContinuousLinearMap.ext hν
    rw [← hνw, ← hcone₁, ← hcone₂, hcone]
  have hcard : Fintype.card ι₂ ≤ finrank ℝ F :=
    ((LinearEquiv.ofBijective _ hbij₂).finrank_eq.trans (by simp)).ge
  -- So the weights, hence the characters, agree up to relabelling.
  obtain ⟨e, he⟩ := exists_equiv_apply_eq_of_range_weightMomentMap_eq hbij₁ hcard hker hrange
  have hθ (g : G) (hg₁ : g ∈ MulAction.stabilizer G x₁) (hg₂ : g ∈ MulAction.stabilizer G x₂) :
      (fun k ↦ Complex.arg (χ₁ k ⟨g, hg₁⟩)) ∘ e.symm = fun l ↦ Complex.arg (χ₂ l ⟨g, hg₂⟩) := by
    obtain ⟨ξ, hξ, rfl⟩ :=
      h₁.toIsMomentMap.exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer hσ₁
        h₁.mpullback_smul hdim₁.le hg₁
    funext l
    rw [comp_apply, hχ₂ l ⟨_, hg₂⟩ ⟨ξ, hξ⟩ rfl, hχ₁ _ ⟨_, hg₁⟩ ⟨ξ, hξ⟩ rfl, ← he (e.symm l),
      e.apply_symm_apply]
  exact ⟨S₁.symm ≪≫ₗ (weightReindex e).toLinearEquiv ≪≫ₗ S₂,
    (hS₁.symm.trans (SymplecticForm.isSymplectomorphism_iff.2
      (stdSymplecticForm_weightReindex e))).trans hS₂, fun g hg₁ hg₂ ↦
      trans_weightReindex_trans_apply e S₁ S₂ (hθ g hg₁ hg₂) (hS₁g _) (hS₂g _)⟩

/-- **Symplectic toric manifolds are locally determined by their polytopes.** Let a compact
connected commutative Lie group `G` act smoothly and effectively on compact connected symplectic
manifolds `M₁` and `M₂` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂` and
`dim M₁ = dim M₂ = 2 dim G`, and let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same moment image, near
which the two moment polytopes agree. Then there is a `G`-equivariant partial diffeomorphism `Φ`
from a `G`-invariant neighbourhood of `x₁` into `M₂` with `Φ x₁ = x₂`, which pulls `σ₂` back to
`σ₁` and satisfies `μ₂ ∘ Φ = μ₁` on its source. -/
theorem exists_partialDiffeomorph_of_convexHull_range_eventuallyEq
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) {x₁ : M₁} {x₂ : M₂}
    (hμ : μ₁ x₁ = μ₂ x₂)
    (hconv :
      convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))
        =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E)]
        convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ E))) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace 𝓘(ℝ, E₁) x,
        σ₂.eval₂ (Φ x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Φ x w) =
          σ₁.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, μ₂ (Φ x) = μ₁ x := by
  obtain ⟨B, hB, hBK⟩ :=
    exists_linearEquiv_symplecticSlice_of_convexHull_range_eventuallyEq h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂
      hμ hconv
  exact h₁.toIsEquivariantMomentMap.exists_partialDiffeomorph_apply_eq_of_symplecticSlice
    h₂.toIsEquivariantMomentMap hσ₁.isClosed hσ₂.isClosed hσ₁.isNondegenerate hσ₂.isNondegenerate
    h₁.mpullback_smul h₂.mpullback_smul
    (stabilizer_eq_of_convexHull_range_eventuallyEq h₁ hσ₁ hdim₁.le h₂ hσ₂ hdim₂.le hμ hconv) hμ
    B hB hBK

end Compare

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
