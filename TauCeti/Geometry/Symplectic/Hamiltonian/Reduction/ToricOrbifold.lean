/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Cover
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Manifold.SliceChart

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
import TauCeti.Geometry.Lie.Subgroup.Stabilizer

/-!
# Presentations of symplectic toric orbifolds

A symplectic toric orbifold is an effective symplectic orbifold `X` of dimension `2 dim T` with an
effective Hamiltonian action of a torus `T`. Orbifolds are described here as quotients `X = P / K`
of a manifold `P` by a proper action of a Lie group `K` with finite stabilizers. The orbifold is
effective, that is, its isotropy groups act faithfully on the orbifold charts, exactly when the
points of `P` with trivial stabilizer in `K` are dense. The torus `T` need not act on `P`: in
Delzant's construction only an extension of `T` by `K` does. So the data are

* a Lie group `G` acting on `P`, and a surjective homomorphism `π : G → T` with kernel `K`, so that
  `T = G / K` acts on `P / K`;
* a closed `G`-invariant two-form `σ` on `P` whose null directions are the orbit directions of `K`,
  which is the pullback to `P` of a symplectic form on the orbifold `P / K`;
* a map `μ : P → 𝔱*` such that `x ↦ μ x ∘ dπ` is a moment map of the action of `G` for `σ`, the
  pullback to `P` of a moment map of the action of `T` on `P / K`.

`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation` is the conjunction of these conditions with
effectiveness of the orbifold `P / K`, effectiveness of `T` on `P / K` and the dimension count
`dim P = dim G + dim T`, that is, `dim P - dim K = 2 dim T`. Two families of examples are the reason
for allowing an extension `G`:

* the level `Z ⊆ ℂ^ι` of Delzant's construction for a polytope with labelled facets, with
  `G = (S¹)^ι`, whose quotient is the toric orbifold of Lerman and Tolman
  (`TauCeti.Toric.IsRationalSimple.isToricOrbifoldPresentation_delzantLevel`);
* the bundle of unitary frames of an effective symplectic toric orbifold of dimension `2n`, for a
  `T`-invariant compatible metric, with `G = U(n) × T` and `π` the second projection.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`.

* `apply_smul_eq`, `contMDiff_apply`: `μ` is invariant under `G`, so it descends to `P / K`, and its
  components are smooth.
* `ker_bilinFormAt`: the null directions of `σ` are exactly the directions `ξ_P(x)`, `dπ ξ = 0`.
* `ker_bilinFormAt_eq_orbitTangent`, `isotropy_ker_eq_bot`: `K` acts locally freely, and its orbit
  directions are the null directions of `σ`.
* `isSymplectic_mpullback_of_isLocalDiffeomorph_smul`: `σ` restricts to a symplectic form on every
  manifold of slices for `K`.
* `exists_isLocalDiffeomorph_smul_sigma_and_isSymplectic`: `P / K` is swept out by countably many
  slices of dimension `2 dim T`, on which `σ` is symplectic.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008.
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 2.4 (orbifolds as quotients by
  actions with finite stabilizers, and the frame bundle of an effective orbifold).
-/

public section

noncomputable section

open Module Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]

variable (I) in
/-- **Presentation of a symplectic toric orbifold.** Let a Lie group `G` act smoothly on a manifold
`P`, let `π : G → T` be a homomorphism onto a commutative Lie group, in applications a torus, with
kernel `K`, let `σ` be a two-form on `P` and `μ : P → 𝔱*` a map. These data present the orbifold
`P / K`, with the symplectic form induced by `σ`, the action of `T = G / K` and the moment map
induced by `μ`, as an effective symplectic toric orbifold when

* `π` is a surjective smooth submersion;
* `σ` is closed and `G`-invariant, and its null directions are orbit directions of `K`;
* `x ↦ μ x ∘ dπ` is a coadjoint-equivariant moment map of the action of `G`;
* `K` acts properly with finite stabilizers;
* `P / K` is an effective orbifold: the points of `P` with trivial stabilizer in `K` are dense;
* `T` acts effectively on `P / K`: an element of `G` preserving every orbit of `K` lies in `K`;
* `dim P = dim G + dim T`, that is, `dim P - dim K = 2 dim T`.

Neither compactness nor connectedness of `P` is included. -/
structure IsToricOrbifoldPresentation (σ : SmoothTwoForm IP P) (π : G →* T)
    (μ : P → Dual ℝ (GroupLieAlgebra IT T)) : Prop where
  /-- The homomorphism onto the torus is smooth. -/
  contMDiff_hom : ContMDiff I IT ∞ π
  /-- The homomorphism onto the torus is surjective. -/
  surjective_hom : Function.Surjective π
  /-- The homomorphism onto the torus is a submersion. For second countable `G` this follows from
  surjectivity. -/
  surjective_groupLieAlgebraMap : Function.Surjective (π.groupLieAlgebraMap I IT)
  /-- The form is closed. -/
  isClosed : σ.IsClosed
  /-- The form is invariant. -/
  mpullback_smul (g : G) :
    SmoothForm.mpullback (fun x : P ↦ g • x) (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ
  /-- The pullback of `μ` along `dπ` is a moment map of the action of `G`. -/
  isEquivariantMomentMap :
    σ.IsEquivariantMomentMap fun x ↦ (μ x).comp (π.groupLieAlgebraMap I IT).toLinearMap
  /-- The null directions of the form are orbit directions of the kernel. -/
  ker_bilinFormAt_le (x : P) :
    LinearMap.ker (σ.bilinFormAt x) ≤ (LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap).map
      ((InfinitesimalAction.fundamental I G IP P).eval x)
  /-- The kernel acts properly. -/
  properSMul_ker : ProperSMul π.ker P
  /-- The orbifold isotropy groups are finite. -/
  finite_stabilizer_ker (x : P) : Finite (MulAction.stabilizer π.ker x)
  /-- The orbifold is effective: its isotropy groups are generically trivial. Faithfulness of the
  action of the kernel on `P` is weaker when the kernel is not commutative: if `F` is a finite
  subgroup of `K` containing no nontrivial normal subgroup of `K`, then `K` acts faithfully on
  `K / F`, with all stabilizers conjugate to `F`. -/
  dense_setOf_stabilizer_ker_eq_bot : Dense {x : P | MulAction.stabilizer π.ker x = ⊥}
  /-- The torus acts effectively on the quotient by the kernel. -/
  mem_ker_of_forall_exists_smul_eq (g : G) (h : ∀ x : P, ∃ k ∈ π.ker, k • x = g • x) : g ∈ π.ker
  /-- The quotient by the kernel has twice the dimension of the torus. -/
  finrank_eq : finrank ℝ EP = finrank ℝ E + finrank ℝ ET

namespace IsToricOrbifoldPresentation

variable {σ : SmoothTwoForm IP P} {π : G →* T} {μ : P → Dual ℝ (GroupLieAlgebra IT T)}

omit [FiniteDimensional ℝ ET] in
/-- **The moment map of a toric orbifold presentation is invariant**, so it descends to the
orbifold. The torus is commutative, so its coadjoint action is trivial. -/
theorem apply_smul_eq (h : σ.IsToricOrbifoldPresentation I π μ) (g : G) (x : P) :
    μ (g • x) = μ x := by
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  have : LieGroup IT 1 T := .of_le (n := ∞) (by simp)
  have hg := h.isEquivariantMomentMap.apply_smul g x
  rw [π.coadjointRepresentation_comp_groupLieAlgebraMap, Lie.coadjointRepresentation_eq_one,
    one_apply_eq_self] at hg
  exact (LinearMap.cancel_right h.surjective_groupLieAlgebraMap).1 hg

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- The components `x ↦ ⟨μ x, τ⟩`, for `τ ∈ 𝔱`, of the moment map of a toric orbifold presentation
are smooth. -/
theorem contMDiff_apply (h : σ.IsToricOrbifoldPresentation I π μ) (τ : GroupLieAlgebra IT T) :
    ContMDiff IP 𝓘(ℝ) ∞ fun x ↦ μ x τ := by
  obtain ⟨ξ, rfl⟩ := h.surjective_groupLieAlgebraMap τ
  exact h.isEquivariantMomentMap.contMDiff ξ

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- **The null directions of the form of a toric orbifold presentation** at `x` are the values
`ξ_P(x)` of the fundamental vector fields of the `ξ ∈ 𝔤` with `dπ ξ = 0`. That these are null
directions follows from the moment map equation `σ(ξ_P, ·) = d⟨μ, dπ ξ⟩ = 0`. -/
theorem ker_bilinFormAt (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    LinearMap.ker (σ.bilinFormAt x) = (LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap).map
      ((InfinitesimalAction.fundamental I G IP P).eval x) := by
  refine (h.ker_bilinFormAt_le x).antisymm ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  ext v
  have hm := h.isEquivariantMomentMap.toIsMomentMap.eval₂_apply ξ x v
  have h0 : (fun y ↦ (μ y).comp (π.groupLieAlgebraMap I IT).toLinearMap ξ) = fun _ ↦ 0 :=
    funext fun y ↦ by rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hξ, map_zero]
  rw [h0] at hm
  rw [SmoothForm.bilinFormAt_apply, InfinitesimalAction.eval_apply, hm]
  simp [mvfderiv_const]

/-! ### The action of the kernel -/

section Kernel

variable [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : Lie.EmbeddedLieSubgroupData I π.ker F)

include d

/-- The kernel of `dπ` is the Lie algebra of the kernel `K` of `π`, for any embedded Lie subgroup
structure on `K`. -/
theorem ker_groupLieAlgebraMap (h : σ.IsToricOrbifoldPresentation I π μ) :
    letI := d.chartedSpace
    LinearMap.ker (π.groupLieAlgebraMap I IT).toLinearMap =
      LinearMap.range (π.ker.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap := by
  let φ : ContMDiffMonoidMorphism I IT ∞ G T := ⟨π, h.contMDiff_hom⟩
  refine Subgroup.ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype φ rfl
    h.surjective_hom (fun D ↦ ?_) d
  -- On left-invariant derivations the Lie map of `π` is `dπ`, which is surjective.
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  let e' := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IT) (G := T)
    (ContMDiffMul.isInteriorPoint (I := IT) (n := ∞) (by simp) (1 : T))
  obtain ⟨ξ, hξ⟩ := h.surjective_groupLieAlgebraMap (e' D)
  refine ⟨e.symm ξ, e'.injective (Eq.trans ?_ hξ)⟩
  -- As maps of tangent spaces, `dπ` is the derivative at the identity.
  exact (leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap φ (e.symm ξ)).trans
    ((congrArg (mfderiv I IT φ 1) (e.apply_symm_apply ξ)).trans
      (π.groupLieAlgebraMap_apply I ξ).symm)

/-- The kernel of `π` has dimension `dim G - dim T`. -/
theorem finrank_ker (h : σ.IsToricOrbifoldPresentation I π μ) :
    finrank ℝ F + finrank ℝ ET = finrank ℝ E := by
  let _ := d.chartedSpace
  have h₁ := (π.groupLieAlgebraMap I IT).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 h.surjective_groupLieAlgebraMap, finrank_top,
    h.ker_groupLieAlgebraMap d, LinearMap.finrank_range_of_inj
      d.injective_groupLieAlgebraMap_subtype] at h₁
  -- The tangent Lie algebras are the model spaces by definition.
  exact (add_comm _ _).trans h₁

variable [FiniteDimensional ℝ F]

/-- **The null directions of the form of a toric orbifold presentation** are the orbit directions
of the kernel `K` of `π`, for any embedded Lie subgroup structure on `K`. -/
theorem ker_bilinFormAt_eq_orbitTangent (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (I'' := IP) (M := P)
    LinearMap.ker (σ.bilinFormAt x) =
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) π.ker IP P).orbitTangent x := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  have hsmul := π.ker.subtype.fundamentalVectorField_groupLieAlgebraMap (I := I) (I' := IP)
    (M := P) (J := 𝓘(ℝ, F)) (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) fun _ _ ↦ rfl
  rw [h.ker_bilinFormAt x, h.ker_groupLieAlgebraMap d]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_range, exists_exists_eq_and,
    InfinitesimalAction.mem_orbitTangent_iff, InfinitesimalAction.eval_apply,
    InfinitesimalAction.fundamental_apply, ContinuousLinearMap.coe_coe, hsmul]

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] [I.Boundaryless] in
/-- **The kernel acts locally freely**: its isotropy algebras in a toric orbifold presentation are
trivial, because its stabilizers are finite. -/
theorem isotropy_ker_eq_bot [BoundarylessManifold IP P] [T2Space P]
    (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (I'' := IP) (M := P)
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) π.ker IP P).isotropy x = ⊥ := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  have : T2Space π.ker := 𝓘(ℝ, F).t2Space_of_lieGroup ∞
  have := h.finite_stabilizer_ker x
  exact Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot.1 inferInstance

/-- **The form of a toric orbifold presentation is symplectic on every manifold of slices.** Let
`s : X → P` be a map from a boundaryless manifold whose slice map `(k, x) ↦ k • s x` is a local
diffeomorphism `K × X → P`, where `K` is the kernel of `π`. Then `s^* σ` is a symplectic form on
`X`. -/
theorem isSymplectic_mpullback_of_isLocalDiffeomorph_smul
    (h : σ.IsToricOrbifoldPresentation I π μ)
    {ES HS X : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [CompleteSpace ES]
    [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [TopologicalSpace X] [ChartedSpace HS X]
    [IsManifold J ∞ X] [BoundarylessManifold J X] {s : X → P} (hs : ContMDiff J IP ∞ s)
    (hloc : letI := d.chartedSpace
      IsLocalDiffeomorph (𝓘(ℝ, F).prod J) IP ∞ fun p : π.ker × X ↦ p.1 • s p.2) :
    IsSymplectic (SmoothForm.mpullback s hs σ) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  exact SmoothTwoForm.isSymplectic_mpullback_of_isLocalDiffeomorph_smul (ι := id) contMDiff_id σ
    h.isClosed (fun y ↦ by
      rw [SmoothForm.mpullback_id]; exact h.ker_bilinFormAt_eq_orbitTangent d y) hloc

/-- **A toric orbifold presentation presents a symplectic orbifold of dimension `2 dim T`.** Let
`F'` be a vector space of dimension `2 dim T` and let `K` be the kernel of `π`. There are countably
many open subsets `U z` of `F'` and a smooth map `s` from their disjoint union to `P` that meets
every orbit of `K`, whose slice map `(k, u) ↦ k • s u` is a local diffeomorphism, and such that
`s^* σ` is a symplectic form. So the `U z` are orbifold charts of `P / K`, and `s^* σ` is the
symplectic form of `P / K` in these charts. -/
theorem exists_isLocalDiffeomorph_smul_sigma_and_isSymplectic [IP.Boundaryless]
    [T2Space P] [SecondCountableTopology P]
    (h : σ.IsToricOrbifoldPresentation I π μ)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (hF' : finrank ℝ F' = 2 * finrank ℝ ET) :
    letI := d.chartedSpace
    ∃ (S : Set P) (_ : S.Countable) (U : S → Opens F') (s : (Σ z : S, U z) → P)
      (hs : ContMDiff 𝓘(ℝ, F') IP ∞ s),
      IsLocalDiffeomorph (𝓘(ℝ, F).prod 𝓘(ℝ, F')) IP ∞
        (fun p : π.ker × (Σ z : S, U z) ↦ p.1 • s p.2) ∧
      (∀ y : P, ∃ k : π.ker, ∃ u, k • s u = y) ∧
      IsSymplectic (SmoothForm.mpullback s hs σ) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := IP) (M := P)
  have hdim : finrank ℝ F' + finrank ℝ F = finrank ℝ EP := by
    have := h.finrank_eq
    have := h.finrank_ker d
    omega
  obtain ⟨S, hS, U, s, hloc, hcover⟩ := exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot
    (I := 𝓘(ℝ, F)) (I' := IP) (G := π.ker) (h.isotropy_ker_eq_bot d) hdim
  have hs := contMDiff_of_contMDiff_smul_slice hloc.contMDiff
  exact ⟨S, hS, U, s, hs, hloc, hcover,
    h.isSymplectic_mpullback_of_isLocalDiffeomorph_smul d hs hloc⟩

end Kernel

end IsToricOrbifoldPresentation

end TauCeti.SmoothTwoForm
