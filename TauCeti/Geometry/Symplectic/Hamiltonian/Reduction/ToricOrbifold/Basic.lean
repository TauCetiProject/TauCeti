/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Cover
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
public import TauCeti.Geometry.Symplectic.Manifold.SliceChart
public import TauCeti.Topology.Algebra.ProperAction.Cocompact

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Map
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.GroupAction.NormalSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Preconnected
import TauCeti.Topology.Algebra.ProperAction.Orbit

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

* `apply_smul_eq`, `contMDiff_apply`, `contMDiff_toContinuousLinearMap`: `μ` is invariant under
  `G`, so it descends to `P / K`, and it is smooth.
* `ker_bilinFormAt`: the null directions of `σ` are exactly the directions `ξ_P(x)`, `dπ ξ = 0`.
  In particular they are orbit directions of `G` (`ker_bilinFormAt_le_orbitTangent`).
* `isOpen_preimage_image_toLinearMap`: the part of `P` over an open set of moment values is open.
* `mvfderiv_toContinuousLinearMap_apply`: the moment map equation `d⟨μ, dπ ξ⟩ = σ(ξ_P, ·)`.
* `mem_criticalPoints_iff`: the component `⟨μ, τ⟩` is critical at `x` exactly when `τ` is the
  image of an element of the isotropy algebra `𝔤_x`.
* `eq_zero_of_forall_apply_eq`: the component `⟨μ, τ⟩` is constant only for `τ = 0`.
* `finite_commutator_stabilizer`: the commutator subgroup of the stabilizer `G_x` is finite.
* `properSMul`: if `T` is compact, `G` acts properly.
* `mem_ker_of_eventually`: the torus acts effectively on every nonempty open subset of a connected
  toric orbifold.
* `finrank_eq_finrank_ker_add`: `dim P = dim K + 2 dim T`.
* `ker_bilinFormAt_eq_orbitTangent`, `isotropy_ker_eq_bot`: `K` acts locally freely, and its orbit
  directions are the null directions of `σ`.
* `injOn_groupLieAlgebraMap_isotropy`: `dπ` is injective on the isotropy algebras of `G`.
* `isSymplectic_mpullback_of_isLocalDiffeomorph_smul`: `σ` restricts to a symplectic form on every
  manifold of slices for `K`.
* `exists_isLocalDiffeomorph_smul_sigma_and_isSymplectic`: `P / K` is swept out by countably many
  slices of dimension `2 dim T`, on which `σ` is symplectic.
* `exists_isMulCommutative_le_stabilizer`: if `T` is compact, the stabilizer of a point contains a
  compact commutative subgroup with the same one-parameter subgroups.
* `injective_and_range_groupLieAlgebraMap_comp_subtype`: `dπ` maps the Lie algebra of a subgroup
  with the same one-parameter subgroups as the stabilizer of `x` isomorphically onto the image of
  the isotropy algebra of `x`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008.
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 2.4 (orbifolds as quotients by
  actions with finite stabilizers, and the frame bundle of an effective orbifold).
-/

public section

noncomputable section

open Function Module MulAction Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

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

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- The null directions of the form of a toric orbifold presentation are orbit directions of `G`. -/
theorem ker_bilinFormAt_le_orbitTangent (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    LinearMap.ker (σ.bilinFormAt x) ≤
      (InfinitesimalAction.fundamental I G IP P).orbitTangent x := by
  rw [h.ker_bilinFormAt, InfinitesimalAction.orbitTangent_eq_range]
  exact LinearMap.map_le_range

omit [LieGroup IT ∞ T] in
/-- The moment map of a toric orbifold presentation, read in the continuous dual of `𝔱`, is
smooth. -/
theorem contMDiff_toContinuousLinearMap (h : σ.IsToricOrbifoldPresentation I π μ) :
    ContMDiff IP 𝓘(ℝ, StrongDual ℝ ET) ∞
      fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ ET) :=
  -- The evaluations of `LinearMap.toContinuousLinearMap (μ x)` are the components of `μ x`.
  fun _ ↦ contMDiffAt_clm_apply.2 fun τ ↦ (h.contMDiff_apply τ).contMDiffAt

omit [LieGroup IT ∞ T] in
/-- The part of a toric orbifold presentation over an open set `W` of continuous linear forms, read
in the algebraic dual of `𝔱`, is open. -/
theorem isOpen_preimage_image_toLinearMap (h : σ.IsToricOrbifoldPresentation I π μ)
    {W : Set (StrongDual ℝ ET)} (hW : IsOpen W) :
    IsOpen (μ ⁻¹' (ContinuousLinearMap.toLinearMap '' W)) := by
  -- The Lie algebra `GroupLieAlgebra IT T` is the model space `ET`, and forgetting continuity is
  -- the inverse of `LinearMap.toContinuousLinearMap`.
  change IsOpen (μ ⁻¹' (ContinuousLinearMap.toLinearMap '' W : Set (Dual ℝ ET)))
  rw [← LinearMap.coe_toContinuousLinearMap_symm, LinearEquiv.image_symm_eq_preimage]
  exact hW.preimage h.contMDiff_toContinuousLinearMap.continuous

omit [LieGroup IT ∞ T] in
/-- **The moment map equation of a toric orbifold presentation**, for the moment map read in the
continuous dual of `𝔱`: the derivative of `μ` in the direction `v`, evaluated at `dπ ξ`, is
`σ(ξ_P, v)`. -/
theorem mvfderiv_toContinuousLinearMap_apply (h : σ.IsToricOrbifoldPresentation I π μ)
    (x : P) (v : TangentSpace IP x) (ξ : GroupLieAlgebra I G) :
    mvfderiv IP (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ ET)) x v
        (π.groupLieAlgebraMap I IT ξ) = σ.eval₂ x (fundamentalVectorField IP ξ x) v := by
  -- `GroupLieAlgebra IT T` is the model space `ET` by definition, so `dπ ξ` is a vector of `ET`.
  let τ : ET := π.groupLieAlgebraMap I IT ξ
  have hm := h.isEquivariantMomentMap.toIsMomentMap.eval₂_apply ξ x v
  rw [InfinitesimalAction.fundamental_apply] at hm
  exact ((ContinuousLinearMap.apply ℝ ℝ τ).mvfderiv_comp_apply
    (h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp)) v).symm.trans hm.symm

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- **Critical points of the components of the moment map.** The component `y ↦ ⟨μ y, τ⟩` of the
moment map of a toric orbifold presentation is critical at `x` exactly when `τ = dπ ξ` for an
element `ξ` of the isotropy algebra `𝔤_x`. If `τ = dπ ξ`, the component is critical at `x` exactly
when `ξ_P(x)` is a null vector of `σ`, so an orbit direction of the kernel of `π`. -/
theorem mem_criticalPoints_iff (h : σ.IsToricOrbifoldPresentation I π μ) {x : P}
    {τ : GroupLieAlgebra IT T} :
    x ∈ criticalPoints IP (fun y ↦ μ y τ) ↔
      ∃ ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x,
        π.groupLieAlgebraMap I IT ξ = τ := by
  have hμ := h.isEquivariantMomentMap.toIsMomentMap
  constructor
  · obtain ⟨ξ, rfl⟩ := h.surjective_groupLieAlgebraMap τ
    intro hτ
    have hξ := (hμ.mem_criticalPoints_iff_mem_ker ξ).1 hτ
    rw [h.ker_bilinFormAt] at hξ
    -- `ξ_P(x) = η_P(x)` with `dπ η = 0`, so `ξ - η` is isotropic with the same image as `ξ`.
    obtain ⟨η, hη, hηx⟩ := hξ
    rw [InfinitesimalAction.eval_apply] at hηx
    refine ⟨ξ - η, ?_, (map_sub _ ξ η).trans (sub_eq_self.2 (LinearMap.mem_ker.1 hη))⟩
    rw [InfinitesimalAction.mem_isotropy_iff, map_sub]
    exact sub_eq_zero.2 hηx.symm
  · rintro ⟨ξ, hξ, rfl⟩
    exact hμ.mem_criticalPoints_of_eq_zero ((InfinitesimalAction.mem_isotropy_iff _ _).1 hξ)

/-- **No component of the moment map of a toric orbifold is constant.** If the component
`y ↦ ⟨μ y, τ⟩` of the moment map of a toric orbifold presentation is constant, then `τ = 0`. Indeed
`τ` then lies in the image of every isotropy algebra, so its one-parameter subgroup in `T` fixes
every point of the orbifold, on which `T` acts effectively. -/
theorem eq_zero_of_forall_apply_eq (h : σ.IsToricOrbifoldPresentation I π μ)
    {τ : GroupLieAlgebra IT T} (hτ : ∀ x y : P, μ x τ = μ y τ) : τ = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space T := IT.t2Space_of_lieGroup ∞
  obtain ⟨ζ, rfl⟩ := h.surjective_groupLieAlgebraMap τ
  refine forall_mulInvariantExp_smul_eq_one_iff.1 fun t ↦ ?_
  rw [← map_smul, ← π.map_mulInvariantExp h.contMDiff_hom, ← MonoidHom.mem_ker]
  refine h.mem_ker_of_forall_exists_smul_eq _ fun x ↦ ?_
  -- At `x`, `exp (t ζ)` differs from an element of the stabilizer by one of the kernel.
  obtain ⟨ξ, hξ, hξζ⟩ := h.mem_criticalPoints_iff.1 <| show x ∈ criticalPoints IP
      (fun y ↦ μ y (π.groupLieAlgebraMap I IT ζ)) by
    rw [funext fun y ↦ hτ y x, criticalPoints_const]
    exact mem_univ x
  have hx := inv_mem (Lie.mem_isotropy_fundamental_iff.1 hξ t)
  refine ⟨mulInvariantExp (I := I) (t • ζ) * (mulInvariantExp (I := I) (t • ξ))⁻¹, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one,
      π.map_mulInvariantExp h.contMDiff_hom, π.map_mulInvariantExp h.contMDiff_hom, map_smul,
      map_smul, hξζ]
  · rw [mul_smul, MulAction.mem_stabilizer_iff.1 hx]

/-! ### The action of the kernel -/

omit [FiniteDimensional ℝ ET] in
/-- The kernel of the homomorphism to the torus is closed. -/
theorem isClosed_ker (h : σ.IsToricOrbifoldPresentation I π μ) : IsClosed (π.ker : Set G) := by
  have : T2Space T := IT.t2Space_of_lieGroup ∞
  exact (⟨π, h.contMDiff_hom.continuous⟩ : G →ₜ* T).isClosed_ker

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] in
/-- **Isotropy groups are commutative up to a finite group.** The commutator subgroup of the
stabilizer `G_x` of a point of a toric orbifold presentation is finite: it lies in the orbifold
isotropy group `K_x`, since `T` is commutative. -/
theorem finite_commutator_stabilizer (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    Finite (commutator (MulAction.stabilizer G x)) := by
  have := h.finite_stabilizer_ker x
  have hker (g : commutator (MulAction.stabilizer G x)) :
      ((g : MulAction.stabilizer G x) : G) ∈ π.ker :=
    Group.Abelianization.commutator_le_ker (π.comp (MulAction.stabilizer G x).subtype) g.property
  exact .of_injective (β := MulAction.stabilizer π.ker x)
    (fun g ↦ ⟨⟨_, hker g⟩, (g : MulAction.stabilizer G x).property⟩)
    fun _ _ hgg ↦ Subtype.ext (Subtype.ext congr(($hgg : π.ker).val))

/-- **The extension of the torus acts properly.** If the torus `T` of a toric orbifold presentation
is compact, `G` acts properly on `P`, since its cocompact subgroup `K` does. In particular the
stabilizers of the points of `P` in `G` are compact. -/
theorem properSMul [I.Boundaryless] [CompactSpace T] (h : σ.IsToricOrbifoldPresentation I π μ) :
    ProperSMul G P := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have : ContinuousSMul G P := ContMDiffSMul.continuousSMul (I := I) (I' := IP) ∞
  have := h.properSMul_ker
  -- `G ⧸ K` is diffeomorphic to `T`, so compact.
  let φ : ContMDiffMonoidMorphism I IT ∞ G T := ⟨π, h.contMDiff_hom⟩
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed_ker
  have := (Subgroup.quotientKerDiffeomorph I h.isClosed_ker φ rfl h.surjective_hom
    (φ.surjective_lieMap_of_surjective_groupLieAlgebraMap
      h.surjective_groupLieAlgebraMap)).toHomeomorph.symm.compactSpace
  exact .of_compactSpace_quotient π.ker

/-- **The torus acts effectively on every nonempty open subset of the orbifold.** If `P / K` is
connected and `T` is compact, an element of `G` that preserves the orbits of `K` near one point of
`P` lies in `K`. -/
theorem mem_ker_of_eventually [I.Boundaryless] [IP.Boundaryless] [CompactSpace T]
    [PreconnectedSpace (orbitRel.Quotient π.ker P)] (h : σ.IsToricOrbifoldPresentation I π μ)
    {g : G} {x : P} (hg : ∀ᶠ y in 𝓝 x, ∃ k ∈ π.ker, k • y = g • y) : g ∈ π.ker := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := h.properSMul
  have := h.properSMul_ker
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h.isClosed_ker
  have := d.finiteDimensional
  refine h.mem_ker_of_forall_exists_smul_eq g fun y ↦ ?_
  obtain ⟨k, hk⟩ := smul_mem_orbit_of_normal_of_eventually (I' := IP) d
    (fun y ↦ ProperSMul.isCompact_stabilizer y)
    (fun y ↦ have := h.finite_stabilizer_ker y; toFinite _)
    (hg.mono fun y ⟨k, hk, hky⟩ ↦ ⟨⟨k, hk⟩, hky⟩) y
  exact ⟨k, k.property, hk⟩

section Kernel

variable [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : Lie.EmbeddedLieSubgroupData I π.ker F)

include d

omit [FiniteDimensional ℝ ET] in
/-- **Dimensions of a presentation.** The manifold `P` of a toric orbifold presentation has the
dimension of the kernel `K` of the homomorphism to the torus plus `2 dim T`. -/
theorem finrank_eq_finrank_ker_add (h : σ.IsToricOrbifoldPresentation I π μ) :
    finrank ℝ EP = finrank ℝ F + 2 * finrank ℝ ET := by
  have hP := h.finrank_eq
  have hK := Subgroup.finrank_add_finrank_of_ker_eq ⟨π, h.contMDiff_hom⟩ rfl h.surjective_hom
    h.surjective_groupLieAlgebraMap d
  omega

variable [FiniteDimensional ℝ F]

/-- **The null directions of the form of a toric orbifold presentation** are the orbit directions
of the kernel `K` of `π`, for any embedded Lie subgroup structure on `K`. -/
theorem ker_bilinFormAt_eq_orbitTangent (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (I'' := IP) (M := P)
    LinearMap.ker (σ.bilinFormAt x) =
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) π.ker IP P).orbitTangent x := by
  let φ : ContMDiffMonoidMorphism I IT ∞ G T := ⟨π, h.contMDiff_hom⟩
  rw [h.ker_bilinFormAt x, Subgroup.orbitTangent_fundamental_eq_map_ker_groupLieAlgebraMap
    (N := π.ker) φ rfl h.surjective_hom
      (φ.surjective_lieMap_of_surjective_groupLieAlgebraMap h.surjective_groupLieAlgebraMap) d]

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] [I.Boundaryless] in
/-- **The kernel acts locally freely**: its isotropy algebras in a toric orbifold presentation are
trivial, because its stabilizers are finite. -/
theorem isotropy_ker_eq_bot (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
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

omit d in
/-- **The torus sees the isotropy algebras.** The differential of `π` is injective on the isotropy
algebra `𝔤_x` of every point `x` of a toric orbifold presentation, because the kernel of `π` acts
locally freely. -/
theorem injOn_groupLieAlgebraMap_isotropy (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    InjOn (π.groupLieAlgebraMap I IT)
      ((InfinitesimalAction.fundamental I G IP P).isotropy x) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) h.isClosed_ker
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := IP) (M := P)
  let φ : ContMDiffMonoidMorphism I IT ∞ G T := ⟨π, h.contMDiff_hom⟩
  intro ξ hξ ξ' hξ' hξξ'
  -- The difference is the image of an element `η` of the Lie algebra of the kernel.
  have hker := Subgroup.ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype
    (N := π.ker) φ rfl h.surjective_hom
      (φ.surjective_lieMap_of_surjective_groupLieAlgebraMap h.surjective_groupLieAlgebraMap) d
  obtain ⟨η, hη⟩ := hker.le
    (LinearMap.mem_ker.2 ((map_sub _ ξ ξ').trans (sub_eq_zero.2 hξξ')))
  -- As `η` is isotropic at `x`, it vanishes.
  have hηx : η ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, _) π.ker IP P).isotropy x :=
    (π.ker.subtype.groupLieAlgebraMap_mem_isotropy_fundamental_iff
      (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) fun _ _ ↦ rfl).1
        (by have hx := sub_mem hξ hξ'; rwa [← hη] at hx)
  rw [h.isotropy_ker_eq_bot d, LieSubalgebra.mem_bot] at hηx
  rw [hηx, map_zero] at hη
  exact sub_eq_zero.1 hη.symm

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
`s^* σ` is a symplectic form. So the `U z` are the slices of an étale presentation of `P / K`, and
`s^* σ` is its symplectic form read on these slices. -/
theorem exists_isLocalDiffeomorph_smul_sigma_and_isSymplectic [IP.Boundaryless]
    [SecondCountableTopology P]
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
    have := h.finrank_eq_finrank_ker_add d
    omega
  obtain ⟨S, hS, U, s, hloc, hcover⟩ := exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot
    (I := 𝓘(ℝ, F)) (I' := IP) (G := π.ker) (h.isotropy_ker_eq_bot d) hdim
  have hs := contMDiff_of_contMDiff_smul_slice hloc.contMDiff
  exact ⟨S, hS, U, s, hs, hloc, hcover,
    h.isSymplectic_mpullback_of_isLocalDiffeomorph_smul d hs hloc⟩

end Kernel

/-! ### A compact commutative subgroup of the stabilizer -/

section Stabilizer

variable [I.Boundaryless] [T2Space G]

/-- If the torus `T` of a toric orbifold presentation is compact, the stabilizer `G_x` of every
point `x` contains a compact commutative subgroup with the same one-parameter subgroups as
`G_x`. -/
theorem exists_isMulCommutative_le_stabilizer [CompactSpace T]
    (h : σ.IsToricOrbifoldPresentation I π μ) (x : P) :
    ∃ A : Subgroup G, IsMulCommutative A ∧ IsCompact (A : Set G) ∧ A ≤ stabilizer G x ∧
      ∀ ξ : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ A) ↔
        ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ stabilizer G x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.properSMul
  have hGx := ProperSMul.isCompact_stabilizer (G := G) x
  -- Take the identity component of `G_x`. It is central, because the commutator subgroup of `G_x`
  -- is finite.
  have hle := (stabilizer G x).ambientConnectedComponentOfOne_le
  refine ⟨(stabilizer G x).ambientConnectedComponentOfOne, ⟨⟨fun a b ↦ ?_⟩⟩,
    hGx.of_isClosed_subset (Subgroup.isClosed_ambientConnectedComponentOfOne hGx.isClosed) hle, hle,
    fun ξ ↦ ⟨fun hξ t ↦ hle (hξ t), fun hξ ↦
      Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
        (contMDiff_mulInvariantExp_smul ξ).continuous hξ (x₀ := 0) (by simp)⟩⟩
  have := h.finite_commutator_stabilizer x
  obtain ⟨a', -, ha⟩ := Subgroup.mem_ambientConnectedComponentOfOne.1 a.property
  obtain ⟨b', hb', hb⟩ := Subgroup.mem_ambientConnectedComponentOfOne.1 b.property
  have hc := Subgroup.mem_center_iff.1
    (Subgroup.connectedComponentOfOne_le_center_of_discreteTopology_commutator hb') a'
  exact Subtype.ext (by simpa [← ha, ← hb] using congrArg Subtype.val hc)

/-- Let `A ≤ G` be an embedded Lie subgroup with the same one-parameter subgroups as the stabilizer
`G_x` of a point of a toric orbifold presentation, such as a compact commutative subgroup of `G_x`
given by
`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isMulCommutative_le_stabilizer`. Then
`dπ` maps the Lie algebra of `A` isomorphically onto the image of the isotropy algebra `𝔤_x`. -/
theorem injective_and_range_groupLieAlgebraMap_comp_subtype
    (h : σ.IsToricOrbifoldPresentation I π μ) {x : P} {A : Subgroup G}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : Lie.EmbeddedLieSubgroupData I A F)
    (hA : ∀ ξ : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ A) ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ stabilizer G x) :
    letI := d.chartedSpace
    Injective ((π.groupLieAlgebraMap I IT).comp (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I)) ∧
      range ((π.groupLieAlgebraMap I IT).comp (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I)) =
        π.groupLieAlgebraMap I IT '' (InfinitesimalAction.fundamental I G IP P).isotropy x := by
  let _ := d.chartedSpace
  have hrange (ξ : GroupLieAlgebra I G) : ξ ∈ (A.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range ↔
      ξ ∈ (InfinitesimalAction.fundamental I G IP P).isotropy x := by
    rw [d.mem_range_groupLieAlgebraMap_subtype_iff, hA, Lie.mem_isotropy_fundamental_iff]
  exact ⟨fun η η' hη ↦ d.injective_groupLieAlgebraMap_subtype
    (h.injOn_groupLieAlgebraMap_isotropy x ((hrange _).1 ⟨η, rfl⟩) ((hrange _).1 ⟨η', rfl⟩) hη),
    Set.ext fun τ ↦ ⟨fun ⟨η, hη⟩ ↦ ⟨_, (hrange _).1 ⟨η, rfl⟩, hη⟩, fun ⟨ξ, hξ, hξτ⟩ ↦
      let ⟨η, hη⟩ := (hrange ξ).2 hξ; ⟨η, (congrArg _ hη).trans hξτ⟩⟩⟩

end Stabilizer

end IsToricOrbifoldPresentation

end TauCeti.SmoothTwoForm
