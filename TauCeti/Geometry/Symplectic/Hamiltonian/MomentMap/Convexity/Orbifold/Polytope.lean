/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity.Orbifold
public import TauCeti.Geometry.Toric.Delzant.VertexCone
import TauCeti.Analysis.Convex.LocalToGlobal.ExtremePoints
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Etale.Proper.Coarse
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Chart
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.LinearAlgebra.Basis.IntegralCoordinates

/-!
# The moment image of a symplectic toric orbifold is a rational simple polytope

Let `C` be a proper étale Lie groupoid with compact connected coarse space `|C|`, a presentation of
a compact connected orbifold, and let `σ` be a symplectic form on its objects. Let a torus `G`, a
compact connected commutative Lie group, act smoothly on the objects with finite kernel, preserving
`σ`, with a moment map `μ : C → 𝔤*` induced by a map `μ' : |C| → 𝔤*`, and suppose that
`dim C = 2 dim G`. So `(|C|, σ, μ')` is a symplectic toric orbifold. This file proves the polytope
half of the theorem of Lerman and Tolman: the image of `μ'` is a **rational simple polytope**
(`TauCeti.Toric.IsRationalSimple`), and its vertices are the values of `μ` at the objects fixed by
`G`.

The image is convex (`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_isomorphismClasses`). For
smooth toric manifolds its corners are spanned by a `ℤ`-basis of the lattice
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_eventually_mem_convexHull_range_iff_of_mem_fixedPoints`),
so the polytope is Delzant. For an orbifold the normals of a corner are primitive lattice vectors
which form a basis of `𝔤` over `ℝ` but need not generate the lattice.

## The hypotheses

* As in `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity.Orbifold`, the torus acts on
  the objects by an honest group action. A torus acting effectively on an orbifold in general acts
  on the objects of a presentation only after it is replaced by a finite cover, whose action on
  `|C|` is no longer effective. The manifold of objects is usually not connected, and an element of
  `G` may act trivially on some of its components only. This is why the kernel of the action is
  assumed finite, not trivial.
* The lattice is any integral lattice `i : N →+ 𝔤` such that `exp (2π i(n))` has finite order in
  `G` for every `n ∈ N`. The period lattice of `G` is an example, and so are the period lattices of
  the finite covers of `G` and of its quotients by finite subgroups, in particular of the torus
  acting effectively on `|C|`. The set of primitive normals depends on the lattice, the polytope
  does not.

## The proof

* **Finitely many vertices.** Near the class of an object `x`, the image of `μ'` is `μ x` plus the
  local cone `TauCeti.localCone I' μ x`, since `C → |C|` is continuous and open. So near this class
  the only possible extreme point of the image is `μ x`
  (`TauCeti.finite_extremePoints_range_of_map_nhds_eq`), and `|C|` is compact.
* **Vertices come from fixed objects.** The local cone contains the annihilator of the isotropy
  algebra `𝔤_x`. At an extreme point it contains no line, so `𝔤_x = 𝔤` and `G` fixes `x`.
* **The weights at a fixed object form a basis of `𝔤*`.** Near a fixed object, `μ` is
  `μ x - ½ Σₖ |zₖ|² αₖ` in a chart with values in `ℂⁿ`, `n = dim G`. If all the weights `αₖ` vanish
  on `ξ`, the component `μ'^ξ` is constant near the class of `x`. Local minima of the components are
  global, so `μ'^ξ` is constant, `ξ` lies in every isotropy algebra, and `ξ = 0` as the kernel of
  the action is finite. For an effective action on a connected manifold, the density of the locally
  free points gives this directly (`TauCeti.bijective_pi_of_mfderiv_eq`).
* **The corner is rational.** So the image near `μ x` is the cone of the covectors `μ x + ν` with
  `ν (bₖ) ≤ 0`, for the basis `b` of `𝔤` dual to the weights. The weights are integral on the
  periods of `G`, so a multiple of each `bₖ` lies in the lattice
  (`Module.Basis.exists_pos_nsmul_mem_closure`), and the inward normals are the primitive vectors
  on the rays of the `-bₖ`.
* A compact convex set with finitely many extreme points and such corners is a rational simple
  polytope (`TauCeti.Toric.existsUnique_isRationalSimple_facetPolyhedron_eq`).

## Main results

The following declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `map_nhds_isomorphismClasses_eq_nhdsWithin_vadd_localCone`: the local cones of `μ'` are those of
  `μ`.
* `isMinOn_of_isLocalMin_isomorphismClasses`: local minima of the components of `μ'` are global.
* `finite_extremePoints_range_isomorphismClasses`: the image of `μ'` has finitely many extreme
  points, for every torus action.
* `mem_fixedPoints_of_mem_extremePoints_isomorphismClasses`: an object over an extreme point of the
  image is fixed by the torus, for every torus action.
* `exists_corner_of_mem_fixedPoints_isomorphismClasses`: for a toric orbifold, the image has a
  simplicial rational corner at the value of each fixed object.
* `extremePoints_range_isomorphismClasses_eq_image_fixedPoints`: for a toric orbifold, the vertices
  of the image are the values at the fixed objects.
* `existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses`: the moment image of a
  toric orbifold is a rational simple polytope, with a unique facet set.
* `existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses_periodLattice`: the
  same for the period lattice of `G`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric varieties*,
  Transactions of the American Mathematical Society 349 (1997), 4201–4230.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*,
  Bull. Soc. Math. France 116 (1988), 315–339.
-/

public section

noncomputable section

open CategoryTheory Filter Function Module MulAction Set Topology
open scoped ContDiff Manifold Pointwise

namespace TauCeti

namespace SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsProperEtaleGroupoid I' J C]
  {σ : SmoothTwoForm I' C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [CommGroup G] [LieGroup I ∞ G] [CompactSpace G] [MulAction G C]
  [ContMDiffSMul I I' ∞ G C]
  {μ : C → Module.Dual ℝ (GroupLieAlgebra I G)}
  {μ' : Quotient (isIsomorphicSetoid C) → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Rational bases of a lattice.** Let `b` be a basis of `V` such that every lattice vector has a
positive multiple with integer coordinates in `b`. Then the ray opposite to each `b k` is spanned by
a primitive lattice vector. -/
private theorem exists_isPrimitive_eq_smul {ι N V : Type*} [Finite ι] [AddCommGroup N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V} (hi : Toric.IsIntegralLattice i)
    (b : Basis ι ℝ V)
    (hb : ∀ n, ∃ m : ℕ, 0 < m ∧ ∀ k, ∃ z : ℤ, b.repr (i (m • n)) k = z) (k : ι) :
    ∃ u : N, IsPrimitive u ∧ ∃ c : ℝ, c < 0 ∧ i u = c • b k := by
  have := hi.free
  choose m hm hint using hb
  have hspan : Submodule.span ℝ (range fun n ↦ i (m n • n)) = ⊤ := by
    refine eq_top_iff.2 (hi.span_range_eq_top.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨n, rfl⟩
    have hmn : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm n).ne'
    rw [SetLike.mem_coe, ← inv_smul_smul₀ hmn (i n), Nat.cast_smul_eq_nsmul, ← map_nsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  obtain ⟨d, hd, hmem⟩ := b.exists_pos_nsmul_mem_closure hspan (forall_mem_range.2 hint) k
  obtain ⟨n, hn⟩ : d • b k ∈ i.range :=
    (AddSubgroup.closure_le i.range).2 (range_subset_iff.2 fun n ↦ ⟨_, rfl⟩) hmem
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨e, w, he, hw, rfl⟩ := exists_eq_nsmul_isPrimitive (v := n) <| by
    rintro rfl
    rw [map_zero, ← Nat.cast_smul_eq_nsmul ℝ, eq_comm, smul_eq_zero] at hn
    exact hn.elim hd'.ne' (b.ne_zero k)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨-w, hw.neg, -(d / e), neg_lt_zero.2 (by positivity), ?_⟩
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hn
  rw [map_neg, neg_smul, div_eq_inv_mul, mul_smul, ← hn, inv_smul_smul₀ he'.ne']

include J

/-- **The local cones of an orbifold moment map.** Let `C` be a proper étale Lie groupoid with a
symplectic form `σ` on its objects, and let a compact commutative Lie group `G` act smoothly on the
objects, preserving `σ`, with a moment map `μ` induced by a map `μ'` on the coarse space of `C`.
Then `μ'`, read in the continuous dual `𝔤*`, maps the neighbourhood filter of the class of an object
`x` onto the neighbourhood filter of `μ x` within `μ x + localCone I' μ x`. -/
theorem map_nhds_isomorphismClasses_eq_nhdsWithin_vadd_localCone
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (x : C) :
    map (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E))
        (𝓝 (Quotient.mk _ x)) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  rw [← h.map_nhds_eq_nhdsWithin_vadd_localCone hσ hG x,
    ← (IsLieGroupoid.isOpenQuotientMap_isomorphismClassesMk I' J C).map_nhds_eq, map_map]
  simp only [comp_def, hμ']

variable [CompactSpace (Quotient (isIsomorphicSetoid C))]

/-- **The moment image of a compact symplectic orbifold has finitely many extreme points.** Let `C`
be a proper étale Lie groupoid with compact coarse space and a symplectic form `σ` on its objects.
Let a compact commutative Lie group `G` act smoothly on the objects, preserving `σ`, with a moment
map `μ` induced by a map `μ'` on the coarse space. Then the image of `μ'` has finitely many extreme
points. -/
theorem finite_extremePoints_range_isomorphismClasses
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) :
    ((range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)).extremePoints
      ℝ).Finite := by
  choose x hx using Quotient.mk_surjective (s := isIsomorphicSetoid C)
  refine finite_extremePoints_range_of_map_nhds_eq (C := fun q ↦ localCone I' μ (x q)) (fun q ↦ ?_)
    fun q ν hν t ht ↦ smul_mem_localCone hν ht.le
  have hq := h.map_nhds_isomorphismClasses_eq_nhdsWithin_vadd_localCone J hσ hG hμ' (x q)
  rwa [← hμ', hx] at hq

omit [CompactSpace (Quotient (isIsomorphicSetoid C))] in
/-- **An object over an extreme point of the moment image is fixed by the torus.** Let `C` be a
proper étale Lie groupoid with a symplectic form `σ` on its objects. Let a compact connected
commutative Lie group `G`, a torus, act smoothly on the objects, preserving `σ`, with a moment map
`μ` induced by a map `μ'` on the coarse space. If `μ x` is an extreme point of the image of `μ'`,
then `G` fixes `x`. -/
theorem mem_fixedPoints_of_mem_extremePoints_isomorphismClasses [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) {x : C}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈
      (range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)).extremePoints ℝ) :
    x ∈ fixedPoints G C := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  let S : Submodule ℝ E := ((InfinitesimalAction.fundamental I G I' C).isotropy x).toSubmodule
  -- The local cone contains the annihilator of the isotropy algebra.
  have hS : S = ⊤ := by
    by_contra hS
    obtain ⟨c, hc, hcS⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hS)
    refine hc (LinearMap.toContinuousLinearMap.map_eq_zero_iff.1
      (eq_zero_of_mem_extremePoints_range_of_map_nhds_eq
        (f := fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E))
        (x := Quotient.mk _ x) (C := localCone I' μ x) ?_ (by rwa [hμ']) fun t ↦
          mem_localCone_of_forall_eq_zero fun ξ hξ ↦ ?_))
    · rw [h.map_nhds_isomorphismClasses_eq_nhdsWithin_vadd_localCone J hσ hG hμ', hμ']
    · exact (congrArg (t * ·) (hcS hξ)).trans (mul_zero t)
  intro g
  obtain ⟨ξ, rfl⟩ := mulInvariantExp_surjective (I := I) (G := G) g
  have hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' C).isotropy x :=
    (hS.ge Submodule.mem_top : (ξ : E) ∈ S)
  have := Lie.mem_isotropy_fundamental_iff.1 hξ 1
  rwa [one_smul] at this

section Connected

variable [PreconnectedSpace (Quotient (isIsomorphicSetoid C))]

/-- **Local minima of the components of an orbifold moment map are global.** Let `C` be a proper
étale Lie groupoid with compact preconnected coarse space and a symplectic form `σ` on its objects.
Let a compact commutative Lie group `G` act smoothly on the objects, preserving `σ`, with a moment
map `μ` induced by a map `μ'` on the coarse space. If a component of `μ'` has a local minimum at
`q`, then it attains its minimum at `q`. -/
theorem isMinOn_of_isLocalMin_isomorphismClasses
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) {ξ : E} {q : Quotient (isIsomorphicSetoid C)}
    (hq : IsLocalMin (fun q ↦ μ' q ξ) q) : IsMinOn (fun q ↦ μ' q ξ) univ q := by
  have := IsProperEtaleGroupoid.t2Space_isomorphismClasses I' J (C := C)
  let ℓ : StrongDual ℝ E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ ξ).toLinearMap
  -- `μ'^ξ` is `ℓ ∘ μ'`: `LinearMap.toContinuousLinearMap` does not change values.
  have hcomp : (fun q ↦ μ' q ξ) =
      ℓ ∘ fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) := rfl
  rw [hcomp] at hq ⊢
  refine IsProperMap.isMinOn_of_isLocalMin_of_isConvexChart
    (ℓ.continuous_of_finiteDimensional.comp
      (h.continuous_toContinuousLinearMap_isomorphismClasses J hμ')).isProperMap (fun p ↦ ?_) hq
  obtain ⟨U, hpU, hU⟩ := h.exists_isConvexChart_isomorphismClasses J hσ hG hμ' p
  exact ⟨U, hpU, hU.linearMap_comp ℓ⟩

/-- **The weights at a fixed object separate points.** If the image of `μ'` near its value at `q` is
the cone of a family of weights which all vanish on `ξ`, then `ξ = 0`: the component of `μ'` along
`ξ` is constant near `q`, hence constant, so `ξ` lies in every isotropy algebra. -/
private theorem eq_zero_of_forall_weight_eq_zero [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) {q : Quotient (isIsomorphicSetoid C)}
    {n : ℕ} {α : Fin n → StrongDual ℝ E}
    (hmap : map (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)) (𝓝 q) =
      𝓝[(LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) +ᵥ range (weightMomentMap α)]
        (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E))
    {ξ : E} (hξ : ∀ k, α k ξ = 0) : ξ = 0 := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  -- The components along `ξ` and `-ξ` are constant near `q`, so they are minimal at `q`.
  have hle (ζ : E) (hζ : ∀ k, α k ζ = 0) (p) : μ' q ζ ≤ μ' p ζ := by
    refine h.isMinOn_of_isLocalMin_isomorphismClasses J hσ hG hμ' ?_ (mem_univ p)
    have : ∀ᶠ ν in map (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)) (𝓝 q),
        (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) ζ ≤ ν ζ := by
      rw [hmap]
      filter_upwards [self_mem_nhdsWithin]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      simp [weightMomentMap_apply, hζ]
    exact this
  refine Lie.eq_zero_of_forall_mem_isotropy_of_finite_ker (I := I) (I' := I') (G := G) (M := C)
    fun x ↦ ?_
  refine h.mem_isotropy_of_isLocalMin (hσ.isNondegenerate.nondegenerate_bilinFormAt x)
    (.of_forall fun y ↦ ?_) BoundarylessManifold.isInteriorPoint
  have h₁ := hle (-ξ) (fun k ↦ by rw [map_neg, hξ, neg_zero]) (Quotient.mk _ x)
  have h₂ := hle ξ hξ (Quotient.mk _ y)
  have h₃ (p) : μ' p (-ξ) = -μ' p ξ := (μ' p).map_neg ξ
  rw [h₃, h₃, neg_le_neg_iff] at h₁
  simpa only [hμ'] using h₁.trans h₂

/-- **The weights at a fixed object.** At the class of an object `x` fixed by `G`, the weights form
a basis of `𝔤*`: for the dual basis `b` of `𝔤`, in which the periods of `G` have integer
coordinates, the moment image near `μ x` is the simplicial cone of the covectors `μ x + ν` with
`ν (b k) ≤ 0`. -/
private theorem exists_basis_map_nhds_of_mem_fixedPoints [T2Space G]
    [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {x : C} (hx : x ∈ fixedPoints G C) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ ξ : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • ξ) = 1 →
        ∀ k, ∃ z : ℤ, b.repr ξ k = z) ∧
      map (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E))
          (𝓝 (Quotient.mk _ x)) =
        𝓝[(LinearMap.toContinuousLinearMap (μ' (Quotient.mk _ x)) : StrongDual ℝ E) +ᵥ
          {ν : StrongDual ℝ E | ∀ k, ν (b k) ≤ 0}]
          (LinearMap.toContinuousLinearMap (μ' (Quotient.mk _ x)) : StrongDual ℝ E) := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨n, χ, α, chart, r, -, hint, hxchart, -, -, -, -, -, -, hμchart⟩ :=
    h.exists_weightModelChart hσ hG (mem_fixedPoints.1 hx)
  -- The chart identifies the model `E'` of the objects with `ℂⁿ`, so `n = dim G`.
  obtain rfl : n = finrank ℝ E := by
    have := (chart.isLocalDiffeomorphAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) ∞ hxchart).finrank_eq (by simp)
    rw [Module.finrank_prod, finrank_euclideanSpace_fin] at this
    omega
  have hmap : map (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E))
      (𝓝 (Quotient.mk _ x)) =
        𝓝[(LinearMap.toContinuousLinearMap (μ' (Quotient.mk _ x)) : StrongDual ℝ E) +ᵥ
          range (weightMomentMap α)]
          (LinearMap.toContinuousLinearMap (μ' (Quotient.mk _ x)) : StrongDual ℝ E) := by
    rw [← (IsLieGroupoid.isOpenQuotientMap_isomorphismClassesMk I' J C).map_nhds_eq, map_map]
    simp only [comp_def, hμ']
    exact map_nhds_eq_nhdsWithin_vadd_range_weightMomentMap
      (e := chart.toOpenPartialHomeomorph)
      (f := fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))
      (ν := (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) (α := α)
      (fun y hy ↦ ContinuousLinearMap.ext fun ξ ↦ by
        rw [add_apply]
        exact hμchart y hy ξ) hxchart
  let Φ : E →ₗ[ℝ] Fin (finrank ℝ E) → ℝ := LinearMap.pi fun k ↦ (α k).toLinearMap
  have hΦ : Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ξ hξ ↦
    h.eq_zero_of_forall_weight_eq_zero J hσ hG hμ' hmap (congrFun hξ)
  let b : Basis (Fin (finrank ℝ E)) ℝ E :=
    .ofEquivFun (LinearEquiv.ofInjectiveOfFinrankEq Φ hΦ (by simp))
  have hb (ξ k) : b.repr ξ k = α k ξ := rfl
  refine ⟨b, fun ξ hξ k ↦ hint k ξ hξ, ?_⟩
  rw [hmap, b.range_weightMomentMap_of_repr hb]

variable {N : Type*} [AddCommGroup N] {i : N →+ E}

/-- **The moment image has a simplicial rational corner at each fixed object.** Let `C` be a proper
étale Lie groupoid with compact preconnected coarse space and a symplectic form `σ` on its objects.
Let a compact commutative Lie group `G` act smoothly on the objects with finite kernel, preserving
`σ`, with a moment map `μ` induced by a map `μ'` on the coarse space, and let
`dim C = 2 dim G`. Let `i : N →+ 𝔤` be an integral lattice such that `exp (2π i(n))` has finite
order for every `n ∈ N`. At the value `v = μ x` of an object `x` fixed by `G` there is a set `s ⊆ N`
of primitive lattice vectors, forming a basis of `𝔤`, such that the image of `μ'` satisfies the
inequalities `⟨v, i(n)⟩ ≤ ⟨y, i(n)⟩` for `n ∈ s`, and is cut out by them near `v`. -/
theorem exists_corner_of_mem_fixedPoints_isomorphismClasses [T2Space G]
    [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    (hi : Toric.IsIntegralLattice i)
    (hint : ∀ n, IsOfFinOrder (mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • i n)))
    {x : C} (hx : x ∈ fixedPoints G C) :
    ∃ s : Set N, (∀ n ∈ s, IsPrimitive n) ∧ LinearIndepOn ℝ i s ∧
      Submodule.span ℝ (i '' s) = ⊤ ∧
      (∀ q, ∀ n ∈ s, μ x (i n) ≤ μ' q (i n)) ∧
      ∀ᶠ y in 𝓝 (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E),
        y ∈ range (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)) ↔
          ∀ n ∈ s, μ x (i n) ≤ y (i n) := by
  set f := fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)
  obtain ⟨b, hbint, hmap⟩ := h.exists_basis_map_nhds_of_mem_fixedPoints J hσ hG hμ' hdim hx
  simp only [← hμ']
  set q : Quotient (isIsomorphicSetoid C) := Quotient.mk _ x
  -- A negative multiple of each `b k` is a primitive lattice vector `u k`.
  choose u hprim c hc huc using exists_isPrimitive_eq_smul hi b fun n ↦ by
    obtain ⟨m, hm, hmn⟩ := isOfFinOrder_iff_pow_eq_one.1 (hint n)
    refine ⟨m, hm, hbint _ ?_⟩
    rw [map_nsmul, smul_comm]
    exact (mulInvariantExp_nsmul _ m).trans hmn
  let b' := b.isUnitSMul fun k ↦ (hc k).ne.isUnit
  have hb' : ⇑b' = i ∘ u := funext fun k ↦ (b.isUnitSMul_apply _ k).trans (huc k).symm
  have hineq (y : StrongDual ℝ E) : (∀ n ∈ range u, f q (i n) ≤ y (i n)) ↔
      ∀ k, (y - f q) (b k) ≤ 0 := by
    simp only [forall_mem_range, huc, map_smul, smul_eq_mul, sub_apply, sub_nonpos]
    exact forall_congr' fun k ↦ mul_le_mul_left_of_neg (hc k)
  -- The inequalities hold near `q`, hence everywhere, since local minima are global.
  have hglobal (p) : ∀ n ∈ range u, f q (i n) ≤ f p (i n) := by
    refine forall_mem_range.2 fun k ↦
      h.isMinOn_of_isLocalMin_isomorphismClasses J hσ hG hμ' (ξ := i (u k)) ?_ (mem_univ p)
    have : ∀ᶠ ν in map f (𝓝 q), f q (i (u k)) ≤ ν (i (u k)) := by
      rw [hmap]
      filter_upwards [self_mem_nhdsWithin]
      rintro _ ⟨ν, hν, rfl⟩
      exact (hineq _).2 (by simpa [f] using hν) _ ⟨k, rfl⟩
    exact this
  refine ⟨range u, forall_mem_range.2 hprim, ?_, ?_, hglobal, ?_⟩
  · have hli : LinearIndependent ℝ (i ∘ u) := hb' ▸ b'.linearIndependent
    exact (linearIndepOn_range_iff hli.injective.of_comp i).2 hli
  · rw [← range_comp, ← hb', b'.span_eq]
  · have hrange : range f ∈ map f (𝓝 q) := range_mem_map
    rw [hmap, mem_nhdsWithin_iff_eventually] at hrange
    filter_upwards [hrange] with y hy
    refine ⟨?_, fun hy' ↦ hy ⟨_, (hineq y).1 hy', add_sub_cancel _ _⟩⟩
    rintro ⟨p, rfl⟩
    exact hglobal p

/-- **The vertices of the moment image are the images of the fixed objects.** Let `C` be a proper
étale Lie groupoid with compact preconnected coarse space and a symplectic form `σ` on its objects.
Let a compact connected commutative Lie group `G`, a torus, act smoothly on the objects with finite
kernel, preserving `σ`, with a moment map `μ` induced by a map `μ'` on the coarse space, and let
`dim C = 2 dim G`. Then the extreme points of the image of `μ'` are the values of `μ` at the objects
fixed by `G`. -/
theorem extremePoints_range_isomorphismClasses_eq_image_fixedPoints [PreconnectedSpace G]
    [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    (range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)).extremePoints ℝ =
      (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) '' fixedPoints G C := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · obtain ⟨q, rfl⟩ := extremePoints_subset hv
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    simp only [hμ'] at hv ⊢
    exact ⟨x, h.mem_fixedPoints_of_mem_extremePoints_isomorphismClasses J hσ hG hμ' hv, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, -, -, hspan, hle, -⟩ := h.exists_corner_of_mem_fixedPoints_isomorphismClasses J hσ hG
    hμ' hdim (isIntegralLattice_periodLatticeMap I G) (fun n ↦ by
      rw [(mulInvariantExp_two_pi_smul_eq_one_iff I G _).2 (mem_range_self n)]
      exact IsOfFinOrder.one) hx
  refine mem_extremePoints_iff_left.2 ⟨⟨Quotient.mk _ x, by simp only [hμ']⟩, ?_⟩
  rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ ⟨a, a', ha, ha', haa', hsum⟩
  -- The valid inequalities at `μ x` are equalities at `μ' p`, and their normals span `𝔤`.
  refine ContinuousLinearMap.coe_injective (LinearMap.ext_on hspan ?_)
  rintro _ ⟨n, hn, rfl⟩
  have h₀ := congrArg (fun ν : StrongDual ℝ E ↦ ν (periodLatticeMap I G n)) hsum
  have h₀' : a * μ' p (periodLatticeMap I G n) + a' * μ' p' (periodLatticeMap I G n) =
    μ x (periodLatticeMap I G n) := h₀
  have h₁ := hle p n hn
  have h₂ := hle p' n hn
  have : μ' p (periodLatticeMap I G n) = μ x (periodLatticeMap I G n) := by
    obtain rfl : a' = 1 - a := by linarith
    nlinarith
  exact this

/-- **The moment image of a symplectic toric orbifold is a rational simple polytope**
(Lerman–Tolman). Let `C` be a nonempty proper étale Lie groupoid with compact preconnected coarse
space and a symplectic form `σ` on its objects. Let a compact connected commutative Lie group `G`,
a torus, act smoothly on the objects with finite kernel, preserving `σ`, with a moment map `μ`
induced by a map `μ'` on the coarse space, and let `dim C = 2 dim G`. Let `i : N →+ 𝔤` be an
integral lattice such that `exp (2π i(n))` has finite order for every `n ∈ N`. Then there is a
unique finite set `P` of pairs (inward normal, support constant) whose presentation is rational
simple and cuts out the image of `μ'`. -/
theorem existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses [Nonempty C]
    [T2Space G] [PreconnectedSpace G] [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    (hi : Toric.IsIntegralLattice i)
    (hint : ∀ n, IsOfFinOrder (mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • i n))) :
    ∃! P : Set (N × ℝ), P.Finite ∧
      Toric.IsRationalSimple i (fun j : P ↦ (j : N × ℝ).1) (fun j : P ↦ (j : N × ℝ).2) ∧
      Toric.facetPolyhedron i (fun j : P ↦ (j : N × ℝ).1) (fun j : P ↦ (j : N × ℝ).2) =
        range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) := by
  have : Nonempty (Quotient (isIsomorphicSetoid C)) := ‹Nonempty C›.map (Quotient.mk _)
  refine Toric.existsUnique_isRationalSimple_facetPolyhedron_eq hi (range_nonempty _)
    (isCompact_range (h.continuous_toContinuousLinearMap_isomorphismClasses J hμ'))
    (LinearMap.convex_range_toContinuousLinearMap_iff.2
      (h.convex_range_isomorphismClasses J hσ hG hμ'))
    (h.finite_extremePoints_range_isomorphismClasses J hσ hG hμ') fun v hv ↦ ?_
  rw [h.extremePoints_range_isomorphismClasses_eq_image_fixedPoints J hσ hG hμ' hdim] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨s, hs, hli, hspan, -, hloc⟩ :=
    h.exists_corner_of_mem_fixedPoints_isomorphismClasses J hσ hG hμ' hdim hi hint hx
  exact ⟨s, hs, hli, hspan, hloc⟩

/-- **The moment image of a symplectic toric orbifold is a rational simple polytope for the period
lattice** `{ξ | exp (2π ξ) = 1}` of the torus `G` (`TauCeti.periodLattice`), read in `𝔤` through the
identification of left-invariant derivations with tangent vectors at `1`. -/
theorem existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses_periodLattice
    [Nonempty C] [T2Space G] [PreconnectedSpace G] [Finite (toPermHom G C).ker]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    ∃! P : Set (periodLattice I G × ℝ), P.Finite ∧
      Toric.IsRationalSimple (periodLatticeMap I G) (fun j : P ↦ (j : periodLattice I G × ℝ).1)
        (fun j : P ↦ (j : periodLattice I G × ℝ).2) ∧
      Toric.facetPolyhedron (periodLatticeMap I G) (fun j : P ↦ (j : periodLattice I G × ℝ).1)
        (fun j : P ↦ (j : periodLattice I G × ℝ).2) =
        range fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine h.existsUnique_isRationalSimple_facetPolyhedron_eq_range_isomorphismClasses J hσ hG hμ'
    hdim (isIntegralLattice_periodLatticeMap I G) fun n ↦ ?_
  rw [(mulInvariantExp_two_pi_smul_eq_one_iff I G _).2 (mem_range_self n)]
  exact IsOfFinOrder.one

end Connected

end SmoothTwoForm.IsMomentMap

end TauCeti
