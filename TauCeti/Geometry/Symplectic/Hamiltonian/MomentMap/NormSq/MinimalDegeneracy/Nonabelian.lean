/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Nonabelian
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Hessian

/-!
# Minimal degeneracy of the norm square of a nonabelian moment map at central values

Let a compact Lie group `G`, not necessarily commutative or connected, act smoothly on a
finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `K : 𝔤* → 𝔤` be symmetric, positive definite
and `Ad`-equivariant, such as the inverse of an `Ad`-invariant inner product on `𝔤`. Kirwan showed
that the norm square `f = ‖μ‖² = ⟨μ, K μ⟩` (`TauCeti.momentNormSq`) is *minimally degenerate*:
near each critical point it attains its minimum on a submanifold `Σ` exactly along the critical
set, and the tangent spaces of `Σ` there are maximal subspaces on which the Hessian of `f` is
positive semidefinite. For a torus this is
`TauCeti.SmoothTwoForm.IsMomentMap.exists_minimizingManifold_norm_apply_sq`. This file proves the
nonabelian statement at the critical points `x₀` whose moment value `β = μ x₀` is fixed by the
coadjoint action (`exists_minimizingManifold_momentNormSq_of_coadjoint_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). This is the local case of Kirwan's argument: at a
critical point with value `β`, the symplectic cross-section along the image of `ad β` is a
Hamiltonian space of the stabilizer `G_β`, on which the restriction of `β` to the Lie algebra of
`G_β` is fixed by the coadjoint action of `G_β`.

## The central torus and its weight chart

Since `β` is fixed by the coadjoint action and `K` is equivariant, `ξ = K β` is fixed by the
adjoint action, so its closed one-parameter subgroup `T_ξ` lies in the centre of `G`: the
adjoint stabilizer of `ξ` is the centralizer of `T_ξ`
(`TauCeti.Lie.stabilizer_adjointRepresentation_eq_centralizer_closedOneParameterSubgroup`). It is
a torus, and it fixes `x₀`, where `ξ_M` vanishes because `x₀` is critical. In its weight chart at
`x₀`, with coordinates `z_k = (q_k, p_k)`, the component `μ^ξ` is `μ^ξ(x₀) - ½ Σ_k a_k |z_k|²` for
real weights `a_k`, and the elements of `T_ξ` act by rotations of the planes `z_k` with speeds
`a_k`. Let `Σ` be the set of points whose
coordinates of positive weight vanish.

* **The minimum on `Σ`.** Expanding, `f = ‖μ - β‖² + 2 μ^ξ - ‖β‖²`, with `‖μ - β‖² ≥ 0`, and
  `μ^ξ ≥ μ^ξ(x₀)` on `Σ`. So `f ≥ f(x₀)` on `Σ`, with equality exactly when `μ = β` and the
  coordinates of nonzero weight vanish, that is, when `μ = β` and `ξ_M = 0`: these are the critical
  points of `f` with moment value `β`.
* **The Hessian.** As `T_ξ` is central, `μ` is invariant under it. At a critical point `y` with
  `μ y = β`, which `T_ξ` fixes, the half-turn of a plane of nonzero weight then shows that the
  derivative of `μ` vanishes on that plane. The Hessian of `f` at `y` is
  `w ↦ 2 ⟨dμ w, K dμ w⟩ + 2 Hess μ^ξ (w)`, positive semidefinite on the tangent space of `Σ` and
  negative definite on the planes of positive weight. These two subspaces are complementary, so
  the tangent space of `Σ` has dimension `dim M - ind_y f`.

The critical points of `f` near `x₀` must also have moment value `β`. This is a hypothesis of the
main theorem, which holds on a compact manifold (`eventually_apply_eq_of_coadjoint_eq`): the
function `ν ↦ ‖ν - β‖²` is invariant under the coadjoint action, so by Kirwan's finiteness theorem
(`finite_image_mk_orbitRel_criticalPoints_momentNormSq`) it takes finitely many values on the
critical set, and it vanishes only at `β`.

## Main results

* `TauCeti.hessianQuadraticForm_sum_mul_of_eq_zero`: the Hessian of `Σ i, u i * v i` at a common
  zero of the `u i` and `v i` is `w ↦ 2 Σ i, du_i(w) dv_i(w)`.

The others are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `exists_minimizingManifold_momentNormSq_of_coadjoint_eq`: minimal degeneracy of `‖μ‖²` at a
  critical point with central value whose nearby critical points share its moment value.
* `eventually_apply_eq_of_coadjoint_eq`: on a compact manifold, the critical points near such a
  point share its moment value.
* `exists_minimizingManifold_momentNormSq_of_coadjoint_eq_of_compactSpace`: minimal degeneracy at a
  critical point with central value, on a compact manifold.

## References

* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984, Sections 3, 4 and 10 (minimal degeneracy of the norm
  square of a moment map, and the reduction to the stabilizer of a critical value).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568.
-/

public section

open Filter Function Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- **The Hessian of a sum of products at a common zero.** If the functions `u i` and `v i` are
`C²` at `x` and vanish there, the Hessian of `Σ i, u i * v i` at `x` is
`w ↦ 2 Σ i, du_i(w) dv_i(w)`. -/
theorem hessianQuadraticForm_sum_mul_of_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type*} {s : Finset ι} {u v : ι → V → ℝ} {x : V}
    (hu : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) x) (hv : ∀ i ∈ s, ContDiffAt ℝ 2 (v i) x)
    (hu0 : ∀ i ∈ s, u i x = 0) (hv0 : ∀ i ∈ s, v i x = 0) (w : V) :
    hessianQuadraticForm (fun y ↦ ∑ i ∈ s, u i y * v i y) x w =
      2 * ∑ i ∈ s, fderiv ℝ (u i) x w * fderiv ℝ (v i) x w := by
  have hfun : (fun y ↦ ∑ i ∈ s, u i y * v i y) = ∑ i ∈ s, (u i * v i) := by
    funext y
    simp
  rw [hessianQuadraticForm_apply, hfun,
    fderiv_fderiv_sum (u := fun i ↦ u i * v i) fun i hi ↦ (hu i hi).mul (hv i hi),
    Finset.mul_sum]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [fderiv_fderiv_mul_apply (hu i hi) (hv i hi), hu0 i hi, hv0 i hi]
  ring

/-- **The Hessian of a sum of products of components.** For a map `m` from a normed space into a
continuous dual `W*`, `C²` at `z`, the Hessian at `z` of
`z' ↦ Σ i, (m z' - m z)(X i) (m z' - m z)(Y i)` is `w ↦ 2 Σ i, dm_z(w)(X i) dm_z(w)(Y i)`. -/
private theorem hessianQuadraticForm_sum_mul_apply_sub {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    {m : V → StrongDual ℝ W} {z : V} (hm : ContDiffAt ℝ 2 m z) (X Y : ι → W) (w : V) :
    hessianQuadraticForm (fun z' ↦ ∑ i, (m z' (X i) - m z (X i)) * (m z' (Y i) - m z (Y i))) z
        w =
      2 * ∑ i, fderiv ℝ m z w (X i) * fderiv ℝ m z w (Y i) := by
  have hderiv (A : W) : HasFDerivAt (fun z' ↦ m z' A - m z A)
      ((ContinuousLinearMap.apply ℝ ℝ A).comp (fderiv ℝ m z)) z :=
    ((ContinuousLinearMap.apply ℝ ℝ A).hasFDerivAt.comp _
      (hm.differentiableAt (by simp)).hasFDerivAt).sub_const _
  have hC (A : W) : ContDiffAt ℝ 2 (fun z' ↦ m z' A - m z A) z :=
    ((ContinuousLinearMap.apply ℝ ℝ A).contDiff.contDiffAt.comp _ hm).sub contDiffAt_const
  rw [hessianQuadraticForm_sum_mul_of_eq_zero (s := Finset.univ) (fun i _ ↦ hC (X i))
    (fun i _ ↦ hC (Y i)) (fun i _ ↦ sub_self _) (fun i _ ↦ sub_self _)]
  simp only [(hderiv _).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

/-- On the vectors supported where the weights `α k 1` are not positive, the weight model `μ^1` is
nonnegative, and it vanishes exactly at the vectors supported where the weights vanish. -/
private theorem weightMomentMap_nonneg_and_eq_zero_iff {n : ℕ} {α : Fin n → StrongDual ℝ ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ coordSubmodule {k | ¬0 < α k 1}) :
    0 ≤ weightMomentMap α z 1 ∧
      (weightMomentMap α z 1 = 0 ↔ z ∈ coordSubmodule {k | α k 1 = 0}) := by
  rw [mem_coordSubmodule] at hz
  -- Every term `-α_k(1) (q_k² + p_k²)` of `2 μ^1` is nonnegative.
  have hterm (k : Fin n) : 0 ≤ -(α k 1 * (z.1 k ^ 2 + z.2 k ^ 2)) := by
    by_cases hk : 0 < α k 1
    · simp [(hz k (by simpa using hk)).1, (hz k (by simpa using hk)).2]
    · exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (by positivity))
  have hw : weightMomentMap α z 1 = (1 / 2) * ∑ k, -(α k 1 * (z.1 k ^ 2 + z.2 k ^ 2)) := by
    rw [weightMomentMap_apply, Finset.sum_neg_distrib]
    ring
  refine ⟨hw ▸ mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ hterm k), ?_⟩
  rw [hw, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm k, mem_coordSubmodule]
  refine forall_congr' fun k ↦ ?_
  simp only [Finset.mem_univ, true_implies, neg_eq_zero, mul_eq_zero, mem_ofPred_eq]
  constructor
  · rintro (hk | hk) hk'
    · exact absurd hk hk'
    · exact ⟨by nlinarith [sq_nonneg (z.1 k), sq_nonneg (z.2 k)],
        by nlinarith [sq_nonneg (z.1 k), sq_nonneg (z.2 k)]⟩
  · intro hk
    by_cases hk' : α k 1 = 0
    · exact Or.inl hk'
    · simp [(hk hk').1, (hk hk').2]


namespace SmoothTwoForm.IsEquivariantMomentMap

open Lie
open scoped IsMulCommutative

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [I'.Boundaryless] [T2Space M] [I.Boundaryless] [CompactSpace G] [T2Space G] in
/-- A central element of `G` acting in a chart `ψ` by a rotation realizes that rotation by points
with the same value of `μ`, since a coadjoint-equivariant moment map is invariant under the
centre. -/
private theorem exists_mem_source_of_mem_center (h : σ.IsEquivariantMomentMap μ) {g : G}
    (hg : g ∈ Subgroup.center G) {n : ℕ}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {θ : Fin n → ℝ}
    (hgψ : ∀ y ∈ ψ.source, g • y ∈ ψ.source ∧ ψ (g • y) = weightRotation θ (ψ y)) :
    ∀ y ∈ ψ.source, ∃ y' ∈ ψ.source, ψ y' = weightRotation θ (ψ y) ∧ μ y' = μ y :=
  fun y hy ↦ ⟨g • y, (hgψ y hy).1, (hgψ y hy).2, by
    rw [h.apply_smul]
    ext X
    rw [coadjointRepresentation_apply, adjointContinuousLinearMap_eq_id_of_mem_center
      (inv_mem hg), ContinuousLinearMap.id_apply]⟩

/-- **The weight chart of a central torus.** Let `ξ ∈ 𝔤` be fixed by the adjoint action and let
`ξ_M` vanish at `x₀`. The closed one-parameter subgroup `T_ξ` is a central torus fixing `x₀`, and
its weight chart at `x₀` reads the component `μ^ξ` as `μ^ξ(x₀)` plus a weight-model quadratic form
with real weights `α_k(1)`. For each nonzero weight `α_k(1)`, some element of `T_ξ` acts in the
chart by a rotation that is the half-turn in the coordinate `k` and fixes the coordinates of weight
zero; since `T_ξ` is central, it preserves `μ`. -/
private theorem exists_weightChart_of_adjoint_eq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {ξ : GroupLieAlgebra I G} (hξ : ∀ g : G, adjointRepresentation ℝ I G g ξ = ξ)
    {x₀ : M} (hx₀ : InfinitesimalAction.fundamental I G I' M ξ x₀ = 0) :
    ∃ (n : ℕ) (ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞) (α : Fin n → StrongDual ℝ ℝ),
      x₀ ∈ ψ.source ∧ ψ x₀ = 0 ∧
      (∀ y ∈ ψ.source, μ y ξ = μ x₀ ξ + weightMomentMap α (ψ y) 1) ∧
      ∀ k, α k 1 ≠ 0 → ∃ θ : Fin n → ℝ, θ k = Real.pi ∧ (∀ j, α j 1 = 0 → θ j = 0) ∧
        ∀ y ∈ ψ.source, ∃ y' ∈ ψ.source, ψ y' = weightRotation θ (ψ y) ∧ μ y' = μ y := by
  -- The proof gives `T_ξ` its closed-subgroup Lie group structure through local instances, which
  -- every later step uses: it finds `η ∈ Lie(T_ξ)` with `dι η = ξ`, takes the weight chart of the
  -- stabilizer of `x₀` in `T_ξ` (`exists_weightChart_stabilizer`), reads `μ^ξ = μ^ξ(x₀) + μ_α^1`
  -- there, and realizes the half-turns by the elements `exp (s η)`.
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- `T = T_ξ` is a compact commutative central subgroup, with its closed-subgroup Lie group
  -- structure, acting on `M` with moment map `μ_T = μ ∘ dι`.
  set T := closedOneParameterSubgroup (I := I) ξ
  have hTc : T ≤ Subgroup.center G := fun t ht ↦ Subgroup.mem_center_iff.2 fun g ↦ by
    -- `g` fixes `ξ`, so it centralizes `T_ξ`.
    have hg : g ∈ (adjointRepresentation ℝ I G).stabilizer ξ :=
      Representation.mem_stabilizer.2 (hξ g)
    rw [stabilizer_adjointRepresentation_eq_centralizer_closedOneParameterSubgroup] at hg
    exact (Subgroup.mem_centralizer_iff.1 hg t ht).symm
  have hTcl : IsClosed (T : Set G) := isClosed_closedOneParameterSubgroup ξ
  set F := (lieSubalgebraOfSubgroup (I := I) T).toSubmodule
  set d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hTcl
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have : ContMDiffSMul 𝓘(ℝ, F) I' ∞ T M := d.contMDiffSMul
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  have hφ : MDifferentiableAt 𝓘(ℝ, F) I T.subtype 1 :=
    (d.contMDiff_subtypeVal 1).mdifferentiableAt (by simp)
  set L := T.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have hT := h.toIsMomentMap.comp_monoidHom T.subtype hφ fun _ _ ↦ rfl
  -- `ξ = dι η` for some `η` in the Lie algebra of `T`.
  obtain ⟨η, hη⟩ : ξ ∈ L.range := by
    rw [d.range_groupLieAlgebraMap_subtype, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
    refine ⟨(leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).symm ξ, (mem_lieSubalgebraOfSubgroup hTcl).2 fun t ↦ ?_,
      by simp⟩
    rw [lieExp_eq_mulInvariantExp, map_smul,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply, LieEquiv.apply_symm_apply]
    exact mulInvariantExp_smul_mem_closedOneParameterSubgroup ξ t
  replace hη : L η = ξ := hη
  -- `T` fixes the form, and `η` lies in the isotropy algebra of `x₀` for the action of `T`.
  have hGT : ∀ g : T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) g) σ = σ := fun g ↦ hG g
  obtain ⟨n, F', b, χ, ψ, hiso, hχ, hx₀ψ, hψ0, hequiv, -, hμψ, -, -⟩ :=
    hT.exists_weightChart_stabilizer hσ hGT x₀
  have hηiso : η ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, F) T I' M).isotropy x₀ := by
    rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply,
      ← MonoidHom.fundamentalVectorField_groupLieAlgebraMap T.subtype hφ
        (fun _ _ ↦ Subgroup.smul_def _ _) η, hη, ← InfinitesimalAction.fundamental_apply]
    exact hx₀
  set η' : F' := ⟨η, (hiso η).1 hηiso⟩
  -- The real weights `α k 1 = b k η'`.
  refine ⟨n, ψ, fun k ↦ b k η' • ContinuousLinearMap.id ℝ ℝ, hx₀ψ, hψ0, fun y hy ↦ ?_,
    fun k hk ↦ ?_⟩
  · have hy' := hμψ y hy η'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hη] at hy'
    rw [hy']
    simp [weightMomentMap_apply]
  -- The element `g = exp (s η)` of the stabilizer, with `s α_k(1) = π`, rotates the coordinate `j`
  -- by the angle `s α_j(1)`.
  replace hk : b k η' ≠ 0 := by simpa using hk
  set s := Real.pi / b k η'
  set g : MulAction.stabilizer T x₀ :=
    ⟨mulInvariantExp (I := 𝓘(ℝ, F)) (s • (η : GroupLieAlgebra 𝓘(ℝ, F) T)),
      mulInvariantExp_smul_mem_stabilizer ⟨η, hηiso⟩ s⟩
  have hχg (j : Fin n) : χ j g = Circle.exp (s * b j η') := by
    rw [hχ j g (s • η') rfl, map_smul, smul_eq_mul]
  refine ⟨fun j ↦ Complex.arg (χ j g), ?_, fun j hj ↦ ?_,
    exists_mem_source_of_mem_center h (hTc (g : T).property) fun y hy ↦ hequiv g y hy⟩
  · simp only [hχg, s, div_mul_cancel₀ _ hk, Circle.coe_exp,
      Complex.exp_pi_mul_I, Complex.arg_neg_one]
  · replace hj : b j η' = 0 := by simpa using hj
    simp only [hχg, hj, mul_zero, Circle.exp_zero, Circle.coe_one, Complex.arg_one]

omit [I'.Boundaryless] [T2Space M] [I.Boundaryless] [CompactSpace G] [T2Space G] in
/-- **Criticality in a weight chart.** In a chart reading `μ^ξ` as `μ^ξ(x₀)` plus the weight model
`μ_α^1`, the fundamental vector field `ξ_M` vanishes at `y` exactly when the coordinates of `ψ y` of
nonzero weight vanish. -/
private theorem fundamental_eq_zero_iff_mem_coordSubmodule (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) {ξ : GroupLieAlgebra I G} {x₀ : M} {n : ℕ}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {α : Fin n → StrongDual ℝ ℝ}
    (hψ : ∀ y ∈ ψ.source, μ y ξ = μ x₀ ξ + weightMomentMap α (ψ y) 1) {y : M}
    (hy : y ∈ ψ.source) :
    InfinitesimalAction.fundamental I G I' M ξ y = 0 ↔ ψ y ∈ coordSubmodule {k | α k 1 = 0} := by
  rw [← h.toIsMomentMap.mem_criticalPoints_iff (hσ.isNondegenerate.nondegenerate_bilinFormAt y) ξ,
    mem_criticalPoints, ψ.mvfderiv_eq_zero_iff_fderiv_comp_symm_eq_zero (by simp) hy
      (h.toIsMomentMap.mdifferentiableAt ξ y)]
  -- Near `ψ y`, `μ^ξ ∘ ψ⁻¹` is `μ^ξ(x₀) + μ_α^1`.
  have hev : (fun y ↦ μ y ξ) ∘ ψ.symm =ᶠ[𝓝 (ψ y)] fun z ↦ μ x₀ ξ + weightMomentMap α z 1 :=
    eventually_of_mem (ψ.open_target.mem_nhds (ψ.map_source hy)) fun z hz ↦ by
      have hz' := hψ _ (ψ.map_target hz)
      rw [ψ.right_inv hz] at hz'
      exact hz'
  rw [hev.fderiv_eq, fderiv_const_add, fderiv_weightMomentMap_apply_eq_zero_iff,
    weightGenerator_apply_eq_zero_iff, mem_coordSubmodule]
  refine forall_congr' fun k ↦ ?_
  simp only [mem_ofPred_eq]
  tauto

omit [I'.Boundaryless] [T2Space M] [I.Boundaryless] [CompactSpace G] [T2Space G] in
/-- **The moment map is stationary in the directions of nonzero weight.** Suppose that, for each
nonzero weight `α_k(1)`, a rotation fixing the coordinates of weight zero and acting as the
half-turn on the coordinate `k` is realized in the chart `ψ` by points with the same value of `μ`.
At a point `z` of the chart whose coordinates of nonzero weight vanish, the derivative of
`μ ∘ ψ⁻¹` then vanishes on every vector supported on the coordinates of nonzero weight. -/
private theorem fderiv_eq_zero_of_mem_coordSubmodule (h : σ.IsEquivariantMomentMap μ) {n : ℕ}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {α : Fin n → StrongDual ℝ ℝ}
    (hrot : ∀ k, α k 1 ≠ 0 → ∃ θ : Fin n → ℝ, θ k = Real.pi ∧ (∀ j, α j 1 = 0 → θ j = 0) ∧
      ∀ y ∈ ψ.source, ∃ y' ∈ ψ.source, ψ y' = weightRotation θ (ψ y) ∧ μ y' = μ y)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ ψ.target)
    (hz0 : z ∈ coordSubmodule {k | α k 1 = 0})
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ coordSubmodule {k | α k 1 = 0}ᶜ) :
    fderiv ℝ (fun z' ↦ (LinearMap.toContinuousLinearMap (μ (ψ.symm z')) : StrongDual ℝ E)) z w =
      0 := by
  set m := fun z' ↦ (LinearMap.toContinuousLinearMap (μ (ψ.symm z')) : StrongDual ℝ E)
  have hm : DifferentiableAt ℝ m z :=
    ((contMDiffOn_iff_contDiffOn.1 (h.toIsMomentMap.contMDiff_toContinuousLinearMap.comp_contMDiffOn
      ψ.symm.contMDiffOn_toFun)).contDiffAt (ψ.open_target.mem_nhds hz)).differentiableAt
        (by simp)
  -- Split `w` into its coordinate planes; those of weight zero vanish.
  have hsum : w = ∑ k, (EuclideanSpace.single k (w.1 k), EuclideanSpace.single k (w.2 k)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, WithLp.ofLp_sum]
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : α k 1 = 0
  · obtain ⟨h1, h2⟩ := mem_coordSubmodule.1 hw k (by simpa using hk)
    rw [h1, h2, show EuclideanSpace.single k (0 : ℝ) = 0 from PiLp.single_eq_zero_iff 2 k |>.2 rfl,
      Prod.mk_zero_zero, map_zero]
  -- The rotation `R` of `hrot` fixes `z`, preserves `m` near `z` and negates the plane `k`.
  obtain ⟨θ, hθk, hθ0, hθ⟩ := hrot k hk
  have hmR : m ∘ weightRotation θ =ᶠ[𝓝 z] m :=
    eventually_of_mem (ψ.open_target.mem_nhds hz) fun z' hz' ↦ by
      obtain ⟨y', hy', hψy', hμy'⟩ := hθ _ (ψ.map_target hz')
      rw [ψ.right_inv hz'] at hψy'
      have hy'' : ψ.symm (weightRotation θ z') = y' := by
        rw [← hψy']
        exact ψ.left_inv hy'
      simp only [comp_apply, m, hy'', hμy']
      -- The two sides differ only in how `ψ.symm` is coerced to a function.
      rfl
  have hRz : weightRotation θ z = z := by
    refine (weightRotation_apply_eq_self_iff θ z).2 fun i hi ↦ ⟨0, ?_⟩
    by_cases hi' : α i 1 = 0
    · simp [hθ0 i hi']
    · obtain ⟨h1, h2⟩ := mem_coordSubmodule.1 hz0 i hi'
      exact absurd hi (by simp [h1, h2])
  have hL : (fderiv ℝ m z).comp (weightRotation θ) = fderiv ℝ m z := by
    calc (fderiv ℝ m z).comp (weightRotation θ) = fderiv ℝ (m ∘ weightRotation θ) z := by
          rw [fderiv_comp z (by rwa [hRz]) (weightRotation θ).differentiableAt,
            ContinuousLinearMap.fderiv, hRz]
      _ = fderiv ℝ m z := hmR.fderiv_eq
  have hR : weightRotation θ (EuclideanSpace.single k (w.1 k), EuclideanSpace.single k (w.2 k)) =
      -(EuclideanSpace.single k (w.1 k), EuclideanSpace.single k (w.2 k)) := by
    ext j <;> by_cases hj : j = k <;> simp [weightRotation_apply_fst, weightRotation_apply_snd,
      hj, hθk]
  have h' := DFunLike.congr_fun hL
    (EuclideanSpace.single k (w.1 k), EuclideanSpace.single k (w.2 k))
  rw [ContinuousLinearMap.comp_apply, hR, map_neg] at h'
  rw [eq_comm, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h'
  exact (smul_eq_zero.1 h').resolve_left two_ne_zero

omit [I'.Boundaryless] [T2Space M] [I.Boundaryless] [CompactSpace G] [T2Space G] in
/-- **The Hessian of `‖μ‖²` in a central weight chart.** In a chart reading the component
`μ^{K β}`, for `β = μ x₀`, as `μ^{K β}(x₀)` plus the weight model `μ_α^1`, the Hessian of
`‖μ‖² = ⟨μ, K μ⟩` at a point `y` with `μ y = β` is `w ↦ 2 ⟨D, K D⟩ + 2 μ_α^1''(w)`, where
`D = d(μ ∘ ψ⁻¹)(w)` and `μ_α^1''(w) = -Σ_k α_k(1) (w_{q,k}² + w_{p,k}²)`. -/
private theorem hessianQuadraticForm_momentNormSq_comp_symm (h : σ.IsEquivariantMomentMap μ)
    {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν)) {x₀ : M} {n : ℕ}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {α : Fin n → StrongDual ℝ ℝ}
    (hψ : ∀ y ∈ ψ.source, μ y (K (μ x₀)) = μ x₀ (K (μ x₀)) + weightMomentMap α (ψ y) 1)
    {y : M} (hy : y ∈ ψ.source) (hyx : μ y = μ x₀)
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    hessianQuadraticForm (momentNormSq μ K ∘ ψ.symm) (ψ y) w =
      2 * (fderiv ℝ (fun z ↦ (LinearMap.toContinuousLinearMap (μ (ψ.symm z)) : StrongDual ℝ E))
          (ψ y) w) (K (fderiv ℝ (fun z ↦
            (LinearMap.toContinuousLinearMap (μ (ψ.symm z)) : StrongDual ℝ E)) (ψ y) w :
              E →ₗ[ℝ] ℝ)) -
        2 * ∑ k, α k 1 * (w.1 k ^ 2 + w.2 k ^ 2) := by
  set m := fun z ↦ (LinearMap.toContinuousLinearMap (μ (ψ.symm z)) : StrongDual ℝ E)
  set b := Module.finBasis ℝ (GroupLieAlgebra I G)
  set c := μ x₀ (K (μ x₀))
  have hm : ContDiffAt ℝ 2 m (ψ y) :=
    ((contMDiffOn_iff_contDiffOn.1 (h.toIsMomentMap.contMDiff_toContinuousLinearMap.comp_contMDiffOn
      ψ.symm.contMDiffOn_toFun)).contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hy))).of_le
        (by simp)
  have hm0 (X : GroupLieAlgebra I G) : m (ψ y) X = μ x₀ X := by
    have hy' : ψ.symm (ψ y) = y := ψ.left_inv hy
    simp only [m, hy', hyx, Lie.toContinuousLinearMap_dual_apply]
  -- `⟨ℓ, K ℓ⟩ = Σ i, ℓ(b i) ℓ(K (b.coord i))`, expanding `ℓ` in the dual basis.
  have hbasis (ℓ : Dual ℝ (GroupLieAlgebra I G)) : ∑ i, ℓ (b i) * ℓ (K (b.coord i)) = ℓ (K ℓ) := by
    calc ∑ i, ℓ (b i) * ℓ (K (b.coord i)) = ℓ (K (∑ i, ℓ (b i) • b.coord i)) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = ℓ (K ℓ) := by rw [b.sum_dual_apply_smul_coord ℓ]
  -- Near `ψ y`, `‖μ‖² ∘ ψ⁻¹` is `‖μ ∘ ψ⁻¹ - β‖²`, written in the dual basis, plus `c + 2 μ_α^1`.
  set F₁ := fun z ↦ ∑ i, (m z (b i) - m (ψ y) (b i)) *
    (m z (K (b.coord i)) - m (ψ y) (K (b.coord i)))
  have hev : momentNormSq μ K ∘ ψ.symm =ᶠ[𝓝 (ψ y)] F₁ + fun z ↦ c + 2 * weightMomentMap α z 1 :=
    eventually_of_mem (ψ.open_target.mem_nhds (ψ.map_source hy)) fun z hz ↦ by
      have hz' : μ (ψ.symm z) (K (μ x₀)) = c + weightMomentMap α z 1 := by
        have h' := hψ _ (ψ.map_target hz)
        rw [ψ.right_inv hz] at h'
        exact h'
      have hsum := hbasis (μ (ψ.symm z) - μ x₀)
      simp only [LinearMap.sub_apply, map_sub] at hsum
      have hsym := hK (μ x₀) (μ (ψ.symm z))
      simp only [comp_apply, momentNormSq_apply, Pi.add_apply, F₁, hm0, m,
        Lie.toContinuousLinearMap_dual_apply, hsum]
      linear_combination hsym + 2 * hz'
  have hC (X : E) : ContDiffAt ℝ 2 (fun z ↦ m z X - m (ψ y) X) (ψ y) :=
    ((ContinuousLinearMap.apply ℝ ℝ X).contDiff.contDiffAt.comp _ hm).sub contDiffAt_const
  have h2 : hessianQuadraticForm (fun z ↦ c + 2 * weightMomentMap α z 1) (ψ y) w =
      2 * -∑ k, α k 1 * (w.1 k ^ 2 + w.2 k ^ 2) := by
    rw [hessianQuadraticForm_const_add,
      show (fun z ↦ 2 * weightMomentMap α z 1) = (2 : ℝ) • fun z ↦ weightMomentMap α z 1 from rfl,
      hessianQuadraticForm_smul, smul_apply,
      hessianQuadraticForm_weightMomentMap_apply, smul_eq_mul]
  have h3 := DFunLike.congr_fun (hessianQuadraticForm_add (x := ψ y)
    (ContDiffAt.sum fun i _ ↦ (hC _).mul (hC _) : ContDiffAt ℝ 2 F₁ _)
    (contDiffAt_const.add (contDiffAt_const.mul (contDiff_weightMomentMap_apply α 1).contDiffAt) :
      ContDiffAt ℝ 2 (fun z ↦ c + 2 * weightMomentMap α z 1) _)) w
  -- `GroupLieAlgebra I G` is definitionally the model space `E` of `m`'s dual.
  rw [add_apply, hessianQuadraticForm_sum_mul_apply_sub hm (fun i ↦ show E from b i)
    (fun i ↦ show E from K (b.coord i)) w, h2] at h3
  rw [hessianQuadraticForm_congr_of_eventuallyEq hev, h3]
  linear_combination 2 * hbasis (fderiv ℝ m (ψ y) w : E →ₗ[ℝ] ℝ)

omit [I'.Boundaryless] [T2Space M] [I.Boundaryless] [CompactSpace G] [T2Space G] in
/-- **The minimum property in a central weight chart.** In a chart reading `μ^{K β}`, for
`β = μ x₀`, as `μ^{K β}(x₀)` plus the weight model `μ_α^1`, let `Σ` be the set of points whose
coordinates of positive weight vanish. At a point `y` of the chart, `‖μ‖²` is at least `‖μ‖²(x₀)`
when `ψ y ∈ Σ`; and if `μ y = β` whenever `y` is critical, then `y` is critical exactly when
`ψ y ∈ Σ` and `‖μ‖²(y) = ‖μ‖²(x₀)`. -/
private theorem le_momentNormSq_and_mvfderiv_eq_zero_iff (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) {x₀ : M} {n : ℕ}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {α : Fin n → StrongDual ℝ ℝ}
    (hψ : ∀ y ∈ ψ.source, μ y (K (μ x₀)) = μ x₀ (K (μ x₀)) + weightMomentMap α (ψ y) 1)
    {y : M} (hy : y ∈ ψ.source) :
    (ψ y ∈ coordSubmodule {k | ¬0 < α k 1} → momentNormSq μ K x₀ ≤ momentNormSq μ K y) ∧
      ((mvfderiv I' (momentNormSq μ K) y = 0 → μ y = μ x₀) →
        (mvfderiv I' (momentNormSq μ K) y = 0 ↔
          ψ y ∈ coordSubmodule {k | ¬0 < α k 1} ∧
            momentNormSq μ K y = momentNormSq μ K x₀)) := by
  set β := μ x₀
  -- `‖μ‖² = ‖μ - β‖² + 2 μ^{K β} - ‖β‖²`, with `‖μ - β‖² ≥ 0`.
  have hf : momentNormSq μ K y = (μ y - β) (K (μ y - β)) + 2 * μ y (K β) - β (K β) := by
    have hs := hK β (μ y)
    simp only [momentNormSq_apply, map_sub, LinearMap.sub_apply]
    linarith
  have hH : 0 ≤ (μ y - β) (K (μ y - β)) := by
    by_cases hne : μ y - β = 0
    · simp [hne]
    · exact (hKpos _ hne).le
  have hfx₀ : momentNormSq μ K x₀ = β (K β) := momentNormSq_apply μ K x₀
  have hcrit : mvfderiv I' (momentNormSq μ K) y = 0 ↔
      InfinitesimalAction.fundamental I G I' M (K (μ y)) y = 0 := by
    rw [← mem_criticalPoints]
    exact h.toIsMomentMap.mem_criticalPoints_momentNormSq_iff hK
      (hσ.isNondegenerate.nondegenerate_bilinFormAt y)
  have hfund := fundamental_eq_zero_iff_mem_coordSubmodule h hσ hψ hy
  have hg := hψ y hy
  refine ⟨fun hS ↦ ?_, fun hloc ↦ ⟨fun hc ↦ ?_, fun ⟨hS, hfc⟩ ↦ ?_⟩⟩
  · linarith [(weightMomentMap_nonneg_and_eq_zero_iff hS).1]
  · -- A critical point has `μ y = β`, so `(K β)_M` vanishes there.
    have hμ := hloc hc
    have hz := hfund.1 (hμ ▸ hcrit.1 hc)
    refine ⟨mem_coordSubmodule.2 fun k hk ↦ mem_coordSubmodule.1 hz k ?_,
      by rw [momentNormSq_apply, hμ, hfx₀]⟩
    simp only [mem_ofPred_eq, not_not] at hk ⊢
    exact hk.ne'
  · -- `‖μ‖²(y) = ‖β‖²` forces `‖μ - β‖² = 0` and `μ_α^1 = 0` at `ψ y`.
    obtain ⟨hw0, hw⟩ := weightMomentMap_nonneg_and_eq_zero_iff hS
    have hH0 : (μ y - β) (K (μ y - β)) = 0 := by linarith [hfc]
    have hμ : μ y = β := by
      by_contra hne
      exact (hKpos _ (sub_ne_zero.2 hne)).ne' hH0
    rw [hcrit, hμ]
    exact hfund.2 (hw.1 (by linarith))

omit [IsManifold I' ∞ M] [T2Space M] in
/-- **The critical Hessian read in a chart.** At a critical point `y` of a `C²` function `f`, in the
source of a chart `ψ` onto a normed space, the critical Hessian of `f` is the Hessian of the
coordinate expression `f ∘ ψ⁻¹` at `ψ y` read through `dψ_y`, and the Morse indices agree. -/
private theorem criticalHessian_apply_eq_and_manifoldMorseIndex_eq {N : Type*}
    [NormedAddCommGroup N] [NormedSpace ℝ N] (ψ : PartialDiffeomorph I' 𝓘(ℝ, N) M N ∞)
    {f : M → ℝ} (hf : ContMDiff I' 𝓘(ℝ) 2 f) {y : M} (hy : y ∈ ψ.source)
    (hc : mvfderiv I' f y = 0) :
    (∀ v : TangentSpace I' y, criticalHessian I' f y v v =
        hessianQuadraticForm (f ∘ ψ.symm) (ψ y) (mvfderiv I' ψ y v)) ∧
      manifoldMorseIndex I' f y = morseIndex (f ∘ ψ.symm) (ψ y) := by
  have hQ := toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph (κ := ψ)
    (by simp) hy (hf y) hc
  refine ⟨fun v ↦ ?_, ?_⟩
  · have h₁ := congr($hQ v)
    simp at h₁
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply ψ y v,
      NormedSpace.fromTangentSpace_apply]
    exact h₁.trans (QuadraticMap.comp_apply _ _ _)
  · rw [manifoldMorseIndex_eq_sigNeg_criticalHessian, hQ, morseIndex_def]
    exact QuadraticForm.sigNeg_comp_of_surjective _
      (ψ.isInvertible_mfderiv (by simp) hy).surjective

omit [I'.Boundaryless] [T2Space M] [I.Boundaryless] [CompactSpace G] [T2Space G] in
/-- In a central weight chart, at a point `y` with `μ y = μ x₀`, the Hessian of `‖μ‖² ∘ ψ⁻¹` is
positive semidefinite on the vectors whose coordinates of positive weight vanish. -/
private theorem hessianQuadraticForm_nonneg_of_mem_coordSubmodule (h : σ.IsEquivariantMomentMap μ)
    {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) {x₀ : M} {n : ℕ}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {α : Fin n → StrongDual ℝ ℝ}
    (hψ : ∀ y ∈ ψ.source, μ y (K (μ x₀)) = μ x₀ (K (μ x₀)) + weightMomentMap α (ψ y) 1)
    {y : M} (hy : y ∈ ψ.source) (hμ : μ y = μ x₀)
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ coordSubmodule {k | ¬0 < α k 1}) :
    0 ≤ hessianQuadraticForm (momentNormSq μ K ∘ ψ.symm) (ψ y) w := by
  rw [hessianQuadraticForm_momentNormSq_comp_symm h hK hψ hy hμ]
  set D := fderiv ℝ (fun z ↦ (LinearMap.toContinuousLinearMap (μ (ψ.symm z)) :
    StrongDual ℝ E)) (ψ y) w
  -- `⟨D, K D⟩ ≥ 0`, and every term `α_k(1) |w_k|²` is nonpositive on these vectors.
  have h1 : 0 ≤ D (K (D : E →ₗ[ℝ] ℝ)) := by
    by_cases hD : (D : E →ₗ[ℝ] ℝ) = 0
    · rw [show D = 0 from ContinuousLinearMap.coe_injective hD]
      exact le_of_eq rfl
    · exact (hKpos _ hD).le
  have h2 : ∑ k, α k 1 * (w.1 k ^ 2 + w.2 k ^ 2) ≤ 0 := Finset.sum_nonpos fun k _ ↦ by
    by_cases hk : 0 < α k 1
    · obtain ⟨h1, h2⟩ := mem_coordSubmodule.1 hw k (by simpa using hk)
      simp [h1, h2]
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (by positivity)
  linarith

omit [I'.Boundaryless] [T2Space M] [I.Boundaryless] [CompactSpace G] [T2Space G] in
/-- In a central weight chart with rotations as in `fderiv_eq_zero_of_mem_coordSubmodule`, at a
point `y` with `μ y = μ x₀` whose coordinates of nonzero weight vanish, the Hessian of
`‖μ‖² ∘ ψ⁻¹` is negative definite on the vectors supported on the coordinates of positive
weight. -/
private theorem posDef_restrict_neg_hessianQuadraticForm (h : σ.IsEquivariantMomentMap μ)
    {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    {x₀ : M} {n : ℕ}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {α : Fin n → StrongDual ℝ ℝ}
    (hψ : ∀ y ∈ ψ.source, μ y (K (μ x₀)) = μ x₀ (K (μ x₀)) + weightMomentMap α (ψ y) 1)
    (hrot : ∀ k, α k 1 ≠ 0 → ∃ θ : Fin n → ℝ, θ k = Real.pi ∧ (∀ j, α j 1 = 0 → θ j = 0) ∧
      ∀ y ∈ ψ.source, ∃ y' ∈ ψ.source, ψ y' = weightRotation θ (ψ y) ∧ μ y' = μ y)
    {y : M} (hy : y ∈ ψ.source) (hμ : μ y = μ x₀)
    (hz0 : ψ y ∈ coordSubmodule {k | α k 1 = 0}) :
    ((-hessianQuadraticForm (momentNormSq μ K ∘ ψ.symm) (ψ y)).restrict
      (coordSubmodule {k | ¬0 < α k 1}ᶜ)).PosDef := fun w hw ↦ by
  obtain ⟨w, hwN⟩ := w
  -- The derivative of `μ ∘ ψ⁻¹` vanishes on `w`, which is supported on nonzero weights.
  have hw' : w ∈ coordSubmodule {k | α k 1 = 0}ᶜ := mem_coordSubmodule.2 fun k hk ↦
    mem_coordSubmodule.1 hwN k fun hk' ↦ hk (by simpa using (ne_of_gt (by simpa using hk')))
  rw [QuadraticMap.restrict_apply, neg_apply, hessianQuadraticForm_momentNormSq_comp_symm h hK hψ hy
    hμ, fderiv_eq_zero_of_mem_coordSubmodule h hrot (ψ.map_source hy) hz0 hw']
  -- Some coordinate of `w`, necessarily of positive weight, is nonzero.
  obtain ⟨k, hk⟩ : ∃ k, w.1 k ≠ 0 ∨ w.2 k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw (Subtype.ext (Prod.ext (PiLp.ext fun k ↦ (hcon k).1)
      (PiLp.ext fun k ↦ (hcon k).2)))
  have hαk : 0 < α k 1 := by
    by_contra hk'
    have := mem_coordSubmodule.1 hwN k (by simpa using hk')
    tauto
  have hpos : 0 < ∑ k, α k 1 * (w.1 k ^ 2 + w.2 k ^ 2) :=
    Finset.sum_pos' (fun j _ ↦ by
      by_cases hj : 0 < α j 1
      · positivity
      · obtain ⟨h1, h2⟩ := mem_coordSubmodule.1 hwN j (by simpa using hj)
        simp [h1, h2])
      ⟨k, Finset.mem_univ _, mul_pos hαk (by rcases hk with hk | hk <;> positivity)⟩
  have h0 : (0 : StrongDual ℝ E) (K ((0 : StrongDual ℝ E) : E →ₗ[ℝ] ℝ)) = 0 := rfl
  simp only [h0]
  linarith

omit [T2Space M] [I.Boundaryless] [CompactSpace G] [T2Space G] in
/-- **The Hessian at the critical points of a central weight chart.** In a chart reading
`μ^{K β}`, for `β = μ x₀`, as `μ^{K β}(x₀)` plus the weight model `μ_α^1`, with rotations as in
`fderiv_eq_zero_of_mem_coordSubmodule`, let `y` be a critical point of `‖μ‖²` in the chart with
`μ y = β`. The critical Hessian at `y` is positive semidefinite on the preimage `K_y` under `dψ_y`
of the vectors whose coordinates of positive weight vanish, and `dim K_y + ind_y ‖μ‖² = dim M`. -/
private theorem criticalHessian_nonneg_and_finrank_add_manifoldMorseIndex
    (hσ : σ.IsSymplectic) (h : σ.IsEquivariantMomentMap μ)
    {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν)) {x₀ : M} {n : ℕ}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {α : Fin n → StrongDual ℝ ℝ}
    (hψ : ∀ y ∈ ψ.source, μ y (K (μ x₀)) = μ x₀ (K (μ x₀)) + weightMomentMap α (ψ y) 1)
    (hrot : ∀ k, α k 1 ≠ 0 → ∃ θ : Fin n → ℝ, θ k = Real.pi ∧ (∀ j, α j 1 = 0 → θ j = 0) ∧
      ∀ y ∈ ψ.source, ∃ y' ∈ ψ.source, ψ y' = weightRotation θ (ψ y) ∧ μ y' = μ y)
    {y : M} (hy : y ∈ ψ.source) (hc : mvfderiv I' (momentNormSq μ K) y = 0)
    (hμ : μ y = μ x₀) :
    (∀ v : TangentSpace I' y, mvfderiv I' ψ y v ∈ coordSubmodule {k | ¬0 < α k 1} →
        0 ≤ criticalHessian I' (momentNormSq μ K) y v v) ∧
      finrank ℝ ((coordSubmodule {k | ¬0 < α k 1}).comap (mvfderiv I' ψ y :
          TangentSpace I' y →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) +
        manifoldMorseIndex I' (momentNormSq μ K) y = finrank ℝ E' := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- `ψ y` has no coordinates of nonzero weight, since `(K β)_M` vanishes at `y`.
  have hz0 : ψ y ∈ coordSubmodule {k | α k 1 = 0} := by
    refine (fundamental_eq_zero_iff_mem_coordSubmodule h hσ hψ hy).1 ?_
    rw [← hμ]
    exact (h.toIsMomentMap.mem_criticalPoints_momentNormSq_iff hK
      (hσ.isNondegenerate.nondegenerate_bilinFormAt y)).1 (mem_criticalPoints.2 hc)
  obtain ⟨hcH, hidx⟩ := criticalHessian_apply_eq_and_manifoldMorseIndex_eq ψ
    (h.toIsMomentMap.contMDiff_momentNormSq.of_le (by simp)) hy hc
  refine ⟨fun v hv ↦ (hcH v).symm ▸
    hessianQuadraticForm_nonneg_of_mem_coordSubmodule h hK hKpos hψ hy hμ hv, ?_⟩
  -- `dψ_y` is a linear isomorphism, so `K_y` has the dimension of the vectors whose coordinates
  -- of positive weight vanish; the Hessian is positive semidefinite there and negative definite on
  -- their complement, which has dimension the Morse index.
  set Lψ : TangentSpace I' y ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective (mvfderiv I' ψ y : TangentSpace I' y →ₗ[ℝ] _)
      (ψ.bijective_mvfderiv hn hy)
  rw [show (mvfderiv I' ψ y : TangentSpace I' y →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =
      (Lψ : TangentSpace I' y →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) from
      LinearMap.ext fun v ↦ (LinearEquiv.ofBijective_apply _ v).symm,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, hidx, morseIndex_def,
    ← sigPos_neg, QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef _
      (isCompl_coordSubmodule {k | ¬0 < α k 1}).symm
      (posDef_restrict_neg_hessianQuadraticForm h hK hψ hrot hy hμ hz0)
      fun w hw ↦ by
        simpa using hessianQuadraticForm_nonneg_of_mem_coordSubmodule h hK hKpos hψ hy hμ hw,
    Submodule.finrank_add_eq_of_isCompl (isCompl_coordSubmodule {k | ¬0 < α k 1})]
  exact Lψ.finrank_eq.symm

/-- **Minimal degeneracy of the norm square of a nonabelian moment map at a central value.** Let a
compact Lie group `G` act smoothly on a finite-dimensional symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with coadjoint-equivariant moment map `μ`, and let `K : 𝔤* → 𝔤` be
symmetric, positive definite and `Ad`-equivariant. Let `x₀` be a critical point of
`f = ‖μ‖² = ⟨μ, K μ⟩` whose value `β = μ x₀` is fixed by the coadjoint action, and suppose that
the critical points of `f` near `x₀` have moment value `β` (on a compact manifold this is automatic:
`exists_minimizingManifold_momentNormSq_of_coadjoint_eq_of_compactSpace`). Then there are a map
`Ψ` from `M` to a Euclidean space and a linear subspace `S` such that `Ψ` is smooth at `x₀` and has
surjective differential at every point near `x₀`, so that near `x₀` the set `Σ = Ψ⁻¹ S` is a
submanifold, with tangent space `(dΨ_y)⁻¹ S` at `y`, and:
* near `x₀`, `f` is bounded below by `f x₀` on `Σ`;
* near `x₀`, the critical points of `f` are exactly the points of `Σ` where `f = f x₀`;
* at every critical point `y` of `f` near `x₀`, the critical Hessian of `f` is positive
  semidefinite on the tangent space `K_y = (dΨ_y)⁻¹ S` of `Σ`, and `dim K_y + ind_y f = dim M`,
  so that `K_y` is a maximal subspace on which the critical Hessian is positive semidefinite
  (`TauCeti.finrank_add_morseIndex_le`, read in a chart).

This is Kirwan's minimal degeneracy near `x₀`, in the form of
`TauCeti.SmoothTwoForm.IsMomentMap.exists_minimizingManifold_norm_apply_sq` for torus actions. -/
theorem exists_minimizingManifold_momentNormSq_of_coadjoint_eq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {x₀ : M} (hx₀ : mvfderiv I' (momentNormSq μ K) x₀ = 0)
    (hβ : ∀ g : G, coadjointRepresentation ℝ I G g (μ x₀) = μ x₀)
    (hloc : ∀ᶠ y in 𝓝 x₀, mvfderiv I' (momentNormSq μ K) y = 0 → μ y = μ x₀) :
    ∃ (m : ℕ) (Ψ : M → EuclideanSpace ℝ (Fin m)) (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Ψ x₀ ∧
      (∀ᶠ y in 𝓝 x₀, Surjective (mvfderiv I' Ψ y)) ∧
      (∀ᶠ x in 𝓝 x₀, Ψ x ∈ S → momentNormSq μ K x₀ ≤ momentNormSq μ K x) ∧
      (∀ᶠ x in 𝓝 x₀, mvfderiv I' (momentNormSq μ K) x = 0 ↔
        Ψ x ∈ S ∧ momentNormSq μ K x = momentNormSq μ K x₀) ∧
      ∀ᶠ y in 𝓝 x₀, mvfderiv I' (momentNormSq μ K) y = 0 →
        (∀ v : TangentSpace I' y, mvfderiv I' Ψ y v ∈ S →
          0 ≤ criticalHessian I' (momentNormSq μ K) y v v) ∧
        finrank ℝ (S.comap (mvfderiv I' Ψ y : TangentSpace I' y →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
          manifoldMorseIndex I' (momentNormSq μ K) y = finrank ℝ E' := by
  -- `K β` is fixed by the adjoint action, and `(K β)_M` vanishes at the critical point `x₀`.
  have hξ (g : G) : adjointRepresentation ℝ I G g (K (μ x₀)) = K (μ x₀) := by
    rw [← hKG, hβ g]
  have hx₀' := (h.toIsMomentMap.mem_criticalPoints_momentNormSq_iff hK
    (hσ.isNondegenerate.nondegenerate_bilinFormAt x₀)).1 (mem_criticalPoints.2 hx₀)
  obtain ⟨n, ψ, α, hx₀ψ, -, hψ, hrot⟩ := h.exists_weightChart_of_adjoint_eq hσ hG hξ hx₀'
  -- `Ψ` is `ψ` read in a Euclidean space through `e`, and `S` corresponds to the vectors whose
  -- coordinates of positive weight vanish.
  set e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  set S := (coordSubmodule {k | ¬0 < α k 1}).comap e.symm.toLinearEquiv.toLinearMap
  have hmem (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      e z ∈ S ↔ z ∈ coordSubmodule {k | ¬0 < α k 1} := by
    simp [S]
  have hsrc : ∀ᶠ y in 𝓝 x₀, y ∈ ψ.source := ψ.open_source.mem_nhds hx₀ψ
  -- The differential of `Ψ = e ∘ ψ` is `e ∘ dψ`.
  have hD : ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace I' y,
      mvfderiv I' (fun x ↦ e (ψ x)) y v = e (mvfderiv I' ψ y v) := by
    filter_upwards [hsrc] with y hy v
    have hcomp := mvfderiv_comp_apply y (g := fun z ↦ e z) e.differentiableAt.mdifferentiableAt
      (ψ.mdifferentiableAt (by simp) hy) v
    rw [TauCeti.mvfderiv_eq_fderiv_apply, e.fderiv] at hcomp
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply ψ y v, NormedSpace.fromTangentSpace_apply]
    exact hcomp
  refine ⟨_, fun x ↦ e (ψ x), S, e.contDiff.contMDiff.contMDiffAt.comp x₀
      (ψ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds hx₀ψ)), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hsrc, hD] with y hy hDy z
    obtain ⟨u, hu⟩ := (ψ.bijective_mvfderiv (by simp) hy).2 (e.symm z)
    exact ⟨u, by rw [hDy, hu, e.apply_symm_apply]⟩
  · filter_upwards [hsrc] with x hx hxS
    exact (le_momentNormSq_and_mvfderiv_eq_zero_iff h hσ hK hKpos hψ hx).1 ((hmem _).1 hxS)
  · filter_upwards [hsrc, hloc] with x hx hlx
    rw [hmem]
    exact (le_momentNormSq_and_mvfderiv_eq_zero_iff h hσ hK hKpos hψ hx).2 hlx
  · filter_upwards [hsrc, hloc, hD] with y hy hly hDy hc
    obtain ⟨h1, h2⟩ := criticalHessian_nonneg_and_finrank_add_manifoldMorseIndex hσ h hK hKpos hψ
      hrot hy hc (hly hc)
    refine ⟨fun v hv ↦ h1 v ((hmem _).1 (hDy v ▸ hv)), ?_⟩
    have hKy : S.comap (mvfderiv I' (fun x ↦ e (ψ x)) y : TangentSpace I' y →ₗ[ℝ] _) =
        (coordSubmodule {k | ¬0 < α k 1}).comap (mvfderiv I' ψ y : TangentSpace I' y →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
      ext v
      simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hDy, hmem]
    rw [hKy]
    exact h2

/-- **Near a central critical value, critical points keep the moment value.** On a compact manifold,
let `x₀` be a critical point of `‖μ‖² = ⟨μ, K μ⟩` whose value `β = μ x₀` is fixed by the coadjoint
action. Then every critical point near `x₀` has moment value `β`. Indeed `ν ↦ ⟨ν - β, K (ν - β)⟩` is
invariant under the coadjoint action, so by Kirwan's finiteness theorem
(`finite_image_mk_orbitRel_criticalPoints_momentNormSq`, in this namespace) it takes finitely many
values on the critical set, and it vanishes exactly at `β`. -/
theorem eventually_apply_eq_of_coadjoint_eq [CompactSpace M] (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {x₀ : M} (hβ : ∀ g : G, coadjointRepresentation ℝ I G g (μ x₀) = μ x₀) :
    ∀ᶠ y in 𝓝 x₀, mvfderiv I' (momentNormSq μ K) y = 0 → μ y = μ x₀ := by
  set β := μ x₀
  set φ : Dual ℝ (GroupLieAlgebra I G) → ℝ := fun ν ↦ (ν - β) (K (ν - β))
  -- `φ` is invariant under the coadjoint action.
  have hφ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)) :
      φ (coadjointRepresentation ℝ I G g ν) = φ ν := by
    have hδ : coadjointRepresentation ℝ I G g ν - β = coadjointRepresentation ℝ I G g (ν - β) := by
      rw [map_sub, hβ g]
    simp only [φ]
    rw [hδ, hKG, coadjointRepresentation_def, Representation.dual_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, Representation.inv_self_apply]
  -- So `φ ∘ μ` takes finitely many values on the critical set.
  have hfin : ((fun y ↦ φ (μ y)) '' criticalPoints I' (momentNormSq μ K)).Finite := by
    refine ((h.finite_image_mk_orbitRel_criticalPoints_momentNormSq hσ.isNondegenerate hG hK hKpos
      hKG).image (Quotient.lift φ fun a b hab ↦ ?_)).subset ?_
    · obtain ⟨g, rfl⟩ := (Representation.orbitRel_apply _).1 hab
      exact hφ g b
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  -- `φ ∘ μ = ‖μ‖² - 2 μ^{K β} + ‖β‖²` is continuous and vanishes at `x₀`.
  have hφμ : (fun y ↦ φ (μ y)) = fun y ↦ momentNormSq μ K y - 2 * μ y (K β) + β (K β) := by
    funext y
    have hs := hK β (μ y)
    simp only [φ, momentNormSq_apply, map_sub, LinearMap.sub_apply]
    linarith
  have hcont : Continuous fun y ↦ φ (μ y) := by
    rw [hφμ]
    exact ((h.toIsMomentMap.contMDiff_momentNormSq.continuous.sub
      (continuous_const.mul (h.toIsMomentMap.contMDiff (K β)).continuous)).add continuous_const)
  have h0 : φ (μ x₀) = 0 := by simp [φ, β]
  -- Near `x₀`, `φ ∘ μ` avoids the finitely many nonzero values it takes on the critical set.
  have hopen : ((fun y ↦ φ (μ y)) '' criticalPoints I' (momentNormSq μ K) \ {0})ᶜ ∈
      𝓝 (φ (μ x₀)) :=
    (hfin.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds (by simp [h0])
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hopen] with y hy hc
  have hφy : φ (μ y) = 0 := by
    by_contra hne
    exact hy ⟨⟨y, mem_criticalPoints.2 hc, rfl⟩, hne⟩
  by_contra hne
  exact (hKpos _ (sub_ne_zero.2 hne)).ne' hφy

/-- **Minimal degeneracy of the norm square of a nonabelian moment map at a central value, on a
compact manifold.** The conclusion of `exists_minimizingManifold_momentNormSq_of_coadjoint_eq`,
in this namespace, without its condition on nearby critical points, which holds on a compact
manifold by `eventually_apply_eq_of_coadjoint_eq`. -/
theorem exists_minimizingManifold_momentNormSq_of_coadjoint_eq_of_compactSpace [CompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {x₀ : M} (hx₀ : mvfderiv I' (momentNormSq μ K) x₀ = 0)
    (hβ : ∀ g : G, coadjointRepresentation ℝ I G g (μ x₀) = μ x₀) :
    ∃ (m : ℕ) (Ψ : M → EuclideanSpace ℝ (Fin m)) (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Ψ x₀ ∧
      (∀ᶠ y in 𝓝 x₀, Surjective (mvfderiv I' Ψ y)) ∧
      (∀ᶠ x in 𝓝 x₀, Ψ x ∈ S → momentNormSq μ K x₀ ≤ momentNormSq μ K x) ∧
      (∀ᶠ x in 𝓝 x₀, mvfderiv I' (momentNormSq μ K) x = 0 ↔
        Ψ x ∈ S ∧ momentNormSq μ K x = momentNormSq μ K x₀) ∧
      ∀ᶠ y in 𝓝 x₀, mvfderiv I' (momentNormSq μ K) y = 0 →
        (∀ v : TangentSpace I' y, mvfderiv I' Ψ y v ∈ S →
          0 ≤ criticalHessian I' (momentNormSq μ K) y v v) ∧
        finrank ℝ (S.comap (mvfderiv I' Ψ y : TangentSpace I' y →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) +
          manifoldMorseIndex I' (momentNormSq μ K) y = finrank ℝ E' :=
  h.exists_minimizingManifold_momentNormSq_of_coadjoint_eq hσ hG hK hKpos hKG hx₀ hβ
    (h.eventually_apply_eq_of_coadjoint_eq hσ hG hK hKpos hKG hβ)

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
