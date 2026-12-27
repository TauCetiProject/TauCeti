/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra.GroupLieAlgebra
import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType
import TauCeti.Geometry.Lie.Subgroup.Weyl.AdjointOrbit
import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
import TauCeti.Geometry.Symplectic.Coadjoint.Height.Length

/-!
# Integral normal vectors in a maximal torus

Let `G` be a compact Lie group with a maximal torus `T`, let `t ⊆ 𝔤 = T_1 G` be the image of the
Lie algebra of `T`, and let `B` be an invariant bilinear form on `𝔤`. Call `ζ ∈ t` a *period vector*
if `exp(2π ζ) = 1`. The period vectors form a lattice in `t`, dual to the weight lattice of `T`.
This file shows that two kinds of subspaces of `t` are cut out by equations `B(q, ζ) = 0` with
period vectors `ζ`, that is, are rational.

* **Root walls** (`TauCeti.IsRootPlane.exists_mulInvariantExp_two_pi_smul_eq_one_and_apply_iff`).
  Let `a ≠ 0` be a real root with a nonzero root plane, and suppose that `B` is nondegenerate on
  `t`. The reflection `s(q) = q - a(q) c` of the root is `Ad_n` for some `n ∈ N(T)`, so it
  preserves the period vectors. These span `t`, so `a(ξ) ≠ 0` for one of them, and
  `ζ = ξ - s(ξ) = a(ξ) c` is again a period vector. Since `B` is invariant under `s`, which negates
  `c`, one has `2 B(q, c) = a(q) B(c, c)`, so `ζ` is a normal vector of the wall `ker a`.
* **Annihilators of subgroups of a stabilizer**
  (`TauCeti.IsRootPlaneDecomposition.exists_finset_forall_apply_eq_zero_iff`). Let `p ∈ t` and let
  `K` be a closed subgroup of the coadjoint stabilizer `G_p` of `B p`, with Lie algebra `𝔨`. The
  space of all `q ∈ t` on which every root vanishing at `p` vanishes, and with `B(q, 𝔨) = 0`, is
  cut out by finitely many period vectors. By the first condition `G_p` fixes `q`. Each `X ∈ 𝔨`
  commutes with `p`, so it is conjugate into `t` by some `l ∈ G_p`, and `B(q, X) = B(q, Ad_l X)`.
  Here `Ad_l X` lies in the Lie algebra of the compact commutative group `T ∩ l K l⁻¹`, which is
  spanned by its period vectors.

For a Hamiltonian `G`-space with moment map `μ` and a point `m` with `μ(m) = B p`, the second
statement for the stabilizer `K = G_m` describes the directions in which the image of `μ` extends
to both sides of `B p` inside the smallest face of a Weyl chamber containing `p`. It is the source
of the rationality of the moment polytope of a nonabelian group.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, § 2 (root reflections and the integral lattice).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping II*, Inventiones
  Mathematicae 77 (1984), 533–546.
-/

public section

noncomputable section

open Module Real TauCeti.Lie
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {T : Subgroup G} [IsMulCommutative T]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {t : Submodule ℝ (GroupLieAlgebra I G)}

/-! ### Root walls -/

section RootWall

variable (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)

include ht

omit [CompactSpace G] in
/-- The exponential turns differences in `t` into quotients: if `x, y ∈ t` have the same exponential
then `exp(x - y) = 1`. -/
private theorem mulInvariantExp_sub_eq_one {x y : GroupLieAlgebra I G} (hx : x ∈ t) (hy : y ∈ t)
    (hxy : mulInvariantExp (I := I) (G := G) x = mulInvariantExp (I := I) (G := G) y) :
    mulInvariantExp (I := I) (G := G) (x - y) = 1 := by
  have hexp (z : GroupLieAlgebra I G) : mulInvariantExp (I := I) (G := G) z =
      lieExp ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).symm z) := by
    rw [lieExp_eq_mulInvariantExp, ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
      LieEquiv.apply_symm_apply]
  rw [ht, mem_map_lieSubalgebraOfSubgroup_iff] at hx hy
  rw [sub_eq_add_neg, hexp, map_add, lieExp_add_of_lie_eq_zero, ← hexp, ← hexp,
    mulInvariantExp_neg, hxy, mul_inv_cancel]
  rw [map_neg, lie_neg, lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hx hy, neg_zero]

variable (hT : IsMaximalTorus T)

include hT

omit [CompactSpace G] in
/-- A nonzero functional on `t` does not vanish on every period vector. -/
private theorem exists_mulInvariantExp_two_pi_smul_eq_one_and_apply_ne_zero {a : Dual ℝ t}
    (ha : a ≠ 0) : ∃ ξ : t,
      mulInvariantExp (I := I) (G := G) ((2 * π) • (ξ : GroupLieAlgebra I G)) = 1 ∧ a ξ ≠ 0 := by
  by_contra! hcon
  refine ha (LinearMap.ext fun q ↦ ?_)
  have hle : t ≤ (LinearMap.ker a).map t.subtype := by
    conv_lhs => rw [← span_setOf_mulInvariantExp_two_pi_smul_eq_one hT.isTorus.isCompact ht]
    exact Submodule.span_le.2 fun ζ hζ ↦ ⟨⟨ζ, hζ.1⟩, hcon ⟨ζ, hζ.1⟩ hζ.2, rfl⟩
  obtain ⟨q', hq', hqq'⟩ := hle q.property
  exact Subtype.ext hqq' ▸ hq'

/-- **The reflection of a root is an adjoint transformation of `t`.** For a nonzero root plane with
nonzero root `a` there are `c ∈ t` with `a(c) = 2` and `n ∈ G` with `Ad_n q = q - a(q) c` for all
`q ∈ t`. -/
private theorem IsRootPlane.exists_forall_tangentAd_eq_sub_smul {a : Dual ℝ t}
    {V : Submodule ℝ (GroupLieAlgebra I G)} {K : End ℝ V} (h : IsRootPlane B t a V K)
    (ha : a ≠ 0) (hV : V ≠ ⊥) :
    ∃ c : t, a c = 2 ∧ ∃ n : G, ∀ q : t,
      tangentAd (I := I) n (q : GroupLieAlgebra I G) = q - a q • (c : GroupLieAlgebra I G) := by
  -- The root plane is one for a positive definite invariant form.
  obtain ⟨B₀, hB₀, hB₀s, hB₀p, -⟩ :=
    exists_bilinForm_isInvariantForm_adjointRepresentation (I := I) (G := G)
  have hB₀i := lieInvariant_of_isInvariantForm_adjointRepresentation hB₀
  obtain ⟨c, hc, -, w, hw⟩ :=
    (h.of_lieInvariant ha hB₀i).exists_forall_weylOrbitPoint_eq_reflection ht hT hB₀s
      (B₀.posDef_toQuadraticMap_iff.2 hB₀p) hB₀i ha hV
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  refine ⟨c, hc, n, fun q ↦ ?_⟩
  have := congrArg Subtype.val (hw (equivLieSubalgebraOfSubgroup ht q))
  rw [coe_weylOrbitPoint, Subgroup.coe_weylAdjointRepresentation_mk_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, coe_equivLieSubalgebraOfSubgroup,
    LieEquiv.apply_symm_apply, weylOrbitPoint_one, LinearEquiv.symm_apply_apply,
    Module.reflection_apply] at this
  simpa using this

/-- **The wall of a root has an integral normal vector.** Let `T` be a maximal torus of a compact
Lie group, `t ⊆ 𝔤` the image of its Lie algebra, and `B` an `Ad`-invariant form that is
nondegenerate on `t`. For a nonzero root plane with nonzero root `a` there is `ν ∈ t` with
`exp(2π ν) = 1` such that `B(q, ν) = 0` exactly when `a(q) = 0`, for `q ∈ t`. -/
theorem IsRootPlane.exists_mulInvariantExp_two_pi_smul_eq_one_and_apply_iff
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : (B.restrict t).SeparatingLeft) {a : Dual ℝ t}
    {V : Submodule ℝ (GroupLieAlgebra I G)} {K : End ℝ V} (h : IsRootPlane B t a V K)
    (ha : a ≠ 0) (hV : V ≠ ⊥) :
    ∃ ν ∈ t, mulInvariantExp (I := I) (G := G) ((2 * π) • ν) = 1 ∧
      ∀ q : t, B q ν = 0 ↔ a q = 0 := by
  obtain ⟨c, hc, n, hn⟩ := h.exists_forall_tangentAd_eq_sub_smul ht hT ha hV
  obtain ⟨ξ, hξ, haξ⟩ := exists_mulInvariantExp_two_pi_smul_eq_one_and_apply_ne_zero ht hT ha
  -- Invariance under the reflection, which negates `c`, evaluates `B` against `c`.
  have hB' (x y : GroupLieAlgebra I G) :
      B (tangentAd (I := I) n x) (tangentAd (I := I) n y) = B x y := by
    simpa using hB.apply n x y
  have hqc (q : t) : 2 * B q c = a q * B c c := by
    have := hB' q c
    rw [hn, hn, hc] at this
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
    linarith
  have hcq (q : t) : 2 * B c q = a q * B c c := by
    have := hB' c q
    rw [hn, hn, hc] at this
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
    linarith
  have hcc : B c c ≠ 0 := fun hcc ↦ by
    have hc0 : c = 0 := hsep c fun q ↦ by simpa [hcc] using hcq q
    simp [hc0] at hc
  -- The difference of `ξ` and its image under the reflection is the normal vector `a ξ • c`.
  have hν : a ξ • (c : GroupLieAlgebra I G) = ξ - tangentAd (I := I) n ξ := by
    rw [hn, sub_sub_cancel]
  refine ⟨a ξ • c, t.smul_mem _ c.property, ?_, fun q ↦ ?_⟩
  · have hmem : tangentAd (I := I) n (ξ : GroupLieAlgebra I G) ∈ t :=
      hn ξ ▸ t.sub_mem ξ.property (t.smul_mem _ c.property)
    rw [hν, smul_sub]
    refine mulInvariantExp_sub_eq_one ht (t.smul_mem _ ξ.property) (t.smul_mem _ hmem) ?_
    rw [← map_smul, ← conj_mulInvariantExp, hξ, mul_one, mul_inv_cancel]
  · have := hqc q
    rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right haξ]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simpa [h0] using this⟩
    simpa [h0, hcc] using this

end RootWall

/-! ### Annihilators of subgroups of a stabilizer -/

namespace IsRootPlaneDecomposition

variable [ConnectedSpace G] {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, F i ≠ ⊥)

include hD ht hT hB hsep hF

/-- Let `K` be a closed subgroup of the coadjoint stabilizer of `B p`, and `X` in its Lie algebra.
Suppose that `q ∈ t` lies on every root wall containing `p`, and that `B(q, ζ) = 0` for every period
vector `ζ ∈ t` that is `B`-orthogonal to all `q'` on these walls with `B(q', 𝔨) = 0`. Then
`B(q, X) = 0`. -/
private theorem apply_eq_zero_of_forall_period {p q : t} {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hKp : K ≤ (coadjointRepresentation ℝ I G).stabilizer (B p))
    (hq : ∀ i, α i p = 0 → α i q = 0)
    (hqζ : ∀ ζ ∈ t, mulInvariantExp (I := I) (G := G) ((2 * π) • ζ) = 1 →
      (∀ q' : t, (∀ i, α i p = 0 → α i q' = 0) →
        (∀ X ∈ lieSubalgebraOfSubgroup (I := I) K,
          B q' (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X) = 0) → B q' ζ = 0) → B q ζ = 0)
    {X : LeftInvariantDerivation I G} (hX : X ∈ lieSubalgebraOfSubgroup (I := I) K) :
    B q (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint X) = 0 := by
  set e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- `X` commutes with `p`, so it is conjugate into `𝔱` by some `l` fixing `p`.
  have hstab : (coadjointRepresentation ℝ I G).stabilizer (B p) =
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (e.symm p) := by
    rw [stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep,
      stabilizer_adjointRepresentation_eq_stabilizer_continuousAdjointRepresentation]
  have hpX : ⁅e.symm p, X⁆ = 0 := by
    have := lieSubalgebraOfSubgroup_mono (I := I) (hKp.trans hstab.le) hX
    rw [lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation,
      mem_lieAnnihilator] at this
    rw [← lie_skew, this, neg_zero]
  obtain ⟨l, hl, hlX⟩ := hT.exists_mem_stabilizer_Ad_mem_lieSubalgebraOfSubgroup
    (mem_map_lieSubalgebraOfSubgroup_iff.1 (ht ▸ p.property)) hpX
  -- `l` also fixes every `q'` on the walls through `p`.
  have hfix (q' : t) (hq' : ∀ i, α i p = 0 → α i q' = 0) (Z : LeftInvariantDerivation I G) :
      B q' (e (Ad (I := I) l Z)) = B q' (e Z) := by
    have hlq := (hD.stabilizer_coadjointRepresentation_apply_le_iff hB hsep hF p q').2 hq'
      (hstab ▸ hl)
    rw [stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep,
      Representation.mem_stabilizer] at hlq
    have := hB.apply l q' (e Z)
    rwa [hlq, adjointRepresentation_apply, ← tangentAd_apply,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_Ad] at this
  -- `Ad_l X` lies in the Lie algebra of the compact commutative group `T ∩ l K l⁻¹`.
  set K' := T ⊓ K.map (MulAut.conj l).toMonoidHom
  have hK'c : IsClosed ((K.map (MulAut.conj l).toMonoidHom : Subgroup G) : Set G) :=
    hK.isCompact.image (IsTopologicalGroup.continuous_conj l) |>.isClosed
  have hK' : lieSubalgebraOfSubgroup (I := I) K' = lieSubalgebraOfSubgroup (I := I) T ⊓
      (lieSubalgebraOfSubgroup (I := I) K).map (Ad (I := I) l : _ →ₗ⁅ℝ⁆ _) := by
    rw [lieSubalgebraOfSubgroup_inf hT.isTorus.isClosed hK'c, lieSubalgebraOfSubgroup_map_conj]
  have : IsMulCommutative K' := ⟨⟨fun x y ↦ Subtype.ext <|
    congrArg (Subtype.val : T → G) <|
      IsMulCommutative.is_comm.comm ⟨x, x.property.1⟩ ⟨y, y.property.1⟩⟩⟩
  have hXK' : e (Ad (I := I) l X) ∈ (lieSubalgebraOfSubgroup (I := I) K').toSubmodule.map
      e.toLinearEquiv.toLinearMap :=
    Submodule.mem_map_of_mem (hK' ▸ ⟨hlX, X, hX, rfl⟩)
  rw [← hfix q hq, ← LinearMap.mem_ker]
  rw [← span_setOf_mulInvariantExp_two_pi_smul_eq_one
    ((hT.isTorus.isClosed.inter hK'c).isCompact) rfl] at hXK'
  refine Submodule.span_le.2 ?_ hXK'
  rintro _ ⟨⟨Y, hY, rfl⟩, hζ1⟩
  rw [LieSubalgebra.coe_toSubmodule, hK'] at hY
  obtain ⟨hYT, Z, hZ, rfl⟩ := hY
  exact hqζ _ (ht ▸ Submodule.mem_map_of_mem hYT) hζ1 fun q' hq' hq'K ↦
    (hfix q' hq' Z).trans (hq'K Z hZ)

/-- **The annihilator of a subgroup of a stabilizer is rational.** Let `T` be a maximal torus of a
compact connected Lie group, `B` a nondegenerate `Ad`-invariant form with a decomposition of `𝔤`
into `t` and nonzero root planes with nonzero roots, `p ∈ t`, and `K` a closed subgroup of the
coadjoint stabilizer of `B p`, with Lie algebra `𝔨`. Then there are finitely many `ζ ∈ t` with
`exp(2π ζ) = 1` such that `q ∈ t` satisfies `B(q, ζ) = 0` for all of them exactly when every root
vanishing at `p` vanishes at `q` and `B(q, 𝔨) = 0`. -/
theorem exists_finset_forall_apply_eq_zero_iff (hα : ∀ i, α i ≠ 0) (p : t) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hKp : K ≤ (coadjointRepresentation ℝ I G).stabilizer (B p)) :
    ∃ N : Finset (GroupLieAlgebra I G),
      (∀ ζ ∈ N, ζ ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • ζ) = 1) ∧
      ∀ q : t, (∀ ζ ∈ N, B q ζ = 0) ↔ (∀ i, α i p = 0 → α i q = 0) ∧
        ∀ X ∈ lieSubalgebraOfSubgroup (I := I) K,
          B q (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X) = 0 := by
  set D : Set t := {q | (∀ i, α i p = 0 → α i q = 0) ∧
    ∀ X ∈ lieSubalgebraOfSubgroup (I := I) K,
      B q (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint X) = 0}
  -- A finite set spanning the same space as all period vectors orthogonal to `D`.
  set S : Set (GroupLieAlgebra I G) := {ζ | (ζ ∈ t ∧
    mulInvariantExp (I := I) (G := G) ((2 * π) • ζ) = 1) ∧ ∀ q ∈ D, B q ζ = 0}
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨N, hNS, hN⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span ℝ S))
  refine ⟨N, fun ζ hζ ↦ (hNS hζ).1, fun q ↦ ⟨fun hq ↦ ?_, fun hq ζ hζ ↦ (hNS hζ).2 q hq⟩⟩
  have hqS (ζ : GroupLieAlgebra I G) (hζ : ζ ∈ S) : B q ζ = 0 := by
    have hle : Submodule.span ℝ S ≤ LinearMap.ker (B q) := hN ▸ Submodule.span_le.2 hq
    exact hle (Submodule.subset_span hζ)
  have hroot (i : ι) (hi : α i p = 0) : α i q = 0 := by
    obtain ⟨ν, hνt, hν, hνα⟩ :=
      (hD.isRootPlane i).exists_mulInvariantExp_two_pi_smul_eq_one_and_apply_iff ht hT hB
        (hD.separatingLeft_restrict
          (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hα) (hα i) (hF i)
    exact (hνα q).1 (hqS ν ⟨⟨hνt, hν⟩, fun q' hq' ↦ (hνα q').2 (hq'.1 i hi)⟩)
  exact ⟨hroot, fun X hX ↦ hD.apply_eq_zero_of_forall_period ht hT hB hsep hF hK hKp hroot
    (fun ζ hζt hζ hζD ↦ hqS ζ ⟨⟨hζt, hζ⟩, fun q' hq' ↦ hζD q' hq'.1 hq'.2⟩) hX⟩

end IsRootPlaneDecomposition

end TauCeti
