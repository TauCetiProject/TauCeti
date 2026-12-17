/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.RepresentationTheory.OrbitSpace
import TauCeti.Algebra.Lie.Coadjoint
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Subgroup.Torus.Stabilizer
import TauCeti.RepresentationTheory.ReflectingHyperplane.FundamentalDomain

/-!
# Adjoint stabilizers of torus elements and their root planes

Let `G` be a Lie group with Lie algebra `𝔤` of left-invariant derivations, `B` a separating
invariant form on `𝔤`, and let `𝔤 = t ⊕ E₁ ⊕ ⋯ ⊕ E_r` be a decomposition into an abelian subspace
`t` and root planes `E_i` with roots `α_i ∈ t*` (`TauCeti.IsRootPlaneDecomposition B t α E J`).
For a symmetric positive definite invariant form `B`, as on the Lie algebra of a compact Lie
group, the root planes of a maximal abelian subspace `t` form such a decomposition
(`TauCeti.exists_isRootPlaneDecomposition_of_forall_lt`, `TauCeti.exists_isRootPlaneDecomposition`).
For a maximal torus `T` with Lie algebra `t = Lie(T)` and an invariant inner product,
`TauCeti.Lie.IsMaximalTorus.exists_isInternal_isRootPlane` writes `𝔤` as the internal direct sum
of `t` and two-dimensional root planes with nonzero roots. This file determines the adjoint
stabilizer `Z_G(X) = {g | Ad_g X = X}` of `X ∈ t` from the roots that vanish at `X`.

* **Its Lie algebra.** The Lie algebra of `Z_G(X)` is the centralizer of `X`
  (`TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation`), which is `t`
  together with the root planes whose roots vanish at `X`:

  `Lie Z_G(X) = t ⊕ ⨁ {E_i | α_i(X) = 0}`

  (`toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation`). A nonzero
  vector of a root plane lies in it exactly when its root vanishes at `X`
  (`IsRootPlane.mem_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff`), and
  the codimension of `Lie Z_G(X)` in `𝔤` is the total dimension
  `dim (𝔤 ⧸ Lie Z_G(X)) = ∑ {dim E_i | α_i(X) ≠ 0}` of the remaining planes, which is the
  dimension of the orbit `G/Z_G(X)` once that is identified as a manifold
  (`finrank_quotient_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation`).
* **Comparing stabilizers.** When every plane is nonzero, `Lie Z_G(X) ≤ Lie Z_G(Y)` exactly when
  every root vanishing at `X` vanishes at `Y`
  (`lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_le_iff`). For a compact
  connected group the stabilizers are connected and closed, so they are determined by their Lie
  algebras, and the same holds for the stabilizers themselves:

  `Z_G(X) ≤ Z_G(Y) ↔ ∀ i, α_i(X) = 0 → α_i(Y) = 0`

  (`stabilizer_continuousAdjointRepresentation_le_iff`). Thus the stabilizer `Z_G(X)` itself, not
  just its conjugacy class, is determined by the set of roots vanishing at `X`, the pattern of root
  hyperplanes through `X` (`stabilizer_continuousAdjointRepresentation_eq_stabilizer_iff`).
  Since the roots not vanishing at `X` do not vanish near `X`, every `Y ∈ t` close enough to `X`
  has `Z_G(Y) ≤ Z_G(X)` (`eventually_stabilizer_continuousAdjointRepresentation_le`).
  Conjugate stabilizers can have different patterns: in `SU(3)`, an element where only `α₁`
  vanishes and one where only `α₂` vanishes have conjugate stabilizers. So stabilizer types, the
  conjugacy classes of stabilizers, correspond to vanishing patterns only up to the Weyl group. On
  a closed Weyl chamber these patterns are its faces; that comparison needs the Weyl group and is
  made in `TauCeti.Geometry.Lie.Subgroup.Weyl.StabilizerType`.
* **Regular elements.** If the roots are nonzero, `Lie Z_G(X) = t` exactly when no root vanishes
  at `X` (`toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_eq_iff`),
  and for a torus `T`, such as a maximal torus, of a compact connected group with `t = Lie(T)`,
  `Z_G(X) = T` exactly when `X` is regular (`stabilizer_continuousAdjointRepresentation_eq_iff`).
  The same holds for a decomposition of the tangent Lie algebra `GroupLieAlgebra I G` over the image
  of `Lie(T)` (`stabilizer_adjointRepresentation_eq_iff`), and then, for an `Ad`-invariant
  separating form `B`, the coadjoint stabilizer of the covector `B X` is `T` exactly when `X` is
  regular (`stabilizer_coadjointRepresentation_apply_eq_iff`). More generally the stabilizers of
  `X, Y ∈ t` in the tangent Lie algebra, and those of the covectors `B X` and `B Y`, compare by the
  roots vanishing at `X` and `Y` (`stabilizer_adjointRepresentation_le_iff`,
  `stabilizer_coadjointRepresentation_apply_le_iff`). For a maximal torus, if the
  covectors `B p` and `B q` of `p, q ∈ t` lie in one coadjoint orbit and `q` is regular, then so is
  `p`, since the stabilizer of `B p` contains `T` and is conjugate to `T`
  (`apply_ne_zero_of_orbitRel_coadjointRepresentation`).
* **Covectors vanishing on the root planes.** When no root vanishes, every covector vanishing on
  the sum of the root planes is a covector `B p` with `p ∈ t`, so `T` fixes it
  (`le_stabilizer_coadjointRepresentation_of_mem_dualAnnihilator`).

Connectedness of `G` is needed for the group statements: in `O(2)`, with `T = SO(2)` and no roots,
the stabilizer of `0` is all of `O(2)`, not `T`.

Unqualified names above and below are in the namespace `TauCeti.IsRootPlaneDecomposition`; names
starting with `IsRootPlane.` are in the namespace `TauCeti`.

## Main results

* `toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation`: the Lie
  algebra of `Z_G(X)` is `t` plus the root planes with `α_i(X) = 0`.
* `finrank_quotient_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation`: the
  codimension of the Lie algebra of `Z_G(X)` in `𝔤`.
* `lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_le_iff`,
  `stabilizer_continuousAdjointRepresentation_le_iff`,
  `stabilizer_continuousAdjointRepresentation_eq_stabilizer_iff`: the stabilizers of `X, Y ∈ t`
  are compared by the roots vanishing at `X` and `Y`.
* `eventually_stabilizer_continuousAdjointRepresentation_le`: stabilizers of points of `t` near
  `X` lie in `Z_G(X)`.
* `stabilizer_continuousAdjointRepresentation_eq_iff`, `stabilizer_adjointRepresentation_eq_iff`:
  the stabilizer of `X` is the torus exactly when `X` is regular.
* `stabilizer_coadjointRepresentation_apply_eq_iff`: the coadjoint stabilizer of `B X` is the torus
  exactly when `X` is regular.
* `mem_lieSubalgebraOfSubgroup_of_lie_eq_zero`: a derivation commuting with a regular element
  belongs to the Lie algebra of any subgroup whose tangent Lie algebra contains `t`.
* `isMaximalTorus_of_forall_apply_ne_zero`: a torus whose Lie algebra contains `t` is maximal
  if `t` contains a regular element. The ambient group may be disconnected or noncompact.
* `stabilizer_adjointRepresentation_le_iff`, `stabilizer_coadjointRepresentation_apply_le_iff`: the
  same comparison of stabilizers by vanishing roots in the tangent Lie algebra and for the
  covectors `B X`.
* `apply_ne_zero_of_orbitRel_coadjointRepresentation`: for a maximal torus, regularity is constant
  on the points of `t` whose covectors lie in one coadjoint orbit.
* `le_stabilizer_coadjointRepresentation_of_mem_dualAnnihilator`: the torus fixes the covectors
  vanishing on the root planes.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, § 2.
* M. M. Alexandrino and R. G. Bettiol, *Lie Groups and Geometric Aspects of Isometric Actions*,
  Springer, 2015, Lemma 4.26 and Theorem 4.31.
-/

public section

noncomputable section

open Module (Dual finrank)
open scoped ContDiff Manifold

namespace TauCeti

open Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {t : Submodule ℝ (LeftInvariantDerivation I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### A single root plane -/

namespace IsRootPlane

variable {α : Dual ℝ t} {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}

/-- **Root planes in the Lie algebra of the stabilizer.** A vector `v` of a root plane `E` with
root `α` lies in the Lie algebra of the adjoint stabilizer of `X ∈ t` exactly when `α(X) = 0` or
`v = 0`. -/
theorem mem_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff
    (h : IsRootPlane B t α V J) (X : t) (v : V) :
    (v : LeftInvariantDerivation I G) ∈ lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G)) ↔ α X = 0 ∨ v = 0 := by
  rw [lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation, mem_lieAnnihilator,
    ← lie_skew, neg_eq_zero, h.lie_eq_zero_iff]

/-- A nonzero root plane `E` with root `α` lies in the Lie algebra of the adjoint stabilizer of
`X ∈ t` exactly when `α(X) = 0`. -/
theorem le_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff
    (h : IsRootPlane B t α V J) (X : t) (hV : V ≠ ⊥) :
    V ≤ (lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G))).toSubmodule ↔ α X = 0 := by
  refine ⟨fun hle ↦ ?_, fun hα v hv ↦ ?_⟩
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hmem := h.mem_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff X
      ⟨v, hv⟩
    exact (hmem.1 (hle hv)).resolve_right (by simpa using hv0)
  · exact (h.mem_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff X
      ⟨v, hv⟩).2 (Or.inl hα)

end IsRootPlane

namespace IsRootPlaneDecomposition

section Maximality

variable {ι : Type*} {T : Subgroup G} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {V : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (V i)}

/-- **A derivation commuting with a regular element belongs to the subgroup Lie algebra.**
Suppose the tangent Lie algebra of `T` contains `t`. If the image `X` of `D` lies in `t` and no
root of a nonzero plane vanishes there, every derivation commuting with `D` lies in `Lie(T)`. -/
theorem mem_lieSubalgebraOfSubgroup_of_lie_eq_zero (hD : IsRootPlaneDecomposition B t α V J)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, V i ≠ ⊥ → α i X ≠ 0) {D : LeftInvariantDerivation I G}
    (hDX : leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint D = X)
    {Y : LeftInvariantDerivation I G} (hY : ⁅D, Y⁆ = 0) :
    Y ∈ lieSubalgebraOfSubgroup (I := I) T := by
  have hYt := hD.mem_of_lie_eq_zero hX (q := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint Y)
    (by rw [← hDX, ← LieEquiv.map_lie, hY, map_zero])
  obtain ⟨Z, hZ, hZY⟩ := Submodule.mem_map.mp (ht hYt)
  rw [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv] at hZY
  rwa [← (LieEquiv.injective _) hZY]

/-- **A torus containing a regular element of a root-plane decomposition is maximal.**
Suppose `t` lies in the tangent Lie algebra of a torus `T`, and no root of a nonzero plane
vanishes at `X ∈ t`. Every torus containing `T` has Lie algebra centralizing `X`, hence contained
in `t`. This requires no compactness or connectedness of the ambient group. -/
theorem isMaximalTorus_of_forall_apply_ne_zero
    (hD : IsRootPlaneDecomposition B t α V J) (hT : IsTorus T)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, V i ≠ ⊥ → α i X ≠ 0) : IsMaximalTorus T := by
  refine isMaximalTorus_iff.mpr ⟨hT, ?_⟩
  intro S hS hle
  have := hS.isMulCommutative
  refine le_of_lieSubalgebraOfSubgroup_le (I := I) hS.isClosed hS.isConnected.isPreconnected
    hT.isClosed ?_
  intro Y hY
  obtain ⟨D, hDmem, hDX⟩ := Submodule.mem_map.mp (ht X.property)
  rw [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv] at hDX
  exact hD.mem_lieSubalgebraOfSubgroup_of_lie_eq_zero ht hX hDX
    (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup (lieSubalgebraOfSubgroup_mono hle hDmem) hY)

end Maximality

variable {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {V : ι → Submodule ℝ (LeftInvariantDerivation I G)} {J : (i : ι) → Module.End ℝ (V i)}

/-! ### The Lie algebra of the stabilizer -/

omit [Finite ι] in
/-- **The Lie algebra of the adjoint stabilizer of a torus element.** For a separating invariant
form and `X ∈ t`, the Lie algebra of `Z_G(X) = {g | Ad_g X = X}` is `t` together with the root
planes whose roots vanish at `X`. -/
theorem toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation [Fintype ι]
    (hD : IsRootPlaneDecomposition B t α V J) (hB : B.lieInvariant (LeftInvariantDerivation I G))
    (hsep : B.SeparatingLeft) (X : t) :
    (lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G))).toSubmodule =
      t ⊔ ⨆ i ∈ ({i | α i X = 0} : Finset ι), V i := by
  rw [lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation,
    ← lieAnnihilator_bilinForm_apply_eq_of_lieInvariant hB hsep, hD.lieAnnihilator_eq hB hsep X]

omit [Finite ι] in
/-- **The codimension of the Lie algebra of the stabilizer of a torus element.** For a separating
invariant form and `X ∈ t`, the quotient of `𝔤` by the Lie algebra of `Z_G(X)` has dimension
`∑ {dim E_i | α_i(X) ≠ 0}`. This is the dimension of the orbit `G/Z_G(X)` once that is identified
as a manifold, which is not done here. -/
theorem finrank_quotient_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation
    [Fintype ι] (hD : IsRootPlaneDecomposition B t α V J)
    (hB : B.lieInvariant (LeftInvariantDerivation I G)) (hsep : B.SeparatingLeft) (X : t) :
    finrank ℝ (LeftInvariantDerivation I G ⧸ (lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G))).toSubmodule) =
      ∑ i with α i X ≠ 0, finrank ℝ (V i) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation,
    ← lieAnnihilator_bilinForm_apply_eq_of_lieInvariant hB hsep,
    hD.finrank_quotient_lieAnnihilator hB hsep X]

/-! ### Comparing stabilizers -/

/-- **Comparing stabilizers in the Lie algebra.** For a separating invariant form whose root planes
are nonzero and `X, Y ∈ t`, the Lie algebra of `Z_G(X)` lies in that of `Z_G(Y)` exactly when
every root vanishing at `X` vanishes at `Y`. -/
theorem lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_le_iff
    (hD : IsRootPlaneDecomposition B t α V J)
    (hB : B.lieInvariant (LeftInvariantDerivation I G)) (hsep : B.SeparatingLeft)
    (hV : ∀ i, V i ≠ ⊥) (X Y : t) :
    lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G)) ≤
      lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (Y : LeftInvariantDerivation I G)) ↔
      ∀ i, α i X = 0 → α i Y = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    hD.toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation hB hsep X]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · refine (IsRootPlane.le_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff
      (hD.isRootPlane i) Y (hV i)).1 (le_trans ?_ h)
    exact le_sup_of_le_right (le_iSup₂_of_le i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
      le_rfl)
  · rw [hD.toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation hB hsep Y]
    refine sup_le_sup_left (iSup₂_le fun i hi ↦ ?_) t
    exact le_iSup₂_of_le i (Finset.mem_filter.2 ⟨Finset.mem_univ i,
      h i (Finset.mem_filter.1 hi).2⟩) le_rfl

section Compact

variable [CompactSpace G] [ConnectedSpace G]

/-- **Comparing the stabilizers of a compact connected group.** For a separating invariant form
whose root planes are nonzero and `X, Y ∈ t`, the adjoint stabilizer `Z_G(X)` lies in `Z_G(Y)`
exactly when every root vanishing at `X` vanishes at `Y`. The stabilizers are closed and connected,
so each is determined by its Lie algebra. -/
theorem stabilizer_continuousAdjointRepresentation_le_iff
    (hD : IsRootPlaneDecomposition B t α V J)
    (hB : B.lieInvariant (LeftInvariantDerivation I G)) (hsep : B.SeparatingLeft)
    (hV : ∀ i, V i ≠ ⊥) (X Y : t) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (X : LeftInvariantDerivation I G) ≤
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (Y : LeftInvariantDerivation I G) ↔
      ∀ i, α i X = 0 → α i Y = 0 := by
  rw [← hD.lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_le_iff hB hsep hV]
  exact ⟨lieSubalgebraOfSubgroup_mono, le_of_lieSubalgebraOfSubgroup_le
    (isClosed_stabilizer_continuousAdjointRepresentation _)
    (isConnected_stabilizer_continuousAdjointRepresentation _).isPreconnected
    (isClosed_stabilizer_continuousAdjointRepresentation _)⟩

/-- **Equal adjoint stabilizers have equal root vanishing patterns.** For a compact connected
group, a separating invariant form whose root planes are nonzero and `X, Y ∈ t`, the adjoint
stabilizers of `X` and `Y` agree exactly when the same roots vanish at `X` and at `Y`. This is
equality of the stabilizers, not of their conjugacy classes: stabilizer types correspond to
vanishing patterns only up to the Weyl group. -/
theorem stabilizer_continuousAdjointRepresentation_eq_stabilizer_iff
    (hD : IsRootPlaneDecomposition B t α V J)
    (hB : B.lieInvariant (LeftInvariantDerivation I G)) (hsep : B.SeparatingLeft)
    (hV : ∀ i, V i ≠ ⊥) (X Y : t) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (X : LeftInvariantDerivation I G) =
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (Y : LeftInvariantDerivation I G) ↔
      ∀ i, α i X = 0 ↔ α i Y = 0 := by
  rw [le_antisymm_iff, hD.stabilizer_continuousAdjointRepresentation_le_iff hB hsep hV,
    hD.stabilizer_continuousAdjointRepresentation_le_iff hB hsep hV]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

open Filter Topology in
/-- **Stabilizers near a point of `t` are smaller.** For a compact connected Lie group, a
separating invariant form, and a decomposition of `𝔤` over `t` into nonzero root planes, every
`Y ∈ t` close enough to `X ∈ t` has adjoint stabilizer `Z_G(Y) ≤ Z_G(X)`: the finitely many roots
not vanishing at `X` do not vanish near `X`. -/
theorem eventually_stabilizer_continuousAdjointRepresentation_le
    (hD : IsRootPlaneDecomposition B t α V J) (hB : B.lieInvariant (LeftInvariantDerivation I G))
    (hsep : B.SeparatingLeft) (hV : ∀ i, V i ≠ ⊥) (X : t) :
    ∀ᶠ Y : t in 𝓝 X,
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (Y : LeftInvariantDerivation I G) ≤
        (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  simp_rw [hD.stabilizer_continuousAdjointRepresentation_le_iff hB hsep hV]
  refine eventually_all.2 fun i ↦ ?_
  rcases eq_or_ne (α i X) 0 with hi | hi
  · exact Eventually.of_forall fun _ _ ↦ hi
  · -- `α_i` is continuous, so it does not vanish near `X`.
    filter_upwards [(LinearMap.continuous_of_finiteDimensional (α i)).continuousAt.eventually_ne
      hi] with Y hY hY0
    exact absurd hY0 hY

end Compact

/-! ### Regular elements -/

/-- **The stabilizer of a regular element.** For a separating invariant form whose roots and root
planes are nonzero and `X ∈ t`, the Lie algebra of `Z_G(X)` is `t` exactly when no root vanishes
at `X`. -/
theorem toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_eq_iff
    (hD : IsRootPlaneDecomposition B t α V J) (hB : B.lieInvariant (LeftInvariantDerivation I G))
    (hsep : B.SeparatingLeft) (hα : ∀ i, α i ≠ 0) (hV : ∀ i, V i ≠ ⊥) (X : t) :
    (lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G))).toSubmodule = t ↔ ∀ i, α i X ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h i hi ↦ hα i ?_, fun h ↦ ?_⟩
  · -- A nonzero vector of `E_i` would lie in the abelian subspace `t`, so `α_i` would vanish.
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hV i)
    have hle :=
      (IsRootPlane.le_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff
        (hD.isRootPlane i) X (hV i)).2 hi
    have hvt : v ∈ t := h ▸ hle hv
    ext H
    refine (((hD.isRootPlane i).lie_eq_zero_iff H ⟨v, hv⟩).1
      (hD.lie_eq_zero H.property hvt)).resolve_right ?_
    simpa using hv0
  · rw [hD.toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation hB hsep X]
    simp [h]

/-- **The stabilizer of a regular element is the torus.** Let `T` be a torus of a compact connected
Lie group, for instance a maximal torus, and decompose the Lie algebra into `t = Lie(T)` and
nonzero root planes with nonzero roots, for a separating invariant form. Then `X ∈ t` has adjoint
stabilizer `Z_G(X) = T` exactly when no root vanishes at `X`. -/
theorem stabilizer_continuousAdjointRepresentation_eq_iff [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} (hT : IsTorus T) (ht : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule = t)
    (hD : IsRootPlaneDecomposition B t α V J) (hB : B.lieInvariant (LeftInvariantDerivation I G))
    (hsep : B.SeparatingLeft) (hα : ∀ i, α i ≠ 0) (hV : ∀ i, V i ≠ ⊥) (X : t) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (X : LeftInvariantDerivation I G) = T ↔ ∀ i, α i X ≠ 0 := by
  subst ht
  have := hT.isMulCommutative
  have hTc : IsClosed (T : Set G) := hT.isCompact.isClosed
  rw [← hD.toSubmodule_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_eq_iff
    hB hsep hα hV, LieSubalgebra.toSubmodule_inj]
  refine ⟨fun h ↦ by rw [h], fun h ↦ le_antisymm ?_
    (le_stabilizer_continuousAdjointRepresentation X.property)⟩
  exact le_of_lieSubalgebraOfSubgroup_le (isClosed_stabilizer_continuousAdjointRepresentation _)
    (isConnected_stabilizer_continuousAdjointRepresentation _).isPreconnected hTc h.le

omit [T2Space G] [Finite ι] in
/-- Pull a decomposition of the tangent Lie algebra `GroupLieAlgebra I G` for a separating form
`B` back along evaluation at the identity: the pulled-back form on the left-invariant derivations
is separating, and the pulled-back subspaces decompose for it with the same roots. -/
private theorem comap_leftInvariantDerivation
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {t : Submodule ℝ (GroupLieAlgebra I G)}
    {α : ι → Dual ℝ t} {V : ι → Submodule ℝ (GroupLieAlgebra I G)}
    {J : (i : ι) → Module.End ℝ (V i)} (hD : IsRootPlaneDecomposition B t α V J)
    (hsep : B.SeparatingLeft) :
    let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint
    IsRootPlaneDecomposition (B.compl₁₂ e.toLinearMap e.toLinearMap)
        (t.map e.symm.toLinearEquiv.toLinearMap)
        (fun i ↦ α i ∘ₗ (e.symm.toLinearEquiv.submoduleMap t).symm.toLinearMap)
        (fun i ↦ (V i).map e.symm.toLinearEquiv.toLinearMap)
        (fun i ↦ (e.symm.toLinearEquiv.submoduleMap (V i)).conj (J i)) ∧
      (B.compl₁₂ e.toLinearMap e.toLinearMap).SeparatingLeft := by
  intro e
  refine ⟨hD.map e.symm fun x y ↦ by simp, fun x hx ↦ e.injective ?_⟩
  rw [map_zero]
  exact hsep _ fun y ↦ by simpa using hx (e.symm y)

/-- **The stabilizer of a regular element of the tangent Lie algebra.** Let `T` be a torus of a
compact connected Lie group, for instance a maximal torus, and decompose the tangent Lie algebra
`GroupLieAlgebra I G` into the image `t` of `Lie(T)` and nonzero root planes with nonzero roots,
for a separating invariant form. Then `X ∈ t` has adjoint stabilizer `Z_G(X) = T` exactly when no
root vanishes at `X`. This is `stabilizer_continuousAdjointRepresentation_eq_iff`, transported
along evaluation at the identity. -/
theorem stabilizer_adjointRepresentation_eq_iff [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} (hT : IsTorus T) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
    {V : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (V i)}
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hD : IsRootPlaneDecomposition B t α V J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    (hsep : B.SeparatingLeft) (hα : ∀ i, α i ≠ 0) (hV : ∀ i, V i ≠ ⊥) (X : t) :
    (adjointRepresentation ℝ I G).stabilizer (X : GroupLieAlgebra I G) = T ↔ ∀ i, α i X ≠ 0 := by
  obtain ⟨hD', hsep'⟩ := hD.comap_leftInvariantDerivation hsep
  set e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have ht' : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule =
      t.map e.symm.toLinearEquiv.toLinearMap := by
    rw [ht, ← Submodule.map_comp]
    convert (Submodule.map_id _).symm
    ext D
    simp
  have key := hD'.stabilizer_continuousAdjointRepresentation_eq_iff hT ht' (hB.compl₁₂ e.toLieHom)
    hsep' (fun i h ↦ hα i ?_) (fun i ↦ by simpa using hV i) (e.symm.toLinearEquiv.submoduleMap t X)
  · rw [stabilizer_adjointRepresentation_eq_stabilizer_continuousAdjointRepresentation]
    simpa [e] using key
  · ext H
    simpa using LinearMap.congr_fun h (e.symm.toLinearEquiv.submoduleMap t H)

/-- **The coadjoint stabilizer of a regular covector.** Let `T` be a torus of a compact connected
Lie group and decompose the tangent Lie algebra into the image `t` of `Lie(T)` and nonzero root
planes with nonzero roots, for a separating `Ad`-invariant form `B`. Then for `X ∈ t` the covector
`B X` has coadjoint stabilizer `T` exactly when no root vanishes at `X`. -/
theorem stabilizer_coadjointRepresentation_apply_eq_iff [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} (hT : IsTorus T) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
    {V : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (V i)}
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hD : IsRootPlaneDecomposition B t α V J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hα : ∀ i, α i ≠ 0) (hV : ∀ i, V i ≠ ⊥) (X : t) :
    (coadjointRepresentation ℝ I G).stabilizer (B X) = T ↔ ∀ i, α i X ≠ 0 := by
  rw [stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep]
  exact hD.stabilizer_adjointRepresentation_eq_iff hT ht
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hα hV X

/-- **Comparing the stabilizers of points of the tangent Lie algebra.** For a compact connected Lie
group, decompose the tangent Lie algebra `GroupLieAlgebra I G` into `t` and nonzero root planes,
for a separating invariant form. Then for `X, Y ∈ t`, `Z_G(X) ≤ Z_G(Y)` exactly when every root
vanishing at `X` vanishes at `Y`. This is `stabilizer_continuousAdjointRepresentation_le_iff`,
transported along evaluation at the identity. -/
theorem stabilizer_adjointRepresentation_le_iff [CompactSpace G] [ConnectedSpace G]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {t : Submodule ℝ (GroupLieAlgebra I G)}
    {α : ι → Dual ℝ t} {V : ι → Submodule ℝ (GroupLieAlgebra I G)}
    {J : (i : ι) → Module.End ℝ (V i)} (hD : IsRootPlaneDecomposition B t α V J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft) (hV : ∀ i, V i ≠ ⊥)
    (X Y : t) :
    (adjointRepresentation ℝ I G).stabilizer (X : GroupLieAlgebra I G) ≤
        (adjointRepresentation ℝ I G).stabilizer (Y : GroupLieAlgebra I G) ↔
      ∀ i, α i X = 0 → α i Y = 0 := by
  obtain ⟨hD', hsep'⟩ := hD.comap_leftInvariantDerivation hsep
  set e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have key := hD'.stabilizer_continuousAdjointRepresentation_le_iff (hB.compl₁₂ e.toLieHom)
    hsep' (fun i ↦ by simpa using hV i) (e.symm.toLinearEquiv.submoduleMap t X)
    (e.symm.toLinearEquiv.submoduleMap t Y)
  rw [stabilizer_adjointRepresentation_eq_stabilizer_continuousAdjointRepresentation,
    stabilizer_adjointRepresentation_eq_stabilizer_continuousAdjointRepresentation]
  simpa [e] using key

/-- **Comparing coadjoint stabilizers of torus covectors.** For a compact connected Lie group,
decompose the tangent Lie algebra into `t` and nonzero root planes, for a separating
`Ad`-invariant form `B`. Then for `X, Y ∈ t` the coadjoint stabilizer of `B X` lies in that of
`B Y` exactly when every root vanishing at `X` vanishes at `Y`. -/
theorem stabilizer_coadjointRepresentation_apply_le_iff [CompactSpace G] [ConnectedSpace G]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {t : Submodule ℝ (GroupLieAlgebra I G)}
    {α : ι → Dual ℝ t} {V : ι → Submodule ℝ (GroupLieAlgebra I G)}
    {J : (i : ι) → Module.End ℝ (V i)} (hD : IsRootPlaneDecomposition B t α V J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hV : ∀ i, V i ≠ ⊥) (X Y : t) :
    (coadjointRepresentation ℝ I G).stabilizer (B X) ≤
        (coadjointRepresentation ℝ I G).stabilizer (B Y) ↔
      ∀ i, α i X = 0 → α i Y = 0 := by
  rw [stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep,
    stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep]
  exact hD.stabilizer_adjointRepresentation_le_iff
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hV X Y

/-- **Regularity is constant along coadjoint orbits in `t`.** Let `T` be a maximal torus of a
compact connected Lie group, and decompose the tangent Lie algebra into the image `t` of `Lie(T)`
and nonzero root planes, for a separating `Ad`-invariant form `B`. If the covectors `B p` and `B q`
of two points `p, q ∈ t` lie in one coadjoint orbit and no root vanishes at `q`, then no root
vanishes at `p`. -/
theorem apply_ne_zero_of_orbitRel_coadjointRepresentation [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} [IsMulCommutative T] (hT : IsMaximalTorus T)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
    {V : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (V i)}
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hD : IsRootPlaneDecomposition B t α V J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hV : ∀ i, V i ≠ ⊥) {p q : t} (hq : ∀ i, α i q ≠ 0)
    (hpq : (coadjointRepresentation ℝ I G).orbitRel (B p) (B q)) (i : ι) : α i p ≠ 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hstab := stabilizer_coadjointRepresentation_apply_eq_iff hT.isTorus ht hD hB hsep
    (ne_zero_of_forall_apply_ne_zero hq) hV
  obtain ⟨g, hg⟩ := (Representation.orbitRel_apply _).mp hpq
  -- The stabilizer of `B p = Ad*_g (B q)` is the conjugate of `T` by `g`, and it contains `T`, so
  -- by maximality it is `T`.
  have hconj : (coadjointRepresentation ℝ I G).stabilizer (B p) =
      T.map (MulAut.conj g).toMonoidHom := by
    rw [← hg, Representation.stabilizer_conj, (hstab q).mpr hq, MulEquiv.toMonoidHom_eq_coe]
  have hle := Lie.le_stabilizer_coadjointRepresentation_apply hB ht p
  rw [hconj] at hle
  rw [← hT.eq_of_le (hT.map_conj g).isTorus hle] at hconj
  exact (hstab p).mp hconj i

/-- **A commutative subgroup fixes the covectors vanishing on the root planes.** Decompose the
tangent Lie algebra into the image `t` of the Lie algebra of a commutative subgroup `T` and root
planes with nonzero roots, for a separating `Ad`-invariant form `B`. Then `T` fixes, under the
coadjoint action, every covector vanishing on the sum `⨆ i, V i` of the root planes. -/
theorem le_stabilizer_coadjointRepresentation_of_mem_dualAnnihilator {T : Subgroup G}
    [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
    {V : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (V i)}
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hD : IsRootPlaneDecomposition B t α V J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hα : ∀ i, α i ≠ 0) {ν : Dual ℝ (GroupLieAlgebra I G)}
    (hν : ν ∈ (⨆ i, V i).dualAnnihilator) :
    T ≤ (coadjointRepresentation ℝ I G).stabilizer ν := by
  obtain ⟨p, rfl⟩ := hD.exists_eq_of_mem_dualAnnihilator
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep hα hν
  exact Lie.le_stabilizer_coadjointRepresentation_apply hB ht p

end IsRootPlaneDecomposition

end TauCeti
