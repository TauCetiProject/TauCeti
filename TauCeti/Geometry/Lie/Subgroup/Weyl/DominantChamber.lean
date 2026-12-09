/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.Reduced
public import TauCeti.Geometry.Lie.Subgroup.Weyl.StabilizerType
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Face
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The dominant chamber of a compact Lie group

Let `T` be a maximal torus of a compact connected Lie group `G`, with Lie algebra `𝔱 ⊆ 𝔤`, let `B`
be a symmetric positive definite invariant form on `𝔤`, and let `𝔤 = 𝔱 ⊕ E₁ ⊕ ⋯ ⊕ E_r` be a
decomposition into nonzero real root planes with nonzero roots `α_i`
(`TauCeti.IsRootPlaneDecomposition`). The real roots `±α_i` form a root pairing `P` on `(𝔱*, 𝔱)`
(`TauCeti.IsRootPlaneDecomposition.rootPairing`), and a base `b` of `P` has a closed dominant
chamber in `𝔱`, the weight space of the coroot pairing `P^∨`:

`C_b = {X ∈ 𝔱 | γ(X) ≥ 0 for every simple root γ of b}`

(`RootPairing.dominantChamber P.flip b.flip`). The roots vanish on the central elements of `𝔱`,
so `C_b` contains them, walls included. This file identifies `C_b` with the closed Weyl chamber
`{X ∈ 𝔱 | 0 ≤ α_i(X₀) α_i(X) for every i}` of any `X₀` in its interior (`TauCeti.sameSideChamber`)
and transports the results proved for that chamber.

* **The two chambers agree**
  (`TauCeti.IsRootPlaneDecomposition.sameSideChamber_eq_dominantChamber`). For `X₀` in the open
  chamber of `b`, every positive root is positive and every negative root negative at `X₀`, so
  `X ∈ 𝔱` lies on the same closed side of each root hyperplane as `X₀` exactly when it is
  nonnegative on the positive roots, that is, dominant. In particular such an `X₀` is regular
  (`TauCeti.IsRootPlaneDecomposition.apply_ne_zero_of_mem_openDominantChamber`).
* **The chamber is the orbit space.** Every adjoint orbit of `G` meets `C_b` in exactly one point
  (`TauCeti.Lie.IsMaximalTorus.existsUnique_mem_dominantChamber_Ad`), and `C_b` is homeomorphic
  to the adjoint orbit space `𝔤 / Ad G` and to the coadjoint orbit space `𝔤* / Ad* G`
  (`TauCeti.Lie.IsMaximalTorus.dominantChamberOrbitHomeomorph`,
  `TauCeti.Lie.IsMaximalTorus.dominantChamberCoadjointOrbitHomeomorph`), the latter placing
  `X ∈ C_b` at the coadjoint orbit of its covector `B'(X, ·)` for an invariant form `B'`. Every
  stabilizer type of the adjoint action occurs on `C_b`
  (`TauCeti.Lie.IsMaximalTorus.exists_mem_dominantChamber_map_conj_stabilizer_eq`).
* **Stabilizers and the faces of the chamber.** The open faces of `C_b` are the sets of dominant
  points lying on the same simple walls (`RootPairing.wallIndices`). For dominant `X` the adjoint
  stabilizer `Z_G(X)` is contained in `Z_G(Y)` exactly when every simple wall through `X` passes
  through `Y` (`stabilizer_continuousAdjointRepresentation_le_iff_wallIndices_subset`), so two
  dominant points have the same stabilizer exactly when they lie in the same open face
  (`stabilizer_continuousAdjointRepresentation_eq_stabilizer_iff_wallIndices_eq`). The root planes
  entering the Lie algebra of `Z_G(X)` are those whose roots lie in the span of the simple roots
  of the walls through `X`
  (`le_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff_mem_span`).
  These three are in the namespace `TauCeti.IsRootPlaneDecomposition`.
  Every set of simple roots is the set of walls through some dominant point
  (`TauCeti.exists_mem_dominantChamber_wallIndices_eq`), so the stabilizers of dominant points
  correspond to the open faces of `C_b`, a larger set of walls giving a larger stabilizer.
* **The centre splits off.** The roots vanish exactly on the centre `𝔷` of `𝔤`, which lies in `𝔱`,
  and `𝔱 = 𝔷 ⊕ 𝔱_ss` with `𝔱_ss = 𝔱 ∩ [𝔤, 𝔤]`. Writing a dominant point as `Z + S` with `Z ∈ 𝔷`
  and `S ∈ 𝔱_ss` identifies `C_b` with `𝔷 × (C_b ∩ 𝔱_ss)`
  (`TauCeti.IsRootPlaneDecomposition.dominantChamberHomeomorphProd`). So the adjoint and the
  coadjoint orbit spaces are homeomorphic to the product of the centre with the semisimple
  chamber `C_b ∩ 𝔱_ss` (`TauCeti.Lie.IsMaximalTorus.orbitHomeomorphProd`,
  `TauCeti.Lie.IsMaximalTorus.coadjointOrbitHomeomorphProd`), the description
  `𝔤* / G ≃ 𝔷* × 𝔱*_(ss,+)` of the coadjoint orbits once `𝔷` is identified with its dual by an
  invariant form.

## Main results

* `TauCeti.IsRootPlaneDecomposition.sameSideChamber_eq_dominantChamber`: the closed Weyl chamber
  of a strictly dominant element is the closed dominant chamber.
* `TauCeti.Lie.IsMaximalTorus.existsUnique_mem_dominantChamber_Ad`,
  `TauCeti.Lie.IsMaximalTorus.existsUnique_mem_dominantChamber_orbitRel_coadjointRepresentation`:
  every adjoint orbit, and every coadjoint orbit, meets the dominant chamber exactly once.
* `TauCeti.Lie.IsMaximalTorus.dominantChamberOrbitHomeomorph`,
  `TauCeti.Lie.IsMaximalTorus.dominantChamberCoadjointOrbitHomeomorph`: the dominant chamber is
  homeomorphic to the adjoint and to the coadjoint orbit space.
* `stabilizer_continuousAdjointRepresentation_le_iff_wallIndices_subset`,
  `stabilizer_continuousAdjointRepresentation_eq_stabilizer_iff_wallIndices_eq`, in the namespace
  `TauCeti.IsRootPlaneDecomposition`: adjoint stabilizers of dominant points are ordered like the
  faces of the chamber.
* `le_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff_mem_span`, in the
  namespace `TauCeti.IsRootPlaneDecomposition`: the root planes in the Lie algebra of the
  stabilizer of a dominant point.
* `TauCeti.IsRootPlaneDecomposition.dominantChamberHomeomorphProd`: the dominant chamber is the
  product of the centre and the dominant part of `𝔱 ∩ [𝔤, 𝔤]`.
* `TauCeti.Lie.IsMaximalTorus.orbitHomeomorphProd`,
  `TauCeti.Lie.IsMaximalTorus.coadjointOrbitHomeomorphProd`: the adjoint and the coadjoint orbit
  spaces are the product of the centre and that semisimple chamber.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, § 2 (Weyl chambers and the Weyl group).
* M. M. Alexandrino and R. G. Bettiol, *Lie Groups and Geometric Aspects of Isometric Actions*,
  Springer, 2015, Theorem 4.31 and Lemma 4.26.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter V, §1 (facets of a chamber).
-/

public section

noncomputable section

open Module (Dual)
open RootPairing Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti

/-! ### The same-side chamber of a strictly dominant element -/

namespace IsRootPlaneDecomposition

section Chamber

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L}
  {J : ∀ i, Module.End ℝ (E i)} [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
  (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
  (hα : ∀ i, α i ≠ 0) (b : (hD.rootPairing hBs hBp hB hE hα).Base)

/-- **A strictly dominant element is regular.** If every simple root of a base of the real roots is
positive at `X₀ ∈ 𝔱`, then no root `α_i` vanishes at `X₀`. -/
theorem apply_ne_zero_of_mem_openDominantChamber {X₀ : t}
    (hX₀ : X₀ ∈ openDominantChamber (hD.rootPairing hBs hBp hB hE hα).flip b.flip) (i : ι) :
    α i X₀ ≠ 0 := by
  have := (isRegularWeight_iff _ _).1 (isRegularWeight_of_mem_openDominantChamber _ b.flip hX₀)
    (rootIndex i)
  rwa [rootPairing_flip_coroot'_apply, coe_rootIndex] at this

/-- **The closed Weyl chamber of a strictly dominant element is the dominant chamber.** For a base
`b` of the real roots `±α_i` and `X₀ ∈ 𝔱` at which every simple root is positive, an element of `𝔱`
lies, for every `i`, on the same closed side of `ker α_i` as `X₀` exactly when every simple root is
nonnegative on it. -/
theorem sameSideChamber_eq_dominantChamber {X₀ : t}
    (hX₀ : X₀ ∈ openDominantChamber (hD.rootPairing hBs hBp hB hE hα).flip b.flip) :
    sameSideChamber α X₀ = dominantChamber (hD.rootPairing hBs hBp hB hE hα).flip b.flip := by
  ext X
  rw [mem_sameSideChamber, mem_dominantChamber]
  constructor
  · -- A simple root `γ = ± α_i` is positive at `X₀`, and `γ(X₀) γ(X) = α_i(X₀) α_i(X) ≥ 0`.
    intro h γ hγ
    have h0 := (mem_openDominantChamber _ _ _).1 hX₀ γ hγ
    rw [rootPairing_flip_coroot'_apply] at h0 ⊢
    obtain ⟨i, hi⟩ := exists_coe_eq_or_eq_neg γ
    have hmul : 0 ≤ (γ : Dual ℝ t) X₀ * (γ : Dual ℝ t) X := by
      rcases hi with hi | hi <;> simpa [hi] using h i
    exact nonneg_of_mul_nonneg_right hmul h0
  · -- Positive roots are positive at `X₀` and nonnegative at `X`, negative roots the opposite.
    intro h i
    have hX : X ∈ dominantChamber _ b.flip := (mem_dominantChamber _ _ _).2 h
    rcases mem_posRoots_or_mem_negRoots _ b.flip (rootIndex i) with hi | hi
    · have h0 := coroot'_pos_of_mem_posRoots _ b.flip hX₀ hi
      have h1 := coroot'_nonneg_of_mem_posRoots _ b.flip hX hi
      rw [rootPairing_flip_coroot'_apply, coe_rootIndex] at h0 h1
      exact mul_nonneg h0.le h1
    · have h0 := coroot'_neg_of_mem_negRoots _ b.flip hX₀ hi
      have h1 := coroot'_nonpos_of_mem_negRoots _ b.flip hX hi
      rw [rootPairing_flip_coroot'_apply, coe_rootIndex] at h0 h1
      exact mul_nonneg_of_nonpos_of_nonpos h0.le h1

end Chamber

/-! ### The dominant chamber as a product of the centre and a semisimple chamber -/

section CenterProd

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [TopologicalSpace L]
  [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L}
  {J : ∀ i, Module.End ℝ (E i)} [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
  (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
  (hα : ∀ i, α i ≠ 0) (b : (hD.rootPairing hBs hBp hB hE hα).Base)

/-- Splitting a dominant point of `t` into its central and semisimple components is continuous:
both components are linear projections of the finite-dimensional space `t`. -/
private theorem continuous_dominantChamberEquivProd
    (hK : (LieAlgebra.center ℝ L).toSubmodule.comap t.subtype ≤
      (hD.rootPairing hBs hBp hB hE hα).flip.corootKer)
    (h : IsCompl ((LieAlgebra.center ℝ L).toSubmodule.comap t.subtype)
      ((LieAlgebra.derivedSeries ℝ L 1).toSubmodule.comap t.subtype)) :
    Continuous ((hD.rootPairing hBs hBp hB hE hα).flip.dominantChamberEquivProd b.flip hK h) := by
  have h1 : Continuous fun X ↦
      ((hD.rootPairing hBs hBp hB hE hα).flip.dominantChamberEquivProd b.flip hK h X).1 := by
    simp only [RootPairing.dominantChamberEquivProd_apply_fst]
    exact (LinearMap.continuous_of_finiteDimensional _).comp continuous_subtypeVal
  have h2 : Continuous fun X ↦ ((((hD.rootPairing hBs hBp hB hE hα).flip.dominantChamberEquivProd
      b.flip hK h X).2 : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.comap t.subtype) : t) := by
    simp only [RootPairing.coe_dominantChamberEquivProd_apply_snd]
    exact continuous_subtypeVal.comp
      ((LinearMap.continuous_of_finiteDimensional _).comp continuous_subtypeVal)
  exact h1.prodMk ((h2.subtype_mk _).subtype_mk _)

omit [ContinuousSMul ℝ L] [T2Space L] in
/-- Adding the central and the semisimple component of a point of `C_b ∩ t_ss` is continuous. -/
private theorem continuous_dominantChamberEquivProd_symm
    (hK : (LieAlgebra.center ℝ L).toSubmodule.comap t.subtype ≤
      (hD.rootPairing hBs hBp hB hE hα).flip.corootKer)
    (h : IsCompl ((LieAlgebra.center ℝ L).toSubmodule.comap t.subtype)
      ((LieAlgebra.derivedSeries ℝ L 1).toSubmodule.comap t.subtype)) :
    Continuous
      ((hD.rootPairing hBs hBp hB hE hα).flip.dominantChamberEquivProd b.flip hK h).symm := by
  have h1 : Continuous fun ZS ↦ ((((hD.rootPairing hBs hBp hB hE hα).flip.dominantChamberEquivProd
      b.flip hK h).symm ZS : dominantChamber _ b.flip) : t) := by
    simp only [RootPairing.coe_dominantChamberEquivProd_symm_apply]
    fun_prop
  exact h1.subtype_mk _

/-- **The dominant chamber is the product of the centre and its semisimple part.** For a symmetric
positive definite invariant form on a finite-dimensional real Lie algebra `L` with a topology
making it a Hausdorff topological vector space, a root-plane decomposition of `L` over `t` with
nonzero planes and nonzero roots, and a base `b` of the real roots, `t` splits as `𝔷 ⊕ t_ss`
into its central elements and its part `t_ss = t ∩ [L, L]` in the derived algebra. Writing a
dominant `X ∈ t` as `Z + S` with `Z ∈ 𝔷` and `S ∈ t_ss` is a homeomorphism from the closed
dominant chamber `C_b` onto `𝔷 × (C_b ∩ t_ss)`. -/
noncomputable def dominantChamberHomeomorphProd :
    dominantChamber (hD.rootPairing hBs hBp hB hE hα).flip b.flip ≃ₜ
      (LieAlgebra.center ℝ L).toSubmodule.comap t.subtype ×
        {S : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.comap t.subtype //
          (S : t) ∈ dominantChamber (hD.rootPairing hBs hBp hB hE hα).flip b.flip} where
  toEquiv := (hD.rootPairing hBs hBp hB hE hα).flip.dominantChamberEquivProd b.flip
    (hD.corootKer_flip_rootPairing hBs hBp hB hE hα).ge
    (hD.isCompl_comap_center_comap_derivedSeries hα hBs.isRefl hBp.anisotropic hB)
  continuous_toFun := continuous_dominantChamberEquivProd hD hBs hBp hB hE hα b _ _
  continuous_invFun := continuous_dominantChamberEquivProd_symm hD hBs hBp hB hE hα b _ _

/-- The first component of `IsRootPlaneDecomposition.dominantChamberHomeomorphProd` is the
projection onto the central elements of `t` along `t ∩ [L, L]`. -/
@[simp]
theorem dominantChamberHomeomorphProd_apply_fst
    (X : dominantChamber (hD.rootPairing hBs hBp hB hE hα).flip b.flip) :
    (hD.dominantChamberHomeomorphProd hBs hBp hB hE hα b X).1 =
      ((LieAlgebra.center ℝ L).toSubmodule.comap t.subtype).projectionOnto
        ((LieAlgebra.derivedSeries ℝ L 1).toSubmodule.comap t.subtype)
        (hD.isCompl_comap_center_comap_derivedSeries hα hBs.isRefl hBp.anisotropic hB) X :=
  RootPairing.dominantChamberEquivProd_apply_fst _ _ _ _ X

/-- The second component of `IsRootPlaneDecomposition.dominantChamberHomeomorphProd` is the
projection onto `t ∩ [L, L]` along the central elements of `t`. -/
@[simp]
theorem coe_dominantChamberHomeomorphProd_apply_snd
    (X : dominantChamber (hD.rootPairing hBs hBp hB hE hα).flip b.flip) :
    ((hD.dominantChamberHomeomorphProd hBs hBp hB hE hα b X).2 :
        (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.comap t.subtype) =
      ((LieAlgebra.derivedSeries ℝ L 1).toSubmodule.comap t.subtype).projectionOnto
        ((LieAlgebra.center ℝ L).toSubmodule.comap t.subtype)
        (hD.isCompl_comap_center_comap_derivedSeries hα hBs.isRefl hBp.anisotropic hB).symm X :=
  RootPairing.coe_dominantChamberEquivProd_apply_snd _ _ _ _ X

/-- The inverse of `IsRootPlaneDecomposition.dominantChamberHomeomorphProd` adds the central and
the semisimple component. -/
@[simp]
theorem coe_dominantChamberHomeomorphProd_symm_apply
    (ZS : (LieAlgebra.center ℝ L).toSubmodule.comap t.subtype ×
      {S : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule.comap t.subtype //
        (S : t) ∈ dominantChamber (hD.rootPairing hBs hBp hB hE hα).flip b.flip}) :
    ((hD.dominantChamberHomeomorphProd hBs hBp hB hE hα b).symm ZS : t) =
      ZS.1 + (ZS.2.val : t) :=
  RootPairing.coe_dominantChamberEquivProd_symm_apply _ _ _ _ ZS

end CenterProd

end IsRootPlaneDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

local instance instFiniteDimensionalLeftInvariantDerivationDominantChamber :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-! ### The dominant chamber as the orbit space -/

namespace Lie

open IsRootPlaneDecomposition

variable {T : Subgroup G} [IsMulCommutative T]
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)} {ι : Type*} [Finite ι]
  {α : ι → Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
  {V : ι → Submodule ℝ (LeftInvariantDerivation I G)} {J : (i : ι) → Module.End ℝ (V i)}
  (hT : IsMaximalTorus T) (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef)
  (hB : B.lieInvariant (LeftInvariantDerivation I G))
  (hD : IsRootPlaneDecomposition B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J)
  (hV : ∀ i, V i ≠ ⊥) (hα : ∀ i, α i ≠ 0) (b : (hD.rootPairing hBs hBp hB hV hα).Base)

include hT hBs hBp hB hD hV hα b

omit [CompactSpace G] [ConnectedSpace G] [IsMulCommutative T] hT in
/-- The closed dominant chamber is the closed Weyl chamber of a strictly dominant element. -/
private theorem exists_sameSideChamber_eq_dominantChamber :
    ∃ X₀, (∀ i, α i X₀ ≠ 0) ∧
      sameSideChamber α X₀ = dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip :=
  have ⟨X₀, hX₀⟩ := openDominantChamber_nonempty _ b.flip
  ⟨X₀, hD.apply_ne_zero_of_mem_openDominantChamber hBs hBp hB hV hα b hX₀,
    hD.sameSideChamber_eq_dominantChamber hBs hBp hB hV hα b hX₀⟩

/-- **Every adjoint orbit meets the dominant chamber in exactly one point.** For a maximal torus
`T` of a compact connected Lie group, a root-plane decomposition of `𝔤` over `𝔱` with nonzero
planes for a symmetric positive definite invariant form, and a base `b` of the real roots, each
`Z ∈ 𝔤` is carried by the adjoint action to exactly one dominant point of `𝔱`. -/
theorem IsMaximalTorus.existsUnique_mem_dominantChamber_Ad (Z : LeftInvariantDerivation I G) :
    ∃! Y : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      Y ∈ dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip ∧
        ∃ g : G, Ad (I := I) g Z = Y := by
  obtain ⟨X₀, hX₀, hC⟩ := exists_sameSideChamber_eq_dominantChamber hBs hBp hB hD hV hα b
  rw [← hC]
  exact hT.existsUnique_mem_sameSideChamber_Ad hBs hBp hB hD hV hX₀ Z

/-- **The dominant chamber is the adjoint orbit space.** For a maximal torus `T` of a compact
connected Lie group, a root-plane decomposition of `𝔤` over `𝔱` with nonzero planes for a
symmetric positive definite invariant form, and a base `b` of the real roots, sending a dominant
point of `𝔱` to its adjoint orbit is a homeomorphism onto `𝔤 / Ad G`. -/
def IsMaximalTorus.dominantChamberOrbitHomeomorph :
    dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip ≃ₜ
      Quotient (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel :=
  have hX₀ := (exists_sameSideChamber_eq_dominantChamber hBs hBp hB hD hV hα b).choose_spec
  (Homeomorph.setCongr hX₀.2).symm.trans
    (hT.sameSideChamberOrbitHomeomorph hBs hBp hB hD hV hX₀.1)

/-- The homeomorphism `IsMaximalTorus.dominantChamberOrbitHomeomorph` sends a dominant point to
its adjoint orbit. -/
@[simp]
theorem IsMaximalTorus.dominantChamberOrbitHomeomorph_apply
    (X : dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip) :
    hT.dominantChamberOrbitHomeomorph hBs hBp hB hD hV hα b X =
      Quotient.mk (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel
        ((X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) : LeftInvariantDerivation I G) := by
  rw [dominantChamberOrbitHomeomorph, Homeomorph.trans_apply,
    IsMaximalTorus.sameSideChamberOrbitHomeomorph_apply]
  -- `(Homeomorph.setCongr h).symm X` is `X`, seen as a point of the other set.
  rfl

/-- **The adjoint orbit space is the product of the centre and the semisimple chamber.** For a
maximal torus `T` of a compact connected Lie group, a root-plane decomposition of `𝔤` over `𝔱`
with nonzero planes for a symmetric positive definite invariant form, and a base `b` of the real
roots, let `𝔷` be the centre of `𝔤`, which lies in `𝔱`, and `𝔱_ss = 𝔱 ∩ [𝔤, 𝔤]`. Sending
`(Z, S)`, with `Z ∈ 𝔷` and `S` a dominant point of `𝔱_ss`, to the adjoint orbit of `Z + S` is a
homeomorphism onto `𝔤 / Ad G`. -/
noncomputable def IsMaximalTorus.orbitHomeomorphProd :
    ((LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule.comap
          (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype ×
        {S : (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1).toSubmodule.comap
            (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype //
          (S : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) ∈
            dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip}) ≃ₜ
      Quotient (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel :=
  (hD.dominantChamberHomeomorphProd hBs hBp hB hV hα b).symm.trans
    (hT.dominantChamberOrbitHomeomorph hBs hBp hB hD hV hα b)

/-- The homeomorphism `IsMaximalTorus.orbitHomeomorphProd` sends `(Z, S)` to the adjoint orbit of
`Z + S`. -/
@[simp]
theorem IsMaximalTorus.orbitHomeomorphProd_apply
    (ZS : (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule.comap
          (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype ×
        {S : (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1).toSubmodule.comap
            (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype //
          (S : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) ∈
            dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip}) :
    hT.orbitHomeomorphProd hBs hBp hB hD hV hα b ZS =
      Quotient.mk (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel
        ((ZS.1 : LeftInvariantDerivation I G) + (ZS.2.val : LeftInvariantDerivation I G)) := by
  rw [orbitHomeomorphProd, Homeomorph.trans_apply, dominantChamberOrbitHomeomorph_apply,
    coe_dominantChamberHomeomorphProd_symm_apply, Submodule.coe_add]

/-- Evaluation at the identity, the Lie algebra isomorphism from left-invariant derivations to the
tangent Lie algebra `𝔤` on which the coadjoint representation is defined. -/
local notation "evalOne" => leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
  (BoundarylessManifold.isInteriorPoint (x := (1 : G)))

/-- **Every coadjoint orbit contains exactly one dominant covector.** For a maximal torus `T` of a
compact connected Lie group, a root-plane decomposition of `𝔤` over `𝔱` with nonzero planes for a
symmetric positive definite invariant form, a base `b` of the real roots, and an invariant form
`B'` with trivial left radical on the tangent Lie algebra `𝔤`, every covector `ν ∈ 𝔤*` lies in the
coadjoint orbit of `B'(X, ·)` for exactly one dominant `X ∈ 𝔱`. -/
theorem IsMaximalTorus.existsUnique_mem_dominantChamber_orbitRel_coadjointRepresentation
    {B' : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hB' : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B')
    (hB's : LinearMap.SeparatingLeft B') (ν : Dual ℝ (GroupLieAlgebra I G)) :
    ∃! Y, Y ∈ dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip ∧
      (coadjointRepresentation ℝ I G).orbitRel
        (B' (evalOne (Y : LeftInvariantDerivation I G))) ν := by
  obtain ⟨X₀, hX₀, hC⟩ := exists_sameSideChamber_eq_dominantChamber hBs hBp hB hD hV hα b
  rw [← hC]
  exact hT.existsUnique_mem_sameSideChamber_orbitRel_coadjointRepresentation hBs hBp hB hD hV hX₀
    hB' hB's ν

omit [ConnectedSpace G] in
/-- **Every adjoint stabilizer is conjugate to the stabilizer of a dominant point.** For a maximal
torus `T` of a compact Lie group, a root-plane decomposition of `𝔤` over `𝔱` with nonzero planes
for a symmetric positive definite invariant form, and a base `b` of the real roots, the adjoint
stabilizer `Z_G(Z)` of every `Z ∈ 𝔤` is conjugate to `Z_G(Y)` for some dominant `Y ∈ 𝔱`. -/
theorem IsMaximalTorus.exists_mem_dominantChamber_map_conj_stabilizer_eq
    (Z : LeftInvariantDerivation I G) :
    ∃ Y ∈ dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip, ∃ g : G,
      ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Z).map
          (MulAut.conj g).toMonoidHom =
        (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (Y : LeftInvariantDerivation I G) := by
  obtain ⟨X₀, -, hC⟩ := exists_sameSideChamber_eq_dominantChamber hBs hBp hB hD hV hα b
  rw [← hC]
  exact hT.exists_mem_sameSideChamber_map_conj_stabilizer_eq hBs hBp hB hD.isRootPlane hV X₀ Z

variable {B' : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  (hB' : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B')
  (hB's : LinearMap.SeparatingLeft B')
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]

/-- **The dominant chamber is the coadjoint orbit space.** For a maximal torus `T` of a compact
connected Lie group, a root-plane decomposition of `𝔤` over `𝔱` with nonzero planes for a
symmetric positive definite invariant form, a base `b` of the real roots, and an invariant form
`B'` with trivial left radical on the tangent Lie algebra, sending a dominant point `X` of `𝔱` to
the coadjoint orbit of its covector `B' (X, ·)` is a homeomorphism onto `𝔤* / Ad* G`, for the
module topology on `𝔤*`. -/
def IsMaximalTorus.dominantChamberCoadjointOrbitHomeomorph :
    dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip ≃ₜ
      Quotient (coadjointRepresentation ℝ I G).orbitRel :=
  have hX₀ := (exists_sameSideChamber_eq_dominantChamber hBs hBp hB hD hV hα b).choose_spec
  (Homeomorph.setCongr hX₀.2).symm.trans
    (hT.sameSideChamberCoadjointOrbitHomeomorph hBs hBp hB hD hV hX₀.1 hB' hB's)

/-- The homeomorphism `IsMaximalTorus.dominantChamberCoadjointOrbitHomeomorph` sends a dominant
point `X` to the coadjoint orbit of `B' (X, ·)`. -/
@[simp]
theorem IsMaximalTorus.dominantChamberCoadjointOrbitHomeomorph_apply
    (X : dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip) :
    hT.dominantChamberCoadjointOrbitHomeomorph hBs hBp hB hD hV hα b hB' hB's X =
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel
        (B' (evalOne ((X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
          LeftInvariantDerivation I G))) := by
  rw [dominantChamberCoadjointOrbitHomeomorph, Homeomorph.trans_apply,
    IsMaximalTorus.sameSideChamberCoadjointOrbitHomeomorph_apply]
  -- `(Homeomorph.setCongr h).symm X` is `X`, seen as a point of the other set.
  rfl

/-- **The coadjoint orbit space is the product of the centre and the semisimple chamber.** For a
maximal torus `T` of a compact connected Lie group, a root-plane decomposition of `𝔤` over `𝔱`
with nonzero planes for a symmetric positive definite invariant form, a base `b` of the real roots,
and an invariant form `B'` with trivial left radical on the tangent Lie algebra, let `𝔷` be the
centre of `𝔤`, which lies in `𝔱`, and `𝔱_ss = 𝔱 ∩ [𝔤, 𝔤]`. Sending `(Z, S)`, with `Z ∈ 𝔷` and `S` a
dominant point of `𝔱_ss`, to the coadjoint orbit of the covector `B' (Z + S, ·)` is a homeomorphism
onto `𝔤* / Ad* G`, for the module topology on `𝔤*`. Through `B'` the first factor is the dual of the
centre, so this is the chamber description `𝔤* / G ≃ 𝔷* × 𝔱*_(ss,+)` of the coadjoint orbits. -/
noncomputable def IsMaximalTorus.coadjointOrbitHomeomorphProd :
    ((LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule.comap
          (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype ×
        {S : (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1).toSubmodule.comap
            (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype //
          (S : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) ∈
            dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip}) ≃ₜ
      Quotient (coadjointRepresentation ℝ I G).orbitRel :=
  (hD.dominantChamberHomeomorphProd hBs hBp hB hV hα b).symm.trans
    (hT.dominantChamberCoadjointOrbitHomeomorph hBs hBp hB hD hV hα b hB' hB's)

/-- The homeomorphism `IsMaximalTorus.coadjointOrbitHomeomorphProd` sends `(Z, S)` to the
coadjoint orbit of `B' (Z + S, ·)`. -/
@[simp]
theorem IsMaximalTorus.coadjointOrbitHomeomorphProd_apply
    (ZS : (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule.comap
          (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype ×
        {S : (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1).toSubmodule.comap
            (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype //
          (S : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) ∈
            dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip}) :
    hT.coadjointOrbitHomeomorphProd hBs hBp hB hD hV hα b hB' hB's ZS =
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel
        (B' (evalOne
          ((ZS.1 : LeftInvariantDerivation I G) + (ZS.2.val : LeftInvariantDerivation I G)))) := by
  rw [coadjointOrbitHomeomorphProd, Homeomorph.trans_apply,
    dominantChamberCoadjointOrbitHomeomorph_apply, coe_dominantChamberHomeomorphProd_symm_apply,
    Submodule.coe_add]

end Lie

/-! ### Stabilizers and the faces of the dominant chamber -/

namespace IsRootPlaneDecomposition

open Lie

variable {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {t : Submodule ℝ (LeftInvariantDerivation I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {V : ι → Submodule ℝ (LeftInvariantDerivation I G)} {J : (i : ι) → Module.End ℝ (V i)}
  (hD : IsRootPlaneDecomposition B t α V J) (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef)
  (hB : B.lieInvariant (LeftInvariantDerivation I G)) (hV : ∀ i, V i ≠ ⊥) (hα : ∀ i, α i ≠ 0)
  {b : (hD.rootPairing hBs hBp hB hV hα).Base}

/-- **Adjoint stabilizers of dominant points are ordered like faces.** For a compact connected Lie
group, a decomposition `𝔤 = 𝔱 ⊕ E₁ ⊕ ⋯ ⊕ E_r` into nonzero root planes with nonzero roots for a
symmetric positive definite invariant form, a base `b` of the real roots, a dominant `X ∈ 𝔱` and any
`Y ∈ 𝔱`, the adjoint stabilizer `Z_G(X)` lies in `Z_G(Y)` exactly when every simple wall through
`X` passes through `Y`. -/
theorem stabilizer_continuousAdjointRepresentation_le_iff_wallIndices_subset {X : t}
    (hX : X ∈ dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip) (Y : t) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (X : LeftInvariantDerivation I G) ≤
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (Y : LeftInvariantDerivation I G) ↔
      (hD.rootPairing hBs hBp hB hV hα).flip.wallIndices b.flip X ⊆
        (hD.rootPairing hBs hBp hB hV hα).flip.wallIndices b.flip Y := by
  have hsep : B.SeparatingLeft := LinearMap.BilinForm.separatingLeft_of_anisotropic hBp.anisotropic
  rw [hD.stabilizer_continuousAdjointRepresentation_le_iff hB hsep hV,
    wallIndices_subset_wallIndices_iff hX]
  simp only [rootPairing_flip_coroot'_apply]
  refine ⟨fun h γ hγ ↦ ?_, fun h i ↦ by simpa only [coe_rootIndex] using h (rootIndex i)⟩
  obtain ⟨i, hi | hi⟩ := exists_coe_eq_or_eq_neg γ
  · rw [hi] at hγ ⊢
    exact h i hγ
  · rw [hi] at hγ ⊢
    simpa using h i (by simpa using hγ)

/-- **Two dominant points have the same adjoint stabilizer exactly when they lie in the same open
face** of the dominant chamber, that is, on the same simple walls. -/
theorem stabilizer_continuousAdjointRepresentation_eq_stabilizer_iff_wallIndices_eq {X Y : t}
    (hX : X ∈ dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip)
    (hY : Y ∈ dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (X : LeftInvariantDerivation I G) =
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (Y : LeftInvariantDerivation I G) ↔
      (hD.rootPairing hBs hBp hB hV hα).flip.wallIndices b.flip X =
        (hD.rootPairing hBs hBp hB hV hα).flip.wallIndices b.flip Y := by
  rw [le_antisymm_iff, stabilizer_continuousAdjointRepresentation_le_iff_wallIndices_subset hD
    hBs hBp hB hV hα hX, stabilizer_continuousAdjointRepresentation_le_iff_wallIndices_subset hD
    hBs hBp hB hV hα hY, Set.Subset.antisymm_iff]

omit [CompactSpace G] [ConnectedSpace G] in
/-- **The root planes in the Lie algebra of the stabilizer of a dominant point.** For a dominant
`X ∈ 𝔱`, the root plane `E_i` lies in the Lie algebra of the adjoint stabilizer `Z_G(X)` exactly
when its root `α_i` lies in the span of the simple roots of the walls through `X`. -/
theorem le_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff_mem_span
    {X : t} (hX : X ∈ dominantChamber (hD.rootPairing hBs hBp hB hV hα).flip b.flip) (i : ι) :
    V i ≤ (lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
          (X : LeftInvariantDerivation I G))).toSubmodule ↔
      α i ∈ Submodule.span ℝ ((fun j : b.flip.support ↦ ((j : ↥(range α ∪ -range α)) :
        Dual ℝ t)) '' (hD.rootPairing hBs hBp hB hV hα).flip.wallIndices b.flip X) := by
  rw [(hD.isRootPlane i).le_lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation_iff
    X (hV i)]
  simpa only [rootPairing_flip_coroot'_apply, coe_rootIndex, flip_coroot, rootPairing_root] using
    coroot'_eq_zero_iff_coroot_mem_span_wallIndices hX (rootIndex i)

end IsRootPlaneDecomposition

end TauCeti
