/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree
public import TauCeti.GroupTheory.BruhatTits.LatticeClass.VertexType
public import TauCeti.GroupTheory.GTree.OfSimpleGraph
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ToLin
import TauCeti.GroupTheory.BruhatTits.LatticeClass.NeighborOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The standard vertex of the tree of `SL₂` and the action of the general linear group

Let `O` be a discrete valuation ring with fraction field `K`, maximal ideal `𝔪` and residue field
`κ`. The *standard lattice* `TauCeti.LatticeClass.stdLattice O K ι` of `ι → K` consists of the
vectors with coordinates in `O`. Its stabilizer in `GL_ι(K)` is `GL_ι(O)`
(`TauCeti.LatticeClass.generalLinearEquiv_smul_stdLattice_eq_iff`), and its stabilizer in
`SL_ι(K)` is `SL_ι(O)` (`TauCeti.LatticeClass.toLin'_smul_stdLattice_eq_iff`). An automorphism
whose determinant has valuation zero, for instance an element of `SL_ι(K)`, fixes the class of a
lattice only if it fixes the lattice (`TauCeti.LatticeClass.smul_mk_eq_self_iff`), so `SL_ι(O)` is
also the stabilizer of the class of the standard lattice. The standard vertex of the tree of `K²`
is adjacent to its translate by `diag(1, π)`, for a uniformizer `π`
(`TauCeti.LatticeClass.graph_adj_mk_stdLattice_scaleSnd`).

The group `GL_ι(K)` acts on the graph of lattice classes of `ι → K` by automorphisms
(`TauCeti.LatticeClass.glToGraphIso`), and scalar matrices act trivially. The action is transitive
on the vertices, the stabilizer of the class of the standard lattice is `Kˣ GL_ι(O)`, and `GL₂(K)`
is transitive on the oriented edges of its tree.

For a group `G` with a homomorphism to `SL₂(K)`, the tree of lattice classes of `K²` is a `G`-tree
(`TauCeti.LatticeClass.gTree`). The neighbours of the standard vertex are the lines of `κ²`, on
which `SL₂(κ)` is transitive. A subgroup of `SL₂(O)` which maps onto `SL₂(κ)` therefore permutes the
neighbours of the standard vertex transitively
(`TauCeti.LatticeClass.exists_mem_smul_eq_of_adj_stdLattice`). This is the local condition under
which an arithmetic subgroup of `SL₂(K)` is an amalgam of vertex stabilizers. Since `GL₂(K)` is
transitive on vertices, it follows that the stabilizer in `SL₂(K)` of any vertex permutes its
neighbours transitively (`TauCeti.LatticeClass.exists_det_eq_one_smul_eq_of_adj`).

## Main definitions

* `TauCeti.LatticeClass.stdLattice O K ι`: the lattice `ι → O` in `ι → K`.
* `TauCeti.LatticeClass.glToGraphIso`: the action of `GL_ι(K)` on the graph of lattice classes.
* `TauCeti.LatticeClass.gTree`: the tree of lattice classes of `K²` as a `G`-tree, for a group `G`
  over `SL₂(K)`.

## Main results

* `TauCeti.LatticeClass.generalLinearEquiv_smul_stdLattice_eq_iff`: the stabilizer of the
  standard lattice in `GL_ι(K)` is `GL_ι(O)`.
* `TauCeti.LatticeClass.toLin'_smul_stdLattice_eq_iff`: the stabilizer of the standard lattice in
  `SL_ι(K)` is `SL_ι(O)`.
* `TauCeti.LatticeClass.glToGraphIso_apply_mk_stdLattice_eq_iff`: the stabilizer of the standard
  vertex in `GL_ι(K)` is `Kˣ GL_ι(O)`.
* `TauCeti.LatticeClass.exists_glToGraphIso_apply_eq`: `GL_ι(K)` is transitive on the vertices.
* `TauCeti.LatticeClass.exists_mem_smul_eq_of_adj_stdLattice`: transitivity on the neighbours of
  the standard vertex.
* `TauCeti.LatticeClass.exists_det_eq_one_smul_eq_of_adj`: automorphisms of determinant one fixing
  a vertex are transitive on its neighbours.
* `TauCeti.LatticeClass.exists_glToGraphIso_apply_eq_of_adj`: `GL₂(K)` is transitive on the oriented
  edges.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter II, §1.1–1.4.
-/

public section

open Module Submodule Matrix
open scoped Pointwise MatrixGroups
open IsLocalRing (maximalIdeal residue ResidueField)

namespace TauCeti.LatticeClass

variable {O K : Type*} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]

section Standard

variable {ι : Type*} [Finite ι]

variable (O K ι) in
/-- The **standard lattice** of `ι → K`: the vectors with coordinates in `O`. It is
`TauCeti.ProjectiveLattice.standard` as a full lattice. -/
noncomputable def stdLattice : fullLattices O K (ι → K) :=
  ⟨(ProjectiveLattice.standard O K ι).toSubmodule,
    mem_fullLattices.2 ((ProjectiveLattice.standard O K ι).isFullLattice (nonZeroDivisors O))⟩

/-- The submodule underlying `stdLattice` is that of `TauCeti.ProjectiveLattice.standard`. -/
theorem coe_stdLattice :
    (stdLattice O K ι : Submodule O (ι → K)) = (ProjectiveLattice.standard O K ι).toSubmodule :=
  (rfl)

/-- A vector lies in the standard lattice exactly when its coordinates lie in `O`. -/
@[simp]
theorem mem_stdLattice {x : ι → K} :
    x ∈ (stdLattice O K ι : Submodule O (ι → K)) ↔ ∃ v : ι → O, algebraMap O K ∘ v = x := by
  rw [coe_stdLattice, ProjectiveLattice.mem_toSubmodule, ProjectiveLattice.mem_standard]
  exact ⟨fun h => ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩,
    fun ⟨v, hv⟩ i => ⟨v i, congrFun hv i⟩⟩

end Standard

/-- The action of `GL_ι(K)` on full lattices in `ι → K` through linear automorphisms agrees on the
standard lattice with its action on projective lattices. -/
theorem val_generalLinearEquiv_smul_stdLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : GL ι K) :
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K _ (GeneralLinearGroup.toLin g) •
      stdLattice O K ι : fullLattices O K _) : Submodule O (ι → K)) =
        (g • ProjectiveLattice.standard O K ι).toSubmodule := by
  rw [fullLattices.val_linearEquiv_smul, coe_stdLattice, ProjectiveLattice.toSubmodule_GL_smul]
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists]

/-- **The stabilizer of the standard lattice** in `GL_ι(K)` is `GL_ι(O)`. -/
theorem generalLinearEquiv_smul_stdLattice_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : GL ι K} :
    LinearMap.GeneralLinearGroup.generalLinearEquiv K _ (GeneralLinearGroup.toLin g) •
        stdLattice O K ι = stdLattice O K ι ↔
      g ∈ (GeneralLinearGroup.map (n := ι) (algebraMap O K)).range := by
  rw [← Subtype.coe_inj, val_generalLinearEquiv_smul_stdLattice, coe_stdLattice,
    ProjectiveLattice.toSubmodule_inj, ← MulAction.mem_stabilizer_iff,
    ProjectiveLattice.stabilizer_standard]

/-- **The stabilizer of the standard lattice** in `SL_ι(K)` is `SL_ι(O)`. -/
theorem toLin'_smul_stdLattice_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : SpecialLinearGroup ι K} :
    SpecialLinearGroup.toLin' g • stdLattice O K ι = stdLattice O K ι ↔
      g ∈ (SpecialLinearGroup.map (n := ι) (algebraMap O K)).range := by
  rw [← SpecialLinearGroup.generalLinearEquiv_toLin_toGL,
    generalLinearEquiv_smul_stdLattice_eq_iff, ← Subgroup.mem_comap,
    SpecialLinearGroup.comap_toGL_range_map]

variable [IsDomain O] [IsDiscreteValuationRing O]

section Reduction

variable {ι : Type*} [Finite ι]

/-- A vector with coordinates in `O` lies in `𝔪` times the standard lattice exactly when its
reduction vanishes. -/
theorem algebraMap_comp_mem_maximalIdeal_smul_stdLattice {v : ι → O} :
    algebraMap O K ∘ v ∈ maximalIdeal O • (stdLattice O K ι : Submodule O (ι → K)) ↔
      residue O ∘ v = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, hw, h⟩
    obtain ⟨w, rfl⟩ := mem_stdLattice.1 hw
    refine funext fun i => (IsLocalRing.residue_eq_zero_iff _).2 ?_
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    refine ⟨w i, IsFractionRing.injective O K ?_⟩
    rw [map_mul, ← Algebra.smul_def]
    exact (congrFun h i).symm
  · intro h
    have hdvd (i : ι) : ϖ ∣ v i := by
      rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff]
      exact congrFun h i
    choose w hw using hdvd
    exact ⟨algebraMap O K ∘ w, mem_stdLattice.2 ⟨w, rfl⟩,
      funext fun i => by simp [hw, Algebra.smul_def]⟩

/-- The representative of a neighbour of the class of the standard lattice contains a vector with
coordinates in `O` and nonzero reduction. -/
theorem exists_mem_neighborEquiv_stdLattice
    (x : (graph O K (ι → K)).neighborSet (mk (stdLattice O K ι))) :
    ∃ v : ι → O, algebraMap O K ∘ v ∈ (neighborEquiv _ x : Submodule O (ι → K)) ∧
      residue O ∘ v ≠ 0 := by
  obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_lt (neighborEquiv _ x).property.1
  obtain ⟨v, rfl⟩ := mem_stdLattice.1 ((neighborEquiv _ x).property.2.le hu)
  exact ⟨v, hu, mt algebraMap_comp_mem_maximalIdeal_smul_stdLattice.2 hu'⟩

end Reduction

section SpecialLinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stabilizer in `SL_ι(K)` of the class of the standard lattice is `SL_ι(O)`. -/
theorem toLin'_smul_mk_stdLattice_eq_iff {g : SpecialLinearGroup ι K} :
    SpecialLinearGroup.toLin' g • mk (stdLattice O K ι) = mk (stdLattice O K ι) ↔
      g ∈ (SpecialLinearGroup.map (n := ι) (algebraMap O K)).range := by
  rw [smul_mk_eq_self_iff, toLin'_smul_stdLattice_eq_iff]
  rw [SpecialLinearGroup.toLin'_to_linearMap, det_mulVecLin, g.det_coe, map_one, WithZero.log_one]

/-! ### The action of the general linear group -/

variable (O K ι) in
/-- The action of `GL_ι(K)` on the graph of lattice classes in `ι → K`, by graph automorphisms. -/
noncomputable def glToGraphIso : GL ι K →* (graph O K (ι → K) ≃g graph O K (ι → K)) :=
  (toGraphIso O K (ι → K)).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K)).toMonoidHom.comp
      GeneralLinearGroup.toLin.toMonoidHom)

theorem glToGraphIso_apply (g : GL ι K) (x : LatticeClass O K (ι → K)) :
    glToGraphIso O K ι g x =
      LinearMap.GeneralLinearGroup.generalLinearEquiv K _ (GeneralLinearGroup.toLin g) • x :=
  toGraphIso_apply _ x

/-- On `SL_ι(K)` the action of `GL_ι(K)` on lattice classes is that through `toLin'`. -/
@[simp]
theorem glToGraphIso_toGL (g : SpecialLinearGroup ι K) :
    glToGraphIso O K ι (SpecialLinearGroup.toGL g) =
      toGraphIso O K (ι → K) (SpecialLinearGroup.toLin' g) :=
  RelIso.ext fun x ↦ by
    rw [glToGraphIso_apply, SpecialLinearGroup.generalLinearEquiv_toLin_toGL, toGraphIso_apply]

/-- Scalar matrices act trivially on lattice classes. -/
@[simp]
theorem glToGraphIso_scalar (a : Kˣ) :
    glToGraphIso O K ι (GeneralLinearGroup.scalar ι a) = 1 :=
  RelIso.ext fun x ↦ by
    rw [glToGraphIso_apply, GeneralLinearGroup.generalLinearEquiv_toLin_scalar, smulOfUnit_smul,
      RelIso.one_apply]

/-- **The stabilizer of the standard vertex** in `GL_ι(K)` is `Kˣ GL_ι(O)`. -/
theorem glToGraphIso_apply_mk_stdLattice_eq_iff {g : GL ι K} :
    glToGraphIso O K ι g (mk (stdLattice O K ι)) = mk (stdLattice O K ι) ↔
      ∃ a : Kˣ, ∃ k ∈ (GeneralLinearGroup.map (n := ι) (algebraMap O K)).range,
        g = GeneralLinearGroup.scalar ι a * k := by
  constructor
  · intro h
    rw [glToGraphIso_apply, smul_mk, mk_eq_mk_iff] at h
    obtain ⟨a, ha⟩ := h
    refine ⟨a, (GeneralLinearGroup.scalar ι a)⁻¹ * g,
      generalLinearEquiv_smul_stdLattice_eq_iff.1 ?_, by group⟩
    rw [map_mul, map_mul, mul_smul, ← ha, map_inv, map_inv, inv_smul_eq_iff,
      GeneralLinearGroup.generalLinearEquiv_toLin_scalar, fullLattices.smulOfUnit_smul]
  · rintro ⟨a, k, hk, rfl⟩
    rw [map_mul, glToGraphIso_scalar, one_mul, glToGraphIso_apply, smul_mk,
      generalLinearEquiv_smul_stdLattice_eq_iff.2 hk]

/-- `GL_ι(K)` permutes the lattice classes in `ι → K` transitively. -/
theorem exists_glToGraphIso_apply_eq (x y : LatticeClass O K (ι → K)) :
    ∃ g, glToGraphIso O K ι g x = y := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq ((ι → K) ≃ₗ[K] (ι → K)) x y
  obtain ⟨g, rfl⟩ := ((GeneralLinearGroup.toLin (n := ι) (R := K)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)).surjective g
  exact ⟨g, (glToGraphIso_apply g x).trans hg⟩

/-- `GL₂(K)` permutes the oriented edges of its tree transitively. -/
theorem exists_glToGraphIso_apply_eq_of_adj {x y x' y' : LatticeClass O K (Fin 2 → K)}
    (hxy : (graph O K (Fin 2 → K)).Adj x y) (hxy' : (graph O K (Fin 2 → K)).Adj x' y') :
    ∃ g, glToGraphIso O K (Fin 2) g x = x' ∧ glToGraphIso O K (Fin 2) g y = y' := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_adj_of_finrank_eq_two (by simp) hxy hxy'
  obtain ⟨g, rfl⟩ := ((GeneralLinearGroup.toLin (n := Fin 2) (R := K)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)).surjective g
  exact ⟨g, (glToGraphIso_apply g x).trans hg.1, (glToGraphIso_apply g y).trans hg.2⟩

/-! ### The neighbour `diag(1, π) L` of the standard vertex -/

/-- For a uniformizer `π`, the class of `diag(1, π)` times the standard lattice of `K²` is a
neighbour of the class of the standard lattice. -/
theorem graph_adj_mk_stdLattice_scaleSnd {ϖ : O} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : algebraMap O K ϖ = π) :
    (graph O K (Fin 2 → K)).Adj (mk (stdLattice O K (Fin 2)))
      (scaleSnd π • mk (stdLattice O K (Fin 2))) := by
  rw [smul_mk]
  have hmem {v : Fin 2 → O} :
      algebraMap O K ∘ v ∈ ((scaleSnd π • stdLattice O K (Fin 2) :
        fullLattices O K _) : Submodule O (Fin 2 → K)) ↔ ϖ ∣ v 1 := by
    rw [fullLattices.val_linearEquiv_smul, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨_, hw, h⟩
      obtain ⟨w, rfl⟩ := mem_stdLattice.1 hw
      refine ⟨w 1, IsFractionRing.injective O K ?_⟩
      simpa [hπ] using (congrFun h 1).symm
    · rintro ⟨c, hc⟩
      refine ⟨algebraMap O K ∘ ![v 0, c], mem_stdLattice.2 ⟨_, rfl⟩, funext fun i => ?_⟩
      fin_cases i <;> simp [hc, hπ]
  have hle : ((scaleSnd π • stdLattice O K (Fin 2) : fullLattices O K _) :
      Submodule O (Fin 2 → K)) ≤ stdLattice O K (Fin 2) := by
    rw [fullLattices.val_linearEquiv_smul]
    intro x hx
    obtain ⟨_, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨w, rfl⟩ := mem_stdLattice.1 hw
    exact mem_stdLattice.2 ⟨![w 0, ϖ * w 1], funext fun i => by fin_cases i <;> simp [hπ]⟩
  refine graph_adj_mk_of_lt (lt_iff_le_and_exists_mem_notMem.2 ⟨fun x hx => ?_,
      algebraMap O K ∘ ![1, 0], hmem.2 (by simp), fun h => ?_⟩)
    (lt_iff_le_and_exists_mem_notMem.2 ⟨hle, algebraMap O K ∘ ![0, 1], mem_stdLattice.2 ⟨_, rfl⟩,
      fun h => hϖ.not_isUnit (isUnit_of_dvd_one (by simpa using hmem.1 h))⟩)
  · obtain ⟨v, rfl⟩ := mem_stdLattice.1 (Submodule.smul_le_right hx)
    rw [hmem, ← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff]
    exact congrFun (algebraMap_comp_mem_maximalIdeal_smul_stdLattice.1 hx) 1
  · simpa using congrFun (algebraMap_comp_mem_maximalIdeal_smul_stdLattice.1 h) 0

variable (O) in
/-- **The tree of `SL₂(K)` as a `G`-tree.** For a group `G` with a homomorphism `ρ` to `SL₂(K)`,
the tree of homothety classes of full `O`-lattices in `K²`, on which `G` acts through `ρ`. The body
is exposed so that lattice classes are vertices of the `G`-tree. -/
@[expose] noncomputable def gTree {G : Type*} [Group G] (ρ : G →* SL(2, K)) : GTree G :=
  GTree.ofSimpleGraph (graph O K (Fin 2 → K)) (graph_isTree (by simp))
    ((toGraphIso O K (Fin 2 → K)).comp (SpecialLinearGroup.toLin'.comp ρ))
    fun g v _ hvw h _ => not_adj_toLin'_smul (ρ g) v (by
      rw [← h] at hvw
      exact (toGraphIso_apply _ v) ▸ hvw)

/-- The action on the vertices of `LatticeClass.gTree`. -/
theorem gTree_smul_vertex {G : Type*} [Group G] (ρ : G →* SL(2, K)) (g : G) (v : (gTree O ρ).V) :
    g • v = toGraphIso O K (Fin 2 → K) (SpecialLinearGroup.toLin' (ρ g)) v :=
  GTree.ofSimpleGraph_smul_vertex _ _ _ _ g v

/-- The source of a dart of `LatticeClass.gTree` is its first lattice class. -/
@[simp]
theorem gTree_src {G : Type*} [Group G] (ρ : G →* SL(2, K)) (d : (graph O K (Fin 2 → K)).Dart) :
    (gTree O ρ).src d = d.fst :=
  GTree.ofSimpleGraph_src _ _ _ _ d

/-- The target of a dart of `LatticeClass.gTree` is its second lattice class. -/
@[simp]
theorem gTree_tgt {G : Type*} [Group G] (ρ : G →* SL(2, K)) (d : (graph O K (Fin 2 → K)).Dart) :
    (gTree O ρ).tgt d = d.snd :=
  GTree.ofSimpleGraph_tgt _ _ _ _ d

/-- An element of `G` maps a dart `d` of `LatticeClass.gTree` to `d'` exactly when it maps the
source and the target of `d` to those of `d'`. -/
theorem gTree_smul_dart_eq_iff {G : Type*} [Group G] (ρ : G →* SL(2, K)) (g : G)
    (d d' : (gTree O ρ).E) :
    g • d = d' ↔ g • (gTree O ρ).src d = (gTree O ρ).src d' ∧
      g • (gTree O ρ).tgt d = (gTree O ρ).tgt d' :=
  GTree.ofSimpleGraph_smul_dart_eq_iff _ _ _ _ g d d'

/-- **Transitivity on the neighbours of the standard vertex.** A subgroup of `SL₂(O)` which maps
onto `SL₂` of the residue field permutes the neighbours of the class of the standard lattice
transitively. -/
theorem exists_mem_smul_eq_of_adj_stdLattice {S : Subgroup SL(2, O)}
    (hS : S.map (SpecialLinearGroup.map (residue O)) = ⊤) {y z : LatticeClass O K (Fin 2 → K)}
    (hy : (graph O K (Fin 2 → K)).Adj (mk (stdLattice O K (Fin 2))) y)
    (hz : (graph O K (Fin 2 → K)).Adj (mk (stdLattice O K (Fin 2))) z) :
    ∃ g ∈ S, SpecialLinearGroup.toLin' (SpecialLinearGroup.map (algebraMap O K) g) • y = z := by
  obtain ⟨v, hv, hv0⟩ := exists_mem_neighborEquiv_stdLattice ⟨y, hy⟩
  obtain ⟨w, hw, hw0⟩ := exists_mem_neighborEquiv_stdLattice ⟨z, hz⟩
  obtain ⟨h, hh⟩ := exists_specialLinearGroup_smul_eq_of_ne_zero (by simp) hv0 hw0
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 (hS ▸ Subgroup.mem_top h)
  refine ⟨g, hg, ?_⟩
  set L := stdLattice O K (Fin 2)
  set g' := SpecialLinearGroup.toLin' (SpecialLinearGroup.map (algebraMap O K) g)
  have hgL : g' • L = L := toLin'_smul_stdLattice_eq_iff.2 ⟨g, rfl⟩
  let y' : (graph O K (Fin 2 → K)).neighborSet (mk L) := ⟨g' • y, by
    simpa only [SimpleGraph.mem_neighborSet, smul_mk, hgL] using (graph_adj_smul_iff g').2 hy⟩
  -- The representatives of the translated neighbour and of `z` both contain `w`.
  refine congrArg Subtype.val (eq_of_mem_neighborEquiv (by simp)
    (mt algebraMap_comp_mem_maximalIdeal_smul_stdLattice.1 hw0)
    (y := y') (z := ⟨z, hz⟩) ?_ hw)
  have hgv : algebraMap O K ∘ (g • v) ∈ (neighborEquiv L y' : Submodule O _) := by
    rw [← SpecialLinearGroup.toLin'_map_comp, g'.coe_neighborEquiv_smul hgL ⟨y, hy⟩ y' rfl]
    exact Submodule.mem_map_of_mem hv
  have hdiff : algebraMap O K ∘ (w - g • v) ∈ maximalIdeal O • (L : Submodule O (Fin 2 → K)) := by
    refine algebraMap_comp_mem_maximalIdeal_smul_stdLattice.2 (funext fun i => ?_)
    have hi : residue O ((g • v) i) = residue O (w i) :=
      ((residue O).map_mulVec (g : Matrix (Fin 2) (Fin 2) O) v i).trans (congrFun hh i)
    simp [hi]
  convert add_mem hgv ((neighborEquiv L y').property.1.le hdiff) using 1
  exact funext fun i => by simp

/-- **The special linear group is transitive on the edges issuing from a vertex** of the tree of
`K²`: if `y` and `z` are neighbours of `x`, some automorphism of determinant one fixes `x` and
moves `y` to `z`. -/
theorem exists_det_eq_one_smul_eq_of_adj {x y z : LatticeClass O K (Fin 2 → K)}
    (hy : (graph O K (Fin 2 → K)).Adj x y) (hz : (graph O K (Fin 2 → K)).Adj x z) :
    ∃ s : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      LinearMap.det (s : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) = 1 ∧ s • x = x ∧ s • y = z := by
  -- Move `x` to the standard vertex, whose stabilizer `SL₂(O)` is transitive on its neighbours.
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq ((Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
    (mk (stdLattice O K (Fin 2))) x
  rw [← graph_adj_smul_iff h⁻¹, inv_smul_smul] at hy hz
  have hS : (⊤ : Subgroup SL(2, O)).map (SpecialLinearGroup.map (residue O)) = ⊤ :=
    Subgroup.map_top_of_surjective _
      (SpecialLinearGroup.map_surjective _ IsLocalRing.residue_surjective)
  obtain ⟨g, -, hg⟩ := exists_mem_smul_eq_of_adj_stdLattice hS hy hz
  refine ⟨h * SpecialLinearGroup.toLin' (SpecialLinearGroup.map (algebraMap O K) g) * h⁻¹,
    ?_, ?_, ?_⟩
  · rw [← LinearEquiv.coe_det]
    simp only [map_mul, map_inv, mul_inv_cancel_comm]
    simp [SpecialLinearGroup.toLin'_to_linearMap, -SpecialLinearGroup.map_apply_coe]
  · rw [mul_smul, mul_smul, inv_smul_smul, toLin'_smul_mk_stdLattice_eq_iff.2 ⟨g, rfl⟩]
  · rw [mul_smul, mul_smul, hg, smul_inv_smul]

end SpecialLinear

end TauCeti.LatticeClass
