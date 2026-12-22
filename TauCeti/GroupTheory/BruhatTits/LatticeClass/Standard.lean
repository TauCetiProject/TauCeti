/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree
public import TauCeti.GroupTheory.BruhatTits.LatticeClass.VertexType
public import TauCeti.GroupTheory.GTree.OfSimpleGraph
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.LocalRing.Module

/-!
# The standard vertex of the tree of `SL₂` and its neighbours

Let `O` be a discrete valuation ring with fraction field `K`, maximal ideal `𝔪` and residue field
`κ`. The *standard lattice* `TauCeti.LatticeClass.stdLattice O K ι` of `ι → K` consists of the
vectors with coordinates in `O`. Its stabilizer in `SL_ι(K)` is `SL_ι(O)`
(`TauCeti.LatticeClass.toLin'_smul_stdLattice_eq_iff`). An automorphism whose determinant has
valuation zero, for instance an element of `SL_ι(K)`, fixes the class of a lattice only if it fixes
the lattice (`TauCeti.LatticeClass.smul_mk_eq_self_iff`), so `SL_ι(O)` is also the stabilizer of
the class of the standard lattice. The standard vertex of the tree of `K²` is adjacent to its
translate by `diag(1, π)`, for a uniformizer `π`
(`TauCeti.LatticeClass.graph_adj_mk_stdLattice_scaleSnd`).

For a group `G` with a homomorphism to `SL₂(K)`, the tree of lattice classes of `K²` is a `G`-tree
(`TauCeti.LatticeClass.gTree`). The neighbours of the standard vertex are the lines of `κ²`, on
which `SL₂(κ)` is transitive. A subgroup of `SL₂(O)` which maps onto `SL₂(κ)` therefore permutes the
neighbours of the standard vertex transitively
(`TauCeti.LatticeClass.exists_mem_smul_eq_of_adj_stdLattice`). This is the local condition under
which an arithmetic subgroup of `SL₂(K)` is an amalgam of vertex stabilizers.

## Main definitions

* `TauCeti.LatticeClass.stdLattice O K ι`: the lattice `ι → O` in `ι → K`.
* `TauCeti.LatticeClass.scaleSnd π`: the automorphism `diag(1, π)` of `K²`.
* `TauCeti.LatticeClass.gTree`: the tree of lattice classes of `K²` as a `G`-tree, for a group `G`
  over `SL₂(K)`.

## Main results

* `TauCeti.LatticeClass.smul_mk_eq_self_iff`: an automorphism whose determinant has valuation zero
  fixes a lattice class exactly when it fixes its representatives.
* `TauCeti.LatticeClass.toLin'_smul_stdLattice_eq_iff`: the stabilizer of the standard lattice in
  `SL_ι(K)` is `SL_ι(O)`.
* `TauCeti.LatticeClass.exists_mem_smul_eq_of_adj_stdLattice`: transitivity on the neighbours of
  the standard vertex.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter II, §1.1–1.4.
-/

public section

open Module Submodule Matrix
open scoped Pointwise MatrixGroups
open IsLocalRing (maximalIdeal residue ResidueField)

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]

/-- **The stabilizer of a lattice class.** A linear automorphism whose determinant has valuation
zero, for instance one of determinant one, fixes the class of a full lattice exactly when it fixes
the lattice. -/
theorem smul_mk_eq_self_iff {g : V ≃ₗ[K] V}
    (hg : WithZero.log (Ring.ordFrac O (LinearMap.det (g : V →ₗ[K] V))) = 0)
    (L : fullLattices O K V) : g • mk L = mk L ↔ g • L = L := by
  refine ⟨fun h => ?_, fun h => by rw [smul_mk, h]⟩
  rw [smul_mk, mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  have hidx : lengthIndex (L : Submodule O V) (a • (L : Submodule O V)) = 0 := by
    rw [← SubMulAction.val_smul, ha, fullLattices.val_linearEquiv_smul_eq_map,
      lengthIndex_map_right_self_eq_log_ordFrac_det K (L : Submodule O V) g.isUnit_det'.ne_zero, hg]
  obtain ⟨ϖ, π, hϖ, hπ, -⟩ := Submodule.exists_units_maximalIdeal_smul_eq O K V
  obtain ⟨n, hn⟩ := Submodule.exists_smul_eq_zpow_smul (V' := V) hϖ hπ a
  rw [← ha]
  refine Subtype.ext ?_
  rw [SubMulAction.val_smul]
  -- `a L` and `L` are comparable, and have index zero.
  rcases le_total 0 n with h0 | h0
  · refine eq_of_le_of_not_lt ?_ fun hlt =>
      (lengthIndex_pos_of_lt K (IsLattice.fg K (L : Submodule O V)) hlt).ne' hidx
    simpa [hn] using Submodule.zpow_smul_le_zpow_smul hπ h0 (L : Submodule O V)
  · refine (eq_of_le_of_not_lt ?_ fun hlt =>
      (lengthIndex_pos_of_lt K (IsLattice.fg K (a • (L : Submodule O V))) hlt).ne' ?_).symm
    · simpa [hn] using Submodule.zpow_smul_le_zpow_smul hπ h0 (L : Submodule O V)
    · rw [← neg_lengthIndex, hidx, neg_zero]

/-- **A neighbour is determined by one vector.** In dimension at most two, two neighbours of the
class of `L` are equal as soon as their representatives between `𝔪 L` and `L` share a vector
outside `𝔪 L`. -/
theorem eq_of_mem_neighborEquiv (hV : finrank K V ≤ 2) {L : fullLattices O K V}
    {y z : (graph O K V).neighborSet (mk L)} {x : V}
    (hx : x ∉ maximalIdeal O • (L : Submodule O V)) (hy : x ∈ (neighborEquiv L y : Submodule O V))
    (hz : x ∈ (neighborEquiv L z : Submodule O V)) : y = z := by
  refine (neighborEquiv L).injective (Subtype.ext (by_contra fun hne => hx ?_))
  obtain ⟨e, f, hef⟩ := Submodule.IsFullLattice.exists_span_pair_eq K (L : Submodule O V) hV
  exact IsLocalRing.inf_le_maximalIdeal_smul hef (neighborEquiv L y).property.1.le
    (neighborEquiv L y).property.2 (neighborEquiv L z).property.1.le
    (neighborEquiv L z).property.2 hne ⟨hy, hz⟩

/-- The representative between `𝔪 L` and `L` of the class of a full lattice `M` between them
is `M`. -/
theorem coe_neighborEquiv_mk {L M : fullLattices O K V}
    (h₁ : maximalIdeal O • (L : Submodule O V) < M) (h₂ : (M : Submodule O V) < L) :
    (neighborEquiv L ⟨mk M, graph_adj_mk_of_lt h₁ h₂⟩ : Submodule O V) = M :=
  congrArg Subtype.val ((neighborEquiv L).eq_symm_apply.1 (Subtype.ext
    (coe_neighborEquiv_symm_apply L ⟨M, h₁, h₂⟩).symm) :
      neighborEquiv L ⟨mk M, graph_adj_mk_of_lt h₁ h₂⟩ = ⟨M, h₁, h₂⟩)

section Standard

variable {ι : Type*} [Finite ι]

variable (O K ι) in
omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- The **standard lattice** of `ι → K`: the vectors with coordinates in `O`. -/
noncomputable def stdLattice : fullLattices O K (ι → K) :=
  ⟨span O (Set.range (Pi.basisFun K ι)), mem_fullLattices.2 inferInstance⟩

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- A vector lies in the standard lattice exactly when its coordinates lie in `O`. -/
@[simp]
theorem mem_stdLattice {x : ι → K} :
    x ∈ (stdLattice O K ι : Submodule O (ι → K)) ↔ ∃ v : ι → O, algebraMap O K ∘ v = x := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain _
  rw [stdLattice, Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range]
  exact ⟨fun h => ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩,
    fun ⟨v, hv⟩ i => ⟨v i, congrFun hv i⟩⟩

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

end Standard

section SpecialLinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
/-- An element of `SL_ι(O)` acts on vectors with coordinates in `O` through its matrix over `O`. -/
private theorem toLin'_map_algebraMap_comp (g : SpecialLinearGroup ι O) (v : ι → O) :
    SpecialLinearGroup.toLin' (SpecialLinearGroup.map (algebraMap O K) g) (algebraMap O K ∘ v) =
      algebraMap O K ∘ (g • v) := by
  rw [SpecialLinearGroup.toLin'_apply]
  exact funext fun i => ((algebraMap O K).map_mulVec (g : Matrix ι ι O) v i).symm

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **The stabilizer of the standard lattice** in `SL_ι(K)` is `SL_ι(O)`. -/
theorem toLin'_smul_stdLattice_eq_iff {g : SpecialLinearGroup ι K} :
    SpecialLinearGroup.toLin' g • stdLattice O K ι = stdLattice O K ι ↔
      g ∈ (SpecialLinearGroup.map (n := ι) (algebraMap O K)).range := by
  constructor
  · refine fun h => (SpecialLinearGroup.mem_range_map_iff
      (IsFractionRing.injective O K) g).2 fun i j => ?_
    -- The `j`-th column of `g` is the image of a standard basis vector.
    have hj : Pi.single j 1 ∈ (stdLattice O K ι : Submodule O (ι → K)) :=
      mem_stdLattice.2 ⟨Pi.single j 1, funext fun k => by
        rw [Function.comp_apply, Pi.apply_single (fun _ => algebraMap O K) (fun _ => map_zero _),
          map_one]⟩
    have hg := Submodule.smul_mem_pointwise_smul _ (SpecialLinearGroup.toLin' g) _ hj
    rw [← fullLattices.val_linearEquiv_smul, h, mem_stdLattice] at hg
    obtain ⟨v, hv⟩ := hg
    refine ⟨v i, (congrFun hv i).trans ?_⟩
    rw [LinearEquiv.smul_def, SpecialLinearGroup.toLin'_apply, mulVec_single_one, col_apply]
  · have hle (g : SpecialLinearGroup ι O) :
        SpecialLinearGroup.toLin' (SpecialLinearGroup.map (algebraMap O K) g) •
          (stdLattice O K ι : Submodule O (ι → K)) ≤ stdLattice O K ι := by
      intro x hx
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := mem_stdLattice.1 hy
      exact mem_stdLattice.2 ⟨g • v, (toLin'_map_algebraMap_comp g v).symm⟩
    rintro ⟨g, rfl⟩
    refine Subtype.ext (MulAction.mem_stabilizer_iff.1
      (Submodule.mem_stabilizer_iff_smul_le.2 ⟨hle g, ?_⟩))
    simpa only [map_inv] using hle g⁻¹

/-- The stabilizer in `SL_ι(K)` of the class of the standard lattice is `SL_ι(O)`. -/
theorem toLin'_smul_mk_stdLattice_eq_iff {g : SpecialLinearGroup ι K} :
    SpecialLinearGroup.toLin' g • mk (stdLattice O K ι) = mk (stdLattice O K ι) ↔
      g ∈ (SpecialLinearGroup.map (n := ι) (algebraMap O K)).range := by
  rw [smul_mk_eq_self_iff, toLin'_smul_stdLattice_eq_iff]
  rw [SpecialLinearGroup.toLin'_to_linearMap, det_mulVecLin, g.det_coe, map_one, WithZero.log_one]

/-! ### The neighbour `diag(1, π) L` of the standard vertex -/

section ScaleSnd

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [Algebra O K] [CommRing O]

/-- The automorphism `diag(1, π)` of `K²`, which scales the second coordinate by `π`. -/
def scaleSnd (π : Kˣ) : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit ((![1, π] : Fin 2 → Kˣ) i)

@[simp]
theorem scaleSnd_apply (π : Kˣ) (x : Fin 2 → K) : scaleSnd π x = ![x 0, π * x 1] := by
  ext i
  fin_cases i <;> simp [scaleSnd, LinearEquiv.smulOfUnit, Units.smul_def]

/-- The action of `SL₂(K)` on `K²` turns `Matrix.SpecialLinearGroup.conjDiagonal π` into
conjugation by `diag(1, π)`. -/
theorem toLin'_conjDiagonal (π : Kˣ) (g : SL(2, K)) :
    SpecialLinearGroup.toLin' (SpecialLinearGroup.conjDiagonal π g) =
      scaleSnd π * SpecialLinearGroup.toLin' g * (scaleSnd π)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext x i
  fin_cases i <;>
    simp [SpecialLinearGroup.toLin'_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply] <;> field_simp

end ScaleSnd

/-- For a uniformizer `π`, the class of `diag(1, π)` times the standard lattice of `K²` is a
neighbour of the class of the standard lattice. -/
theorem graph_adj_mk_stdLattice_scaleSnd {ϖ : O} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : algebraMap O K ϖ = π) :
    (graph O K (Fin 2 → K)).Adj (mk (stdLattice O K (Fin 2)))
      (scaleSnd π • mk (stdLattice O K (Fin 2))) := by
  rw [smul_mk]
  have hmem {v : Fin 2 → O} :
      algebraMap O K ∘ v ∈ ((scaleSnd π • stdLattice O K (Fin 2) : fullLattices O K _) :
        Submodule O (Fin 2 → K)) ↔ ϖ ∣ v 1 := by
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
  (rfl)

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
  -- Translate the representative `M` of `y` by `g`, which fixes the standard lattice `L`.
  set L := stdLattice O K (Fin 2)
  set g' := SpecialLinearGroup.toLin' (SpecialLinearGroup.map (algebraMap O K) g)
  have hL : g' • (L : Submodule O (Fin 2 → K)) = L := by
    rw [← fullLattices.val_linearEquiv_smul, toLin'_smul_stdLattice_eq_iff.2 ⟨g, rfl⟩]
  obtain ⟨M, hM⟩ : ∃ M : fullLattices O K (Fin 2 → K),
      (M : Submodule O (Fin 2 → K)) = neighborEquiv L ⟨y, hy⟩ :=
    ⟨⟨_, mem_fullLattices.2 (Submodule.IsFullLattice.of_maximalIdeal_smul_le K
      (neighborEquiv L ⟨y, hy⟩).property.1.le (neighborEquiv L ⟨y, hy⟩).property.2.le)⟩, rfl⟩
  have hMy : mk M = y := (congrArg mk (Subtype.ext hM)).trans (mk_neighborEquiv_apply L ⟨y, hy⟩)
  have h₁ : maximalIdeal O • (L : Submodule O (Fin 2 → K)) < (g' • M : fullLattices O K _) := by
    rw [fullLattices.val_linearEquiv_smul, ← hL, Submodule.ideal_smul_pointwise_smul,
      Submodule.pointwise_smul_lt_pointwise_smul_iff, hM]
    exact (neighborEquiv L ⟨y, hy⟩).property.1
  have h₂ : ((g' • M : fullLattices O K _) : Submodule O (Fin 2 → K)) < L := by
    rw [fullLattices.val_linearEquiv_smul, ← hL, Submodule.pointwise_smul_lt_pointwise_smul_iff, hM]
    exact (neighborEquiv L ⟨y, hy⟩).property.2
  rw [← hMy, smul_mk]
  -- Both `g M` and the representative of `z` contain the vector `w`.
  refine congrArg Subtype.val (eq_of_mem_neighborEquiv (by simp)
    (mt algebraMap_comp_mem_maximalIdeal_smul_stdLattice.1 hw0)
    (y := ⟨mk (g' • M), graph_adj_mk_of_lt h₁ h₂⟩) (z := ⟨z, hz⟩) ?_ hw)
  rw [coe_neighborEquiv_mk h₁ h₂]
  have hgv : algebraMap O K ∘ (g • v) ∈ ((g' • M : fullLattices O K _) : Submodule O _) := by
    rw [← toLin'_map_algebraMap_comp, fullLattices.val_linearEquiv_smul, hM]
    exact Submodule.smul_mem_pointwise_smul _ g' _ hv
  have hdiff : algebraMap O K ∘ (w - g • v) ∈ maximalIdeal O • (L : Submodule O (Fin 2 → K)) := by
    refine algebraMap_comp_mem_maximalIdeal_smul_stdLattice.2 (funext fun i => ?_)
    have hi : residue O ((g • v) i) = residue O (w i) :=
      ((residue O).map_mulVec (g : Matrix (Fin 2) (Fin 2) O) v i).trans (congrFun hh i)
    simp [hi]
  convert add_mem hgv (h₁.le hdiff) using 1
  exact funext fun i => by simp

end SpecialLinear

end TauCeti.LatticeClass
