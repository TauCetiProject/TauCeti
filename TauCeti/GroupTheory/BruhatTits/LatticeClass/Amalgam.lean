/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PushoutI
public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Standard
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.DetSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.GTree.Amalgam
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.DoubleCoset
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Ihara's theorem: `SL₂(K)` and the unit-determinant subgroup `G₀` of `GL₂(K)` as amalgams

Let `O` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`, and let `G` be a
group acting on `K²` through a homomorphism `ρ` to `GL₂(K)` whose image contains `SL₂(K)` and
consists of matrices with determinant in `Oˣ`. Then `G` acts without inversion on the tree of
homothety classes of lattices in `K²`, and an edge of the tree is a fundamental domain. By Serre's
theorem `G` is therefore the amalgam of the stabilizers of two lattices `𝔪 L₀ ⊊ L₁ ⊊ L₀` over the
intersection of these stabilizers (`TauCeti.LatticeClass.pushoutI_lift_subtype_bijective`).

For the lattices `O²` and `α O² = O ⊕ ϖ O`, with `α = diag(1, ϖ)`, the stabilizers in `GL₂(K)` are
`GL₂(O)` and `α GL₂(O) α⁻¹`, the two groups `TauCeti.edgeVertexGroup O ϖ b`. They meet in the
Iwahori subgroup `I` of matrices in `GL₂(O)` which are upper triangular modulo `ϖ`. This gives

* `G₀ = GL₂(O) ∗_I α GL₂(O) α⁻¹` for the group `G₀` of matrices with determinant in `Oˣ`
  (`TauCeti.pushoutI_lift_edgeVertexGroup_detSubgroup_bijective`);
* `SL₂(K) = SL₂(O) ∗_{I ∩ SL₂(K)} α SL₂(O) α⁻¹`
  (`TauCeti.pushoutI_lift_edgeVertexGroup_specialLinearGroup_bijective`).

When `K` is a nonarchimedean local field the factors are compact and open. Such decompositions
reduce questions on smooth representations of `G₀` and `SL₂(K)` to compact groups.

The whole of `GL₂(K)` is not an amalgam of this kind: `(0 1; ϖ 0)` exchanges the two lattice
classes.

The amalgams are Mathlib's `Monoid.PushoutI`, indexed by `Bool` with `false` for `O²` and `true`
for `α O²`. The statements say that the canonical homomorphism from the amalgam is bijective; with
`Monoid.PushoutI.existsUnique_comp_eq_of_bijective_lift` this is the universal property of an
amalgam for the group itself.

## Main definitions

* `TauCeti.edgeVertexGroup`: the subgroups `GL₂(O)` and `α GL₂(O) α⁻¹` of `GL₂(K)`.

## Main results

* `TauCeti.LatticeClass.pushoutI_lift_subtype_bijective`: the amalgam decomposition attached to
  two adjacent lattices.
* `TauCeti.iInf_edgeVertexGroup`: `GL₂(O) ∩ α GL₂(O) α⁻¹` is the Iwahori subgroup.
* `TauCeti.comap_toGL_edgeVertexGroup_false`, `TauCeti.comap_toGL_edgeVertexGroup_true`: the
  vertex groups meet `SL₂(K)` in `SL₂(O)` and `α SL₂(O) α⁻¹`.
* `TauCeti.pushoutI_lift_comap_edgeVertexGroup_bijective`: the amalgam decomposition of a group
  between `SL₂(K)` and `G₀`.
* `TauCeti.pushoutI_lift_edgeVertexGroup_detSubgroup_bijective`,
  `TauCeti.pushoutI_lift_edgeVertexGroup_specialLinearGroup_bijective`: **Ihara's theorem** for `G₀`
  and for `SL₂(K)`.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter I, §4.1, Theorem 6, and Chapter II, §1.4,
  Theorem 3 and Corollary 1.
* Y. Ihara, *On discrete subgroups of the two by two projective linear group over `𝔭`-adic
  fields*, J. Math. Soc. Japan 18 (1966).
-/

public section

open Matrix Module MulAction
open scoped Pointwise MatrixGroups

namespace TauCeti

variable {O K : Type*} [CommRing O]

/-! ### The amalgam of the stabilizers of two adjacent lattices -/

namespace LatticeClass

variable [Field K] [Algebra O K] [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]

/-- **An edge of the tree of `K²` gives an amalgam.** Let `G` act on `K²` through `ρ`, by
automorphisms whose determinants have valuation zero, and suppose that every automorphism of
determinant one is in the image of `ρ`. Let `L₀` and `L₁` be lattices in `K²` whose classes are
adjacent, for instance `𝔪 L₀ ⊊ L₁ ⊊ L₀`, with stabilizers `C₀` and `C₁` in `G`. Then the canonical
homomorphism from the amalgamated product `C₀ ∗_{C₀ ∩ C₁} C₁` to `G` is bijective. -/
theorem pushoutI_lift_subtype_bijective {G : Type*} [Group G]
    {ρ : G →* (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)}
    (hdet : ∀ g, WithZero.log
      (Ring.ordFrac O (LinearMap.det (ρ g : (Fin 2 → K) →ₗ[K] (Fin 2 → K)))) = 0)
    (hSL : ∀ s : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      LinearMap.det (s : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) = 1 → s ∈ ρ.range)
    {L : Bool → fullLattices O K (Fin 2 → K)}
    (hL : (graph O K (Fin 2 → K)).Adj (mk (L false)) (mk (L true)))
    {C : Bool → Subgroup G} (hC : ∀ b g, g ∈ C b ↔ ρ g • L b = L b) :
    Function.Bijective (Monoid.PushoutI.lift (φ := fun b => Subgroup.inclusion (iInf_le C b))
      (fun b => (C b).subtype) (⨅ b, C b).subtype fun _ => rfl) := by
  -- The tree of lattice classes as a `G`-tree, and its edge from `[L₀]` to `[L₁]`.
  let T : GTree G := GTree.ofSimpleGraph (graph O K (Fin 2 → K)) (graph_isTree (by simp))
    ((toGraphIso O K (Fin 2 → K)).comp ρ) fun g v w hvw h _ =>
      not_adj_smul (by rw [hdet g, Int.cast_zero]) v (by
        rw [← h] at hvw
        exact (toGraphIso_apply _ v) ▸ hvw)
  let e : T.E := ⟨(mk (L false), mk (L true)), hL⟩
  have hsmul (g : G) (x : LatticeClass O K (Fin 2 → K)) :
      HSMul.hSMul (β := T.V) g x = ρ g • x :=
    (GTree.ofSimpleGraph_smul_vertex _ _ _ _ g x).trans (toGraphIso_apply (ρ g) x)
  have hsrc (d : T.E) : T.src d = d.fst := GTree.ofSimpleGraph_src _ _ _ _ d
  have htgt (d : T.E) : T.tgt d = d.snd := GTree.ofSimpleGraph_tgt _ _ _ _ d
  have hend (b : Bool) : T.endpoint e b = mk (L b) := by
    cases b
    exacts [hsrc e, htgt e]
  have hstab (b : Bool) : C b = stabilizer G (T.endpoint e b) := by
    ext g
    rw [mem_stabilizer_iff, hend, hsmul]
    exact (hC b g).trans (smul_mk_eq_self_iff (hdet g) (L b)).symm
  -- An element of `G` moving a vertex `x` as prescribed on an edge issuing from it.
  have htrans {x y z : LatticeClass O K (Fin 2 → K)} (hy : (graph O K (Fin 2 → K)).Adj x y)
      (hz : (graph O K (Fin 2 → K)).Adj x z) : ∃ g : G, ρ g • x = x ∧ ρ g • y = z := by
    obtain ⟨s, hs, hx, hyz⟩ := exists_det_eq_one_smul_eq_of_adj hy hz
    obtain ⟨g, rfl⟩ := hSL s hs
    exact ⟨g, hx, hyz⟩
  have hedge {d d' : T.E} (hd : T.src d' = T.src d) : ∃ g ∈ stabilizer G (T.src d), g • d = d' := by
    rw [hsrc, hsrc] at hd
    obtain ⟨g, hx, hyz⟩ := htrans d.adj (hd ▸ d'.adj)
    refine ⟨g, ?_, (GTree.ofSimpleGraph_smul_dart_eq_iff _ _ _ _ g d d').2 ⟨?_, ?_⟩⟩
    · rw [mem_stabilizer_iff, hsrc, hsmul, hx]
    · exact (congrArg _ (hsrc d)).trans
        ((hsmul g _).trans (hx.trans (hd.symm.trans (hsrc d').symm)))
    · exact (congrArg _ (htgt d)).trans ((hsmul g _).trans (hyz.trans (htgt d').symm))
  refine T.pushoutI_lift_bijective e _ (fun b => (C b).subtype_injective)
    (fun b => (C b).range_subtype.trans (hstab b)) ?_ (fun d hd => hedge hd) fun d hd => ?_
  · rw [Subgroup.range_subtype, iInf_bool_eq, hstab, hstab]
    ext g
    rw [Subgroup.mem_inf, and_comm]
    exact (GTree.ofSimpleGraph_smul_dart_eq_iff _ _ _ _ g e e).symm
  · have := hedge (d := T.rev e) (d' := d) (hd.trans (T.src_rev e).symm)
    rwa [T.src_rev] at this

end LatticeClass

/-! ### The two vertex groups of the standard edge -/

section VertexGroups

variable [CommRing K] [Algebra O K]

variable (O) in
/-- The two **vertex groups of the standard edge** of the tree of `K²`: the subgroup `GL₂(O)` of
`GL₂(K)` for `false`, and its conjugate `α GL₂(O) α⁻¹` by `α = diag(1, π)` for `true`. When `K` is
the fraction field of a discrete valuation ring `O` and `π` is a uniformizer of `O`, they are the
stabilizers of the adjacent lattices `O²` and `O ⊕ π O`. -/
def edgeVertexGroup (π : Kˣ) (b : Bool) : Subgroup (GL (Fin 2) K) :=
  cond b (MulAut.conj (GeneralLinearGroup.diagonal ![1, π])) 1 •
    (GeneralLinearGroup.map (algebraMap O K)).range

@[simp]
theorem edgeVertexGroup_false (π : Kˣ) :
    edgeVertexGroup O π false = (GeneralLinearGroup.map (algebraMap O K)).range :=
  one_smul _ _

@[simp]
theorem edgeVertexGroup_true (π : Kˣ) :
    edgeVertexGroup O π true = MulAut.conj (GeneralLinearGroup.diagonal ![1, π]) •
      (GeneralLinearGroup.map (algebraMap O K)).range :=
  (rfl)

variable (O) in
/-- The vertex groups of the standard edge consist of matrices whose determinant is a unit
of `O`. -/
theorem edgeVertexGroup_le_detSubgroup (π : Kˣ) (b : Bool) :
    edgeVertexGroup O π b ≤ detSubgroup (Fin 2) (Units.map (algebraMap O K : O →* K)).range := by
  have h : (GeneralLinearGroup.map (n := Fin 2) (algebraMap O K)).range ≤
      detSubgroup (Fin 2) (Units.map (algebraMap O K : O →* K)).range := by
    rintro _ ⟨g, rfl⟩
    exact (mem_detSubgroup _ _).2 ⟨GeneralLinearGroup.det g, (GeneralLinearGroup.map_det _ g).symm⟩
  cases b
  · rwa [edgeVertexGroup_false]
  · intro g hg
    rw [edgeVertexGroup_true, mem_conj_smul] at hg
    have := (mem_detSubgroup _ _).1 (h hg)
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm] at this
    exact (mem_detSubgroup _ _).2 this

variable [FaithfulSMul O K]

/-- **The vertex groups of the standard edge meet in the Iwahori subgroup**: a matrix in `GL₂(O)`
lies in `α GL₂(O) α⁻¹`, for `α = diag(1, ϖ)`, exactly when it is upper triangular modulo `ϖ`. -/
theorem iInf_edgeVertexGroup [IsLocalRing O] {ϖ : O} {π : Kˣ}
    (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) (hπ : algebraMap O K ϖ = π) :
    ⨅ b, edgeVertexGroup O π b =
      (iwahori (Fin 2) O).map (GeneralLinearGroup.map (algebraMap O K)) := by
  -- Conjugation by `diag(1, π)⁻¹` is conjugation by `diag(π, 1) = π diag(1, π)⁻¹`.
  have hconj (g : GL (Fin 2) K) :
      (GeneralLinearGroup.diagonal ![1, π])⁻¹ * g * GeneralLinearGroup.diagonal ![1, π] =
        GeneralLinearGroup.diagonal ![π, 1] * g * (GeneralLinearGroup.diagonal ![π, 1])⁻¹ := by
    have h : GeneralLinearGroup.diagonal ![π, 1] =
        GeneralLinearGroup.scalar (Fin 2) π * (GeneralLinearGroup.diagonal ![1, π])⁻¹ := by
      rw [scalar_mul_inv_diagGL]
      congr 1
      ext i
      fin_cases i <;> simp
    rw [h, _root_.mul_inv_rev, inv_inv, ← mul_assoc, eq_mul_inv_iff_mul_eq,
      ← GeneralLinearGroup.scalar_commute]
    simp only [mul_assoc]
  -- For `k ∈ GL₂(O)` the conjugate is integral exactly when `ϖ` divides the lower left entry.
  have hmem (k : GL (Fin 2) O) :
      GeneralLinearGroup.map (algebraMap O K) k ∈ edgeVertexGroup O π true ↔
        k ∈ iwahori (Fin 2) O := by
    rw [edgeVertexGroup_true, mem_conj_smul, hconj, MonoidHom.range_eq_map, ← GL2K0_top,
      diagGL_mul_map_mul_inv_mem_map_GL2K0_iff hπ, Ideal.mul_top, ← hϖ,
      mem_upperTriangularCongruenceSubgroup_iff]
    simp [Fin.forall_fin_two]
  ext g
  rw [iInf_bool_eq, Subgroup.mem_inf, edgeVertexGroup_false, Subgroup.mem_map]
  constructor
  · rintro ⟨h, k, rfl⟩
    exact ⟨k, (hmem k).1 h, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(hmem k).2 hk, k, rfl⟩

/-- The subgroup `GL₂(O)` of `GL₂(K)` meets `SL₂(K)` in `SL₂(O)`. -/
theorem comap_toGL_edgeVertexGroup_false (π : Kˣ) :
    (edgeVertexGroup O π false).comap SpecialLinearGroup.toGL =
      (SpecialLinearGroup.map (n := Fin 2) (algebraMap O K)).range := by
  rw [edgeVertexGroup_false,
    SpecialLinearGroup.comap_toGL_range_map (FaithfulSMul.algebraMap_injective O K)]

/-- The subgroup `α GL₂(O) α⁻¹` of `GL₂(K)`, for `α = diag(1, π)`, meets `SL₂(K)` in
`α SL₂(O) α⁻¹`. -/
theorem comap_toGL_edgeVertexGroup_true (π : Kˣ) :
    (edgeVertexGroup O π true).comap SpecialLinearGroup.toGL =
      (SpecialLinearGroup.map (n := Fin 2) (algebraMap O K)).range.map
        (SpecialLinearGroup.conjDiagonal π) := by
  have hconj (h : SL(2, K)) :
      SpecialLinearGroup.conjDiagonal π h ∈ (edgeVertexGroup O π true).comap
        SpecialLinearGroup.toGL ↔ h ∈ (SpecialLinearGroup.map (algebraMap O K)).range := by
    rw [← comap_toGL_edgeVertexGroup_false π, Subgroup.mem_comap, Subgroup.mem_comap,
      edgeVertexGroup_true, mem_conj_smul, edgeVertexGroup_false,
      SpecialLinearGroup.toGL_conjDiagonal]
    simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one]
  ext g
  refine ⟨fun hg => ?_, ?_⟩
  · have h := SpecialLinearGroup.conjDiagonal_conjDiagonal_inv π g
    exact ⟨_, (hconj _).1 (h.symm ▸ hg), h⟩
  · rintro ⟨h, hh, rfl⟩
    exact (hconj h).2 hh

/-- For a homomorphism `ρ : G → GL₂(K)`, the preimages in `G` of the two vertex groups of the
standard edge meet in the preimage of the Iwahori subgroup. -/
theorem iInf_comap_edgeVertexGroup [IsLocalRing O] {ϖ : O} {π : Kˣ}
    (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) (hπ : algebraMap O K ϖ = π)
    {G : Type*} [Group G] (ρ : G →* GL (Fin 2) K) :
    ⨅ b, (edgeVertexGroup O π b).comap ρ =
      ((iwahori (Fin 2) O).map (GeneralLinearGroup.map (algebraMap O K))).comap ρ := by
  rw [← Subgroup.comap_iInf, iInf_edgeVertexGroup hϖ hπ]

end VertexGroups

/-! ### Ihara's theorem -/

section Ihara

variable [Field K] [Algebra O K] [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Amalgam decomposition of a group between `SL₂(K)` and `G₀`.** Let `ϖ` be a uniformizer of `O`
with image `π` in `K`, and let `ρ : G → GL₂(K)` be a homomorphism whose image contains `SL₂(K)`
and consists of matrices with determinant in `Oˣ`. Then `G` is the amalgam of the preimages of
`GL₂(O)` and `α GL₂(O) α⁻¹`, for `α = diag(1, π)`, over their intersection. By
`TauCeti.iInf_comap_edgeVertexGroup` the intersection is the preimage of the Iwahori subgroup. -/
theorem pushoutI_lift_comap_edgeVertexGroup_bijective {ϖ : O} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : algebraMap O K ϖ = π) {G : Type*} [Group G] {ρ : G →* GL (Fin 2) K}
    (hSL : (SpecialLinearGroup.toGL (n := Fin 2) (R := K)).range ≤ ρ.range)
    (hdet : ρ.range ≤ detSubgroup (Fin 2) (Units.map (algebraMap O K : O →* K)).range) :
    Function.Bijective (Monoid.PushoutI.lift
      (φ := fun b => Subgroup.inclusion (iInf_le (fun b => (edgeVertexGroup O π b).comap ρ) b))
      (fun b => ((edgeVertexGroup O π b).comap ρ).subtype)
      (⨅ b, (edgeVertexGroup O π b).comap ρ).subtype fun _ => rfl) := by
  let τ : GL (Fin 2) K →* (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _).toMonoidHom.comp
      GeneralLinearGroup.toLin.toMonoidHom
  have hτ (g : GL (Fin 2) K) : LinearMap.det (τ g : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) =
      GeneralLinearGroup.det g := by
    simp [τ, LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap,
      GeneralLinearGroup.coe_toLin, GeneralLinearGroup.val_det_apply]
  have hα : τ (GeneralLinearGroup.diagonal ![1, π]) = scaleSnd π := (scaleSnd_def π).symm
  have hstd (g : GL (Fin 2) K) :
      τ g • LatticeClass.stdLattice O K (Fin 2) = LatticeClass.stdLattice O K (Fin 2) ↔
        g ∈ (GeneralLinearGroup.map (algebraMap O K)).range :=
    LatticeClass.generalLinearEquiv_smul_stdLattice_eq_iff
  refine LatticeClass.pushoutI_lift_subtype_bijective (O := O) (ρ := τ.comp ρ)
    (L := fun b => cond b (scaleSnd π) 1 • LatticeClass.stdLattice O K (Fin 2))
    (fun g => ?_) (fun s hs => ?_) ?_ fun b g => ?_
  · obtain ⟨u, hu⟩ := (mem_detSubgroup _ _).1 (hdet ⟨g, rfl⟩)
    rw [MonoidHom.comp_apply, hτ, ← hu]
    exact (congrArg _ (Ring.ordFrac_of_isUnit u.isUnit)).trans WithZero.log_one
  · obtain ⟨m, hms⟩ : ∃ m : SL(2, K), (m : Matrix (Fin 2) (Fin 2) K) =
        LinearMap.toMatrix' (s : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) :=
      ⟨⟨_, (LinearMap.det_toMatrix' _).trans hs⟩, rfl⟩
    obtain ⟨g, hg⟩ := hSL ⟨m, rfl⟩
    refine ⟨g, LinearEquiv.toLinearMap_injective ?_⟩
    have hm : τ (SpecialLinearGroup.toGL m) = SpecialLinearGroup.toLin' m :=
      SpecialLinearGroup.generalLinearEquiv_toLin_toGL m
    rw [MonoidHom.comp_apply, hg, hm, SpecialLinearGroup.toLin'_to_linearMap,
      hms, LinearMap.mulVecLin_toMatrix']
  · simpa [LatticeClass.smul_mk] using LatticeClass.graph_adj_mk_stdLattice_scaleSnd hϖ hπ
  · cases b
    · rw [Bool.cond_false, one_smul, Subgroup.mem_comap, edgeVertexGroup_false]
      exact (hstd (ρ g)).symm
    · rw [Bool.cond_true, ← hα, Subgroup.mem_comap, edgeVertexGroup_true, mem_conj_smul, ← hstd,
        ← inv_smul_eq_iff]
      simp only [MonoidHom.comp_apply, map_mul, map_inv, mul_smul]

/-- **Ihara's theorem for `G₀`.** Let `ϖ` be a uniformizer of `O` with image `π` in `K`. The group
`G₀` of matrices in `GL₂(K)` with determinant in `Oˣ` is the amalgam of `GL₂(O)` and
`α GL₂(O) α⁻¹`, for `α = diag(1, π)`, over their intersection, the Iwahori subgroup. -/
theorem pushoutI_lift_edgeVertexGroup_detSubgroup_bijective {ϖ : O} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : algebraMap O K ϖ = π) :
    Function.Bijective (Monoid.PushoutI.lift
      (φ := fun b => Subgroup.inclusion (iInf_le (fun b => (edgeVertexGroup O π b).subgroupOf
        (detSubgroup (Fin 2) (Units.map (algebraMap O K : O →* K)).range)) b))
      (fun b => ((edgeVertexGroup O π b).subgroupOf _).subtype)
      (⨅ b, (edgeVertexGroup O π b).subgroupOf _).subtype fun _ => rfl) := by
  refine pushoutI_lift_comap_edgeVertexGroup_bijective hϖ hπ (ρ := Subgroup.subtype _) ?_ ?_
  · rw [Subgroup.range_subtype]
    exact range_toGL_le_detSubgroup _ _
  · rw [Subgroup.range_subtype]

/-- **Ihara's theorem for `SL₂(K)`.** Let `ϖ` be a uniformizer of `O` with image `π` in `K`. The
group `SL₂(K)` is the amalgam of `SL₂(O)` and `α SL₂(O) α⁻¹`, for `α = diag(1, π)`, over their
intersection. -/
theorem pushoutI_lift_edgeVertexGroup_specialLinearGroup_bijective {ϖ : O} (hϖ : Irreducible ϖ)
    {π : Kˣ} (hπ : algebraMap O K ϖ = π) :
    Function.Bijective (Monoid.PushoutI.lift
      (φ := fun b => Subgroup.inclusion
        (iInf_le (fun b => (edgeVertexGroup O π b).comap SpecialLinearGroup.toGL) b))
      (fun b => ((edgeVertexGroup O π b).comap SpecialLinearGroup.toGL).subtype)
      (⨅ b, (edgeVertexGroup O π b).comap SpecialLinearGroup.toGL).subtype fun _ => rfl) :=
  pushoutI_lift_comap_edgeVertexGroup_bijective hϖ hπ le_rfl (range_toGL_le_detSubgroup _ _)

end Ihara

end TauCeti
