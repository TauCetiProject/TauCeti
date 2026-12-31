/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactExhaustion
import TauCeti.Topology.Algebra.Group.Baire
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Unipotent groups over local fields are unions of compact subgroups

Let `F` be a nonarchimedean local field of residue characteristic `p`, let `A` be a semiring in
which `p` is a unit, and let `U` be a unipotent group of finite type over `F`. Then `U(F)` is the
union of an increasing sequence of compact subgroups of pro-order invertible in `A`
(`TauCeti.HasUnitProOrder`). For the proof, `U` is a closed subgroup of a group of upper
unitriangular matrices, and conjugation by the powers of `diag(1, ϖ⁻¹, ϖ⁻², …)`, for a uniformizer
`ϖ`, contracts each such matrix into a given compact open pro-`p` subgroup of `GL_n(F)`.

No hypothesis of smoothness or connectedness is needed, and `F` may have positive characteristic.

## Main results

* `TauCeti.unipotentCommHopfAlgProperty.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq_top`:
  the statement for a unipotent group of finite type.
* `TauCeti.HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder_quotientPointsSubgroup_eq_iSup`:
  the statement for a unipotent closed subgroup of finite type of an affine group.
* `TauCeti.HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder_unipotentRadicalPoints_eq_iSup`:
  the statement for the unipotent radical of a closed subgroup, such as a parabolic subgroup.
* `TauCeti.exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup`:
  the statement for the unipotent radical `Matrix.unitriangularSubgroup b F` of a standard parabolic
  subgroup of `GL m F`, with subgroups that are also open in the radical.
* `MonoidHom.apply_eq_one_of_mem_quotientPointsSubgroup` and
  `MonoidHom.apply_eq_one_of_mem_unipotentRadicalPoints`: a homomorphism that is trivial on every
  compact subgroup is trivial on the rational points of each unipotent closed subgroup of finite
  type, and in particular of each unipotent radical.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 1.4.3.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 14.5.
-/

public section

open CategoryTheory Filter Topology WithConv
open scoped ValuativeRel TauCeti.PointTopology

namespace TauCeti

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {p : ℕ} [CharP 𝓀[F] p] {A : Type*} [Semiring A]

/-- A topological group with a closed embedding `f` in `GL n F`, whose image consists of upper
unitriangular matrices, is an increasing union of compact subgroups of pro-order invertible in `A`,
if the residue characteristic of `F` is a unit in `A`. -/
private theorem exists_monotone_compactSpace_of_forall_mem_upperUnitriangularGroup {Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] {n : ℕ} {f : Γ →* Matrix.GeneralLinearGroup (Fin n) F}
    (hf : IsClosedEmbedding f) (hfu : ∀ x, f x ∈ upperUnitriangularGroup (Fin n) F)
    (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup Γ, Monotone K ∧ ⨆ i, K i = ⊤ ∧
      ∀ i, CompactSpace (K i) ∧ HasUnitProOrder A (K i) := by
  -- Conjugation by the powers of `diag(1, ϖ⁻¹, ϖ⁻², …)` contracts the upper unitriangular group.
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (π : F) fun h ↦ hπ.ne_zero (Subtype.ext h)
  let s (i : Fin n) : Fˣ := (ϖ ^ (i : ℕ))⁻¹
  have hs ⦃i j : Fin n⦄ (hij : i < j) : IsTopologicallyNilpotent ((s i * (s j)⁻¹ : Fˣ) : F) := by
    have h : s i * (s j)⁻¹ = ϖ ^ ((j : ℕ) - i) := by
      rw [inv_inv, pow_sub _ (Fin.le_def.mp hij.le), mul_comm]
    rw [h, Units.val_pow_eq_pow_val, isTopologicallyNilpotent_pow_iff (Nat.sub_ne_zero_of_lt hij)]
    exact hπ.isTopologicallyNilpotent_coe
  obtain ⟨J, hJc, hJ⟩ := GeneralLinear.exists_openSubgroup_isCompact_isProP F (Fin n) p
  have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.mp hJc
  have : IsTopologicalGroup J := inferInstanceAs (IsTopologicalGroup J.toSubgroup)
  exact hf.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq_top (J := J.toSubgroup)
    (hJ.hasUnitProOrder hp) (t := Matrix.GeneralLinearGroup.diagonal s)
    fun x ↦ (tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup hs
      (hfu x)).eventually (J.isOpen.mem_nhds J.one_mem)

/-- **The rational points of a unipotent group of finite type over a nonarchimedean local field form
an increasing union of compact subgroups** of pro-order invertible in `A`, if the residue
characteristic of the field is a unit in `A`. -/
theorem unipotentCommHopfAlgProperty.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq_top
    {H : Type v} [CommRing H] [HopfAlgebra F H] [Algebra.FiniteType F H]
    (hH : unipotentCommHopfAlgProperty F (CommHopfAlgCat.of F H)) (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup (WithConv (H →ₐ[F] F)), Monotone K ∧ ⨆ i, K i = ⊤ ∧
      ∀ i, CompactSpace (K i) ∧ HasUnitProOrder A (K i) := by
  -- Realize `H` as a closed subgroup of the upper unitriangular group.
  obtain ⟨M, n, b, hb, hsurj⟩ := hH.exists_isUpperUnitriangular_coordinateBialgHom_surjective
  let e := GeneralLinear.pointsContinuousMulEquiv (k := F) (R := F) n
  let f : WithConv (H →ₐ[F] F) →* Matrix.GeneralLinearGroup (Fin n) F :=
    e.toMonoidHom.comp (BialgHom.mapDomain (Comodule.coordinateBialgHom (H := H) b))
  have hf : IsClosedEmbedding f :=
    -- The function underlying `f` is by definition the composite of the two underlying functions.
    e.toHomeomorph.isClosedEmbedding.comp (BialgHom.isClosedEmbedding_mapDomain_of_surjective hsurj)
  have hfu (x : WithConv (H →ₐ[F] F)) : f x ∈ upperUnitriangularGroup (Fin n) F := by
    have h : (f x : Matrix (Fin n) (Fin n) F) = (Comodule.coefficientMatrix b).map x.ofConv := by
      rw [← x.ofConv.pointsMulEquiv_comp_coordinateBialgHom b, ← BialgHom.mapDomain_apply,
        ← GeneralLinear.pointsContinuousMulEquiv_apply]
      -- `f` is by definition the composite of `e` and precomposition with the coordinate morphism.
      rfl
    rw [UpperUnitriangularGroup.mem_iff, h]
    exact hb.map x.ofConv
  exact exists_monotone_compactSpace_of_forall_mem_upperUnitriangularGroup hf hfu hp

/-- **The rational points of a unipotent closed subgroup form an increasing union of compact
subgroups.** Let `I` cut out a unipotent closed subgroup of finite type of an affine group `Spec H`
over a nonarchimedean local field `F` whose residue characteristic is a unit in `A`. Then its group
of rational points is the union of an increasing sequence of compact subgroups of `Spec H (F)` of
pro-order invertible in `A`. -/
theorem HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder_quotientPointsSubgroup_eq_iSup
    {H : _root_.CommHopfAlgCat.{v} F} {I : HopfIdeal F H}
    [Algebra.FiniteType F (CommHopfAlgCat.quotient H I)]
    (hI : unipotentCommHopfAlgProperty F (CommHopfAlgCat.quotient H I)) (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup (WithConv (H →ₐ[F] F)), Monotone K ∧
      CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of F F) = ⨆ i, K i ∧
      ∀ i, CompactSpace (K i) ∧ HasUnitProOrder A (K i) := by
  obtain ⟨K, hmono, hK, h⟩ :=
    unipotentCommHopfAlgProperty.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq_top
      (H := CommHopfAlgCat.quotient H I) hI hp
  let f := BialgHom.mapDomain (A := F) (CommHopfAlgCat.mkQuotient H I).hom
  have hf : Continuous f := BialgHom.continuous_mapDomain _
  refine ⟨fun i ↦ (K i).map f, fun i j hij ↦ Subgroup.map_mono (hmono hij), ?_, fun i ↦ ?_⟩
  · rw [← Subgroup.map_iSup, hK, ← MonoidHom.range_eq_map]
    exact SetLike.coe_injective (CommHopfAlgCat.range_mapDomain_mkQuotient H I).symm
  · have := (h i).1
    have hcont : Continuous (f.subgroupMap (K i)) :=
      (hf.comp continuous_subtypeVal).subtype_mk _
    exact ⟨(f.subgroupMap_surjective (K i)).compactSpace hcont,
      (h i).2.of_surjective _ hcont (f.subgroupMap_surjective (K i))⟩

/-- **The rational points of the unipotent radical `R_u(B)` of a closed subgroup `B` form an
increasing union of compact subgroups** of pro-order invertible in `A`, if the residue
characteristic of the nonarchimedean local field is a unit in `A`. For `B` a parabolic subgroup,
this is the hypothesis under which the Jacquet functor is exact. -/
theorem HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder_unipotentRadicalPoints_eq_iSup
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} (B : HopfIdeal F G) (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup (WithConv (G →ₐ[F] F)), Monotone K ∧ B.unipotentRadicalPoints = ⨆ i, K i ∧
      ∀ i, CompactSpace (K i) ∧ HasUnitProOrder A (K i) :=
  exists_monotone_compactSpace_hasUnitProOrder_quotientPointsSubgroup_eq_iSup
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      B.smoothUnipotent_unipotentRadical).2 hp

/-- A homomorphism on the rational points of an affine group over a nonarchimedean local field that
is trivial on every compact subgroup, such as an unramified character, is trivial on the rational
points of each unipotent closed subgroup of finite type. -/
theorem _root_.MonoidHom.apply_eq_one_of_mem_quotientPointsSubgroup {M : Type*} [Monoid M]
    {H : _root_.CommHopfAlgCat.{v} F} (χ : WithConv (H →ₐ[F] F) →* M)
    (hχ : ∀ K : Subgroup (WithConv (H →ₐ[F] F)), IsCompact (K : Set (WithConv (H →ₐ[F] F))) →
      ∀ g ∈ K, χ g = 1) {I : HopfIdeal F H} [Algebra.FiniteType F (CommHopfAlgCat.quotient H I)]
    (hI : unipotentCommHopfAlgProperty F (CommHopfAlgCat.quotient H I))
    {g : WithConv (H →ₐ[F] F)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of F F)) : χ g = 1 := by
  obtain ⟨K, -, hK, h⟩ :=
    HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder_quotientPointsSubgroup_eq_iSup hI
      (A := PUnit.{1}) (p := ringChar 𝓀[F]) (isUnit_of_subsingleton _)
  have hle : CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of F F) ≤ χ.ker :=
    hK ▸ iSup_le fun i g hg ↦ hχ (K i) (isCompact_iff_compactSpace.mpr (h i).1) g hg
  exact hle hg

/-- A homomorphism on the rational points of an affine group over a nonarchimedean local field that
is trivial on every compact subgroup, such as an unramified character, is trivial on the rational
points of the unipotent radical of each closed subgroup. -/
theorem _root_.MonoidHom.apply_eq_one_of_mem_unipotentRadicalPoints {M : Type*} [Monoid M]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} (χ : WithConv (G →ₐ[F] F) →* M)
    (hχ : ∀ K : Subgroup (WithConv (G →ₐ[F] F)), IsCompact (K : Set (WithConv (G →ₐ[F] F))) →
      ∀ g ∈ K, χ g = 1) (I : HopfIdeal F G) {g : WithConv (G →ₐ[F] F)}
    (hg : g ∈ I.unipotentRadicalPoints) : χ g = 1 :=
  χ.apply_eq_one_of_mem_quotientPointsSubgroup hχ
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      I.smoothUnipotent_unipotentRadical).2 hg

open Matrix in
/-- **The unipotent radical of a standard parabolic subgroup of `GL m F` is an increasing union of
compact open subgroups** of pro-order invertible in `A`, if the residue characteristic of the
nonarchimedean local field `F` is a unit in `A`. The subgroups `K i` are open in the unipotent
radical. -/
theorem exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup {α m : Type*}
    [LinearOrder α] [Fintype m] [DecidableEq m] (b : m → α) (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup (GL m F), Monotone K ∧ unitriangularSubgroup b F = ⨆ i, K i ∧
      ∀ i, IsOpen ((K i).subgroupOf (unitriangularSubgroup b F) :
          Set (unitriangularSubgroup b F)) ∧
        IsCompact (K i : Set (GL m F)) ∧ HasUnitProOrder A (K i) := by
  set N := unitriangularSubgroup b F
  have hcl : IsClosed (N : Set (GL m F)) := isClosed_unitriangularSubgroup
  -- After sorting the indices by `b`, the matrices in `N` are upper unitriangular.
  let e₀ := (Fintype.equivFin m).symm
  let σ := (Tuple.sort (b ∘ e₀)).trans e₀
  have hσ : Monotone (b ∘ σ) := Tuple.monotone_sort (b ∘ e₀)
  let e := GeneralLinearGroup.reindexContinuousMulEquiv F σ.symm
  let f : N →* GL (Fin (Fintype.card m)) F := (e : GL m F →* _).comp N.subtype
  obtain ⟨K, hK, htop, hKc⟩ := exists_monotone_compactSpace_of_forall_mem_upperUnitriangularGroup
    (f := f) (e.toHomeomorph.isClosedEmbedding.comp hcl.isClosedEmbedding_subtypeVal) (fun u ↦ by
      have hu := blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup b).1 u.property)
      rw [UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_def]
      have hfu (i j) : (f u : Matrix _ _ F) i j = (u : GL m F).val (σ i) (σ j) := by simp [f, e]
      exact ⟨fun i j hij ↦ (hfu i j).trans <|
          (hu _ _ (hσ hij.le)).trans (one_apply_ne (σ.injective.ne hij.ne')),
        fun i ↦ (hfu i i).trans ((hu _ _ le_rfl).trans (one_apply_eq _))⟩) hp
  -- One of the subgroups is open by the Baire category theorem, and so are the larger ones.
  obtain ⟨i₀, hi₀⟩ := Subgroup.exists_isOpen_of_iUnion_eq_univ
    (fun i ↦ (isCompact_iff_compactSpace.2 (hKc i).1).isClosed) (by
      rw [← Subgroup.coe_iSup_of_directed hK.directed_le, htop, Subgroup.coe_top])
  refine ⟨fun i ↦ (K (i + i₀)).map N.subtype, fun i j hij ↦ Subgroup.map_mono (hK (by omega)), ?_,
    fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← Subgroup.map_iSup, hK.iSup_nat_add, htop, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
    exact Subgroup.isOpen_mono (hK (Nat.le_add_left _ _)) hi₀
  · exact (isCompact_iff_compactSpace.2 (hKc _).1).image continuous_subtypeVal
  · exact (hKc _).2.of_surjective (N.subtype.subgroupMap _)
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
      (N.subtype.subgroupMap_surjective _)

end TauCeti
