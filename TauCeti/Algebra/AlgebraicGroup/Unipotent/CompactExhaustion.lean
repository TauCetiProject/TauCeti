/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.PointTopology.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.ProP
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.Profinite.CompactExhaustion
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Unipotent groups over local fields are unions of compact subgroups

Let `F` be a nonarchimedean local field of residue characteristic `p`, and let `U` be a unipotent
algebraic group over `F`. Then `U(F)` is the union of an increasing sequence of compact subgroups,
which are pro-`p`, so their pro-orders are invertible in each ring in which `p` is a unit. Indeed
`U` is a closed subgroup of a group of upper unitriangular matrices, and conjugation by the powers
of `diag(1, ϖ⁻¹, ϖ⁻², …)`, for a uniformizer `ϖ`, contracts each such matrix into a given compact
open pro-`p` subgroup of `GL_n(F)`.

No hypothesis of smoothness or connectedness is needed, and `F` may have positive characteristic.

## Main results

* `TauCeti.unipotentCommHopfAlgProperty.exists_monotone_compactSpace_hasUnitProOrder`: the
  statement for a unipotent group.
* `TauCeti.HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder`: the statement for a unipotent
  closed subgroup of an affine group.
* `TauCeti.HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder_unipotentRadicalPoints`: the
  statement for the unipotent radical of a closed subgroup, such as a parabolic subgroup.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Proposition 1.4.3.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 14.5.
-/

public section

open CategoryTheory Filter Topology WithConv
open scoped ValuativeRel TauCeti.PointTopology

namespace TauCeti

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {p : ℕ} [CharP 𝓀[F] p] {A : Type*} [Semiring A]

/-- The group `GL_n(F)` over a nonarchimedean local field of residue characteristic `p` has a
compact open subgroup of pro-order invertible in each semiring in which `p` is a unit. -/
private theorem exists_openSubgroup_generalLinear (hp : IsUnit (p : A)) (n : ℕ) :
    ∃ J : OpenSubgroup (Matrix.GeneralLinearGroup (Fin n) F),
      CompactSpace J ∧ HasUnitProOrder A J := by
  obtain ⟨U, hUc, hU⟩ := HopfAlgebra.exists_openSubgroup_isCompact_isProP (E := F)
    (GeneralLinear.coordinateHopfAlgebra 𝒪[F] n) p
  let e := GeneralLinear.pointsContinuousMulEquiv (k := 𝒪[F]) (R := F) n
  have := isCompact_iff_compactSpace.mp hUc
  have : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  exact ⟨U.comap e.symm.toMonoidHom e.symm.continuous,
    isCompact_iff_compactSpace.mp (e.symm.toHomeomorph.isCompact_preimage.mpr hUc),
    (hU.hasUnitProOrder hp).comap hUc (f := e.symm.toMonoidHom) e.symm.toHomeomorph.isEmbedding⟩

/-- **The rational points of a unipotent group over a nonarchimedean local field form an increasing
union of compact subgroups** of pro-order invertible in `A`, if the residue characteristic of the
field is a unit in `A`. -/
theorem unipotentCommHopfAlgProperty.exists_monotone_compactSpace_hasUnitProOrder
    {H : Type u} [CommRing H] [HopfAlgebra F H] [Algebra.FiniteType F H]
    (hH : unipotentCommHopfAlgProperty F (CommHopfAlgCat.of F H)) (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup (WithConv (H →ₐ[F] F)), Monotone K ∧ ⨆ i, K i = ⊤ ∧
      ∀ i, CompactSpace (K i) ∧ HasUnitProOrder A (K i) := by
  -- Realize `H` as a closed subgroup of the upper unitriangular group.
  obtain ⟨M, m, b₀, hb₀⟩ := Comodule.exists_coordinateBialgHom_surjective (k := F) (H := H)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup F
  have : Module.Finite F M := .of_basis b₀
  obtain ⟨n, b, hb⟩ := hH.exists_basis_coefficientMatrix_isUpperUnitriangular (M := M)
  have hsurj := (Comodule.coordinateBialgHom_surjective_iff_of_bases b₀ b).mp hb₀
  let e := GeneralLinear.pointsContinuousMulEquiv (k := F) (R := F) n
  let f : WithConv (H →ₐ[F] F) →* Matrix.GeneralLinearGroup (Fin n) F :=
    e.toMonoidHom.comp (BialgHom.mapDomain (Comodule.coordinateBialgHom (H := H) b))
  have hf : IsClosedEmbedding f :=
    e.toHomeomorph.isClosedEmbedding.comp (BialgHom.isClosedEmbedding_mapDomain_of_surjective hsurj)
  have hfu (x : WithConv (H →ₐ[F] F)) : f x ∈ upperUnitriangularGroup (Fin n) F := by
    have h : (f x : Matrix (Fin n) (Fin n) F) = (Comodule.coefficientMatrix b).map x.ofConv := by
      rw [← x.ofConv.pointsMulEquiv_comp_coordinateBialgHom b, ← BialgHom.mapDomain_apply,
        ← GeneralLinear.pointsContinuousMulEquiv_apply]
      -- `f` is by definition the composite of `e` and precomposition with the coordinate morphism.
      rfl
    rw [UpperUnitriangularGroup.mem_iff, h]
    exact hb.map x.ofConv
  -- Conjugation by the powers of `diag(1, ϖ⁻¹, ϖ⁻², …)` contracts the upper unitriangular group.
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (π : F) fun h ↦ hπ.ne_zero (Subtype.ext h)
  let s (i : Fin n) : Fˣ := (ϖ ^ (i : ℕ))⁻¹
  have hs ⦃i j : Fin n⦄ (hij : i < j) : IsTopologicallyNilpotent ((s i * (s j)⁻¹ : Fˣ) : F) := by
    have h : s i * (s j)⁻¹ = ϖ ^ ((j : ℕ) - i) := by
      rw [inv_inv, pow_sub _ (Fin.le_def.mp hij.le), mul_comm]
    rw [h, Units.val_pow_eq_pow_val, isTopologicallyNilpotent_pow_iff (Nat.sub_ne_zero_of_lt hij)]
    exact hπ.isTopologicallyNilpotent_coe
  obtain ⟨J, hJc, hJ⟩ := exists_openSubgroup_generalLinear (F := F) hp n
  have : CompactSpace J.toSubgroup := hJc
  obtain ⟨K, hmono, hK, h⟩ := Subgroup.exists_monotone_compactSpace_hasUnitProOrder_iSup_eq
    (A := A) (U := ⊤) hf isClosed_univ (J := J.toSubgroup) hJ
    (t := Matrix.GeneralLinearGroup.diagonal s)
    fun x _ ↦ (tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup hs
      (hfu x)).eventually (J.isOpen.mem_nhds J.one_mem)
  exact ⟨K, hmono, hK.symm, h⟩

/-- **The rational points of a unipotent closed subgroup form an increasing union of compact
subgroups.** Let `I` cut out a unipotent closed subgroup of an affine group `Spec H` over a
nonarchimedean local field `F` whose residue characteristic is a unit in `A`. Then its group of
rational points is the union of an increasing sequence of compact subgroups of `Spec H (F)` of
pro-order invertible in `A`. -/
theorem HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder
    {H : _root_.CommHopfAlgCat.{u} F} [Algebra.FiniteType F H] {I : HopfIdeal F H}
    (hI : unipotentCommHopfAlgProperty F (CommHopfAlgCat.quotient H I)) (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup (WithConv (H →ₐ[F] F)), Monotone K ∧
      CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of F F) = ⨆ i, K i ∧
      ∀ i, CompactSpace (K i) ∧ HasUnitProOrder A (K i) := by
  obtain ⟨K, hmono, hK, h⟩ :=
    unipotentCommHopfAlgProperty.exists_monotone_compactSpace_hasUnitProOrder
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
theorem HopfIdeal.exists_monotone_compactSpace_hasUnitProOrder_unipotentRadicalPoints
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} (B : HopfIdeal F G) (hp : IsUnit (p : A)) :
    ∃ K : ℕ → Subgroup (WithConv (G →ₐ[F] F)), Monotone K ∧ B.unipotentRadicalPoints = ⨆ i, K i ∧
      ∀ i, CompactSpace (K i) ∧ HasUnitProOrder A (K i) :=
  exists_monotone_compactSpace_hasUnitProOrder
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      B.smoothUnipotent_unipotentRadical).2 hp

end TauCeti
