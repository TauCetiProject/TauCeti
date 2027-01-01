/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Topology
import TauCeti.Algebra.HopfAlgebra.GroupLike.FiniteGeneration
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.Index.MonoidHom
import TauCeti.GroupTheory.Index.Sup.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GaloisDescent
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Finiteness of the class number of a group of multiplicative type

Let `T` be a group of multiplicative type over a number field `F`, and let `U` be an open subgroup
of the group `T(𝔸_{F,f})` of finite adelic points. This file proves that the double coset space
`T(F) \ T(𝔸_{F,f}) / U` is finite. For `T = 𝔾ₘ` and `U` the group of everywhere integral units it is
the ideal class group of `F`.

The group `T` need be neither split nor connected: it can be any torus, a group of roots of unity,
or the center of a connected reductive group. Let `L / F` be a finite Galois extension over which
`T` becomes diagonalizable, with Galois group `G`, and let `X` be the group of characters of `T`
over `L`. It is finitely generated, and may have torsion.

* Over `L` the group `T(𝔸_{L,f})` is the group of homomorphisms from `X` to the finite ideles of
  `L`. Let `W` be the subgroup of homomorphisms with values in the everywhere integral units. The
  finiteness of the class group of `L` says that `T(L) W` has finite index, and Dirichlet's unit
  theorem says that `T(L) ⊓ W` is finitely generated. Here the torsion of `X` does no harm, since a
  finite idele of finite order is integral.
* The group `W` is `G`-stable: it contains every compact subgroup of `T(𝔸_{L,f})`, and `G` acts by
  continuous automorphisms.
* It follows from the finiteness of `G` that `T(L)^G W^G` has finite index in `T(𝔸_{L,f})^G`
  (`Subgroup.finiteIndex_comap_sup_comap_of_range_eq_fixedPoints`). By Galois descent for the finite
  adeles, `T(𝔸_{L,f})^G = T(𝔸_{F,f})` and `T(L)^G = T(F)`.
* The map `T(𝔸_{F,f}) → T(𝔸_{L,f})` is a closed embedding, so the preimage `V` of `W` is compact.
  For an open subgroup `U`, which need not be contained in `V`, it follows that `U ⊓ V` has finite
  index in `V`. Since `T(F) V` has finite index, so does `T(F) U`.

## Main results

* `TauCeti.AdelicPoints.finiteIndex_range_finiteDiagonal_sup`: for a group `T` of multiplicative
  type and an open subgroup `U` of `T(𝔸_{F,f})`, the subgroup `T(F) U` has finite index.
* `TauCeti.AdelicPoints.finite_doubleCosetQuotient_finiteDiagonal`: the double coset space
  `T(F) \ T(𝔸_{F,f}) / U` is finite.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 5.1, p. 19, for all linear algebraic groups.
* T. Ono, *Arithmetic of algebraic tori*, Ann. of Math. 74 (1961), 101–139, for tori.
-/

public section

open CategoryTheory IsDedekindDomain NumberField Topology WithConv
open TauCeti.GlobalNumberFields TauCeti.PointTopology
open scoped TensorProduct

universe u

namespace TauCeti.AdelicPoints

noncomputable section

/-! ### Homomorphisms into the finite ideles -/

section Ideles

open FiniteAdeleRing

variable (L M : Type*) [Field L] [NumberField L] [CommGroup M] [IsMulFG M]

/-- The homomorphisms from a finitely generated group into the finite ideles of `L` with principal
values and those with everywhere integral values together have finite index, by finiteness of the
class group. -/
private theorem finiteIndex_range_compHom_unitEmbedding_sup_integralUnits :
    ((MonoidHom.compHom (M := M) (unitEmbedding (𝓞 L) L)).range ⊔
      ⨅ x : M, (integralUnits (𝓞 L) L).comap (MonoidHom.eval x)).FiniteIndex := by
  have := finiteIndex_integralUnits_sup_range_unitEmbedding (𝓞 L) L
  rw [sup_comm] at this
  -- An idele of finite order is integral, because it generates a finite group.
  refine MonoidHom.finiteIndex_range_compHom_sup _ _ fun x hx ↦ ?_
  have : Finite (Subgroup.zpowers x) := finite_zpowers.2 hx
  exact le_integralUnits_of_isCompact (H := .zpowers x) (Set.toFinite _).isCompact
    (Subgroup.mem_zpowers x)

/-- The homomorphisms from a finitely generated group into the finite ideles of `L` with values that
are both principal and everywhere integral form a finitely generated group, by Dirichlet's unit
theorem. -/
private theorem isMulFG_range_compHom_unitEmbedding_inf_integralUnits :
    IsMulFG ↥((MonoidHom.compHom (M := M) (unitEmbedding (𝓞 L) L)).range ⊓
      ⨅ x : M, (integralUnits (𝓞 L) L).comap (MonoidHom.eval x)) := by
  have : IsMulFG ↥((unitEmbedding (𝓞 L) L).range ⊓ integralUnits (𝓞 L) L) := by
    rw [← Subgroup.map_comap_eq, comap_unitEmbedding_integralUnits]
    infer_instance
  exact MonoidHom.isMulFG_range_compHom_inf _ _

end Ideles

/-! ### The class number of a group split by a Galois extension -/

section Split

open MultiplicativeType

variable {F L H : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [CommRing H] [HopfAlgebra F H]

private local instance (priority := 50) : Algebra F (FiniteAdeleRing (𝓞 L) L) :=
  Algebra.compHom _ (algebraMap F L)

private local instance (priority := 50) : IsScalarTower F L (FiniteAdeleRing (𝓞 L) L) :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [NumberField F] [NumberField L] in
private theorem fg_characterGroup (hsplit : SplitsOver F L H) [Algebra.FiniteType F H] :
    Group.FG (CharacterGroup F L H) :=
  GroupLike.fg_of_finiteType_of_groupLikeSetSpan_eq_top L (L ⊗[F] H) inferInstance
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.2 hsplit)

/-- The homomorphism that sends a point of `T(𝔸_{L,f})` to its values at the characters over `L`. -/
private def characterValues (hsplit : SplitsOver F L H) :
    FiniteAdelicPointsOver F (𝓞 L) L H →* (CharacterGroup F L H →* (FiniteAdeleRing (𝓞 L) L)ˣ) :=
  (splitPointsMulEquiv (FiniteAdeleRing (𝓞 L) L) hsplit).toMonoidHom

omit [NumberField F] in
private theorem bijective_characterValues (hsplit : SplitsOver F L H) :
    Function.Bijective (characterValues hsplit) :=
  (splitPointsMulEquiv (FiniteAdeleRing (𝓞 L) L) hsplit).bijective

/-- The subgroup of `T(𝔸_{L,f})` of the points at which every character over `L` takes an everywhere
integral value. -/
private def integralPoints (hsplit : SplitsOver F L H) :
    Subgroup (FiniteAdelicPointsOver F (𝓞 L) L H) :=
  (⨅ χ : CharacterGroup F L H,
    (FiniteAdeleRing.integralUnits (𝓞 L) L).comap (MonoidHom.eval χ)).comap
      (characterValues hsplit)

omit [NumberField F] in
private theorem mem_integralPoints_iff (hsplit : SplitsOver F L H)
    {x : FiniteAdelicPointsOver F (𝓞 L) L H} :
    x ∈ integralPoints hsplit ↔
      ∀ χ, characterValues hsplit x χ ∈ FiniteAdeleRing.integralUnits (𝓞 L) L :=
  Subgroup.mem_iInf

omit [NumberField F] in
/-- Rational points correspond to homomorphisms with values in the principal finite ideles. -/
private theorem range_finiteDiagonalOver_eq_comap (hsplit : SplitsOver F L H) :
    (finiteDiagonalOver F (𝓞 L) L H).range =
      (MonoidHom.compHom (FiniteAdeleRing.unitEmbedding (𝓞 L) L)).range.comap
        (characterValues hsplit) := by
  let Ψ : WithConv (H →ₐ[F] L) →* (CharacterGroup F L H →* Lˣ) :=
    (splitPointsMulEquiv L hsplit).toMonoidHom
  have h : (characterValues hsplit).comp (finiteDiagonalOver F (𝓞 L) L H) =
      (MonoidHom.compHom (FiniteAdeleRing.unitEmbedding (𝓞 L) L)).comp Ψ := by
    ext1 g
    refine Eq.trans ?_ ((splitPointsMulEquiv_mapValue hsplit
      (Algebra.ofId L (FiniteAdeleRing (𝓞 L) L)) g).trans <|
        MonoidHom.ext fun χ ↦ Units.ext <| by simp [Ψ])
    simp [characterValues, finiteDiagonalOver_def]
  calc (finiteDiagonalOver F (𝓞 L) L H).range
    _ = ((finiteDiagonalOver F (𝓞 L) L H).range.map (characterValues hsplit)).comap
        (characterValues hsplit) :=
      (Subgroup.comap_map_eq_self_of_injective (bijective_characterValues hsplit).1 _).symm
    _ = _ := by
      rw [← MonoidHom.range_comp, h, MonoidHom.range_comp_of_surjective _ Ψ
        (splitPointsMulEquiv L hsplit).surjective]

omit [NumberField F] in
private theorem isCompact_integralPoints (hsplit : SplitsOver F L H) :
    IsCompact (integralPoints hsplit : Set (FiniteAdelicPointsOver F (𝓞 L) L H)) := by
  convert (isClosedEmbedding_splitPointsMulEquiv hsplit
    (FiniteAdeleRing (𝓞 L) L)).isCompact_preimage (isCompact_univ_pi fun _ ↦
      (isCompact_integralUnits (𝓞 L) L).image Units.continuous_val) using 1
  ext x
  simp only [SetLike.mem_coe, mem_integralPoints_iff, Set.mem_preimage, Set.mem_univ_pi]
  exact forall_congr' fun χ ↦ (Units.val_injective.mem_set_image).symm

omit [NumberField F] in
/-- The integral points contain every compact subgroup, so they are Galois-stable. -/
private theorem galoisAction_mem_integralPoints (hsplit : SplitsOver F L H)
    (s : L ≃ₐ[F] L) {x : FiniteAdelicPointsOver F (𝓞 L) L H} (hx : x ∈ integralPoints hsplit) :
    finiteAdelicPointsGaloisAction F L H s x ∈ integralPoints hsplit := by
  refine (mem_integralPoints_iff hsplit).2 fun χ ↦ ?_
  let f : FiniteAdelicPointsOver F (𝓞 L) L H →* (FiniteAdeleRing (𝓞 L) L)ˣ :=
    ((MonoidHom.eval χ).comp (characterValues hsplit)).comp
      (MulEquiv.toMonoidHom (finiteAdelicPointsGaloisAction F L H s))
  have hf : Continuous f := (continuous_splitPointsMulEquiv_apply _ hsplit χ).comp
    (continuous_finiteAdelicPointsGaloisAction s)
  exact le_integralUnits_of_isCompact (H := (integralPoints hsplit).map f)
    ((isCompact_integralPoints hsplit).image hf) ⟨x, hx, rfl⟩

variable [IsGalois F L]

/-- For a group `T` split by `L`, the rational points and the points of `T(𝔸_{F,f})` that are
integral over `L` together have finite index. -/
private theorem finiteIndex_range_finiteDiagonal_sup_comap_integralPoints
    (hsplit : SplitsOver F L H) [Coalgebra.IsCocomm F H] [Algebra.FiniteType F H] :
    ((finiteDiagonal (𝓞 F) F H).range ⊔
      (integralPoints hsplit).comap
        (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H)).FiniteIndex := by
  have : FiniteDimensional F L := .of_restrictScalars_finite ℚ F L
  have := fg_characterGroup hsplit
  have : ((finiteDiagonalOver F (𝓞 L) L H).range ⊔ integralPoints hsplit).FiniteIndex := by
    have := finiteIndex_range_compHom_unitEmbedding_sup_integralUnits L (CharacterGroup F L H)
    rw [range_finiteDiagonalOver_eq_comap hsplit, integralPoints,
      Subgroup.comap_sup_eq _ _ _ (bijective_characterValues hsplit).2]
    infer_instance
  have hfg : IsMulFG ↥((finiteDiagonalOver F (𝓞 L) L H).range ⊓ integralPoints hsplit) := by
    have := isMulFG_range_compHom_unitEmbedding_inf_integralUnits L (CharacterGroup F L H)
    rw [range_finiteDiagonalOver_eq_comap hsplit, integralPoints, ← Subgroup.comap_inf]
    exact .of_injective _ ((characterValues hsplit).subgroupComap_injective _
      (bijective_characterValues hsplit).1)
  let := MulDistribMulAction.compHom (FiniteAdelicPointsOver F (𝓞 L) L H)
    (finiteAdelicPointsGaloisAction F L H)
  -- This is the definition of `MulDistribMulAction.compHom`.
  have hsmul (s : L ≃ₐ[F] L) (x : FiniteAdelicPointsOver F (𝓞 L) L H) :
      s • x = finiteAdelicPointsGaloisAction F L H s x := rfl
  rw [range_finiteDiagonal_eq_comap (L := L)]
  refine Subgroup.finiteIndex_comap_sup_comap_of_range_eq_fixedPoints (G := L ≃ₐ[F] L)
    ?_ (fun s x hx ↦ ?_) hfg ?_
  · rintro s _ ⟨g, rfl⟩
    rw [hsmul, finiteAdelicPointsGaloisAction_finiteDiagonalOver]
    exact ⟨_, rfl⟩
  · rw [hsmul]
    exact galoisAction_mem_integralPoints hsplit s hx
  · ext x
    rw [MonoidHom.mem_range, ← MonoidHom.mem_mrange, mem_mrange_finiteAdelicPointsExtension_iff]
    simp only [FixedPoints.mem_subgroup, hsmul]

/-- For a group split by `L`, the rational points and an open subgroup together have finite
index. -/
private theorem finiteIndex_range_finiteDiagonal_sup_of_split
    (hsplit : SplitsOver F L H) [Coalgebra.IsCocomm F H] [Algebra.FiniteType F H]
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F H))) :
    ((finiteDiagonal (𝓞 F) F H).range ⊔ U).FiniteIndex := by
  set D := (finiteDiagonal (𝓞 F) F H).range
  let V := (integralPoints hsplit).comap (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H)
  have hV : IsCompact (V : Set (FiniteAdelicPoints (𝓞 F) F H)) :=
    (isClosedEmbedding_finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H).isCompact_preimage
      (isCompact_integralPoints hsplit)
  have : (D ⊔ V).FiniteIndex := finiteIndex_range_finiteDiagonal_sup_comap_integralPoints hsplit
  exact Subgroup.finiteIndex_sup_of_relIndex_ne_zero D
    (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hU hV)

end Split

/-! ### The class number of a group of multiplicative type -/

variable (R : Type*) {F : Type u} [CommRing R] [IsDedekindDomain R] [Algebra.IsIntegral ℤ R]
  [Field F] [NumberField F] [Algebra R F] [IsFractionRing R F] {T : FiniteTypeCommHopfAlgCat.{u} F}

/-- The case `R = 𝓞 F` of `finiteIndex_range_finiteDiagonal_sup`. -/
private theorem finiteIndex_range_finiteDiagonal_sup_ringOfIntegers
    (hT : multiplicativeTypeCommHopfAlgProperty F T)
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F T.obj)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F T.obj))) :
    ((finiteDiagonal (𝓞 F) F T.obj).range ⊔ U).FiniteIndex := by
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_groupLikeSpanned_baseChange
  have hsplit := MultiplicativeType.splitsOver_iff_groupLikeSpannedProperty_baseChange.2 hL
  have := hT.isCocomm
  have : NumberField L := .of_module_finite F L
  exact finiteIndex_range_finiteDiagonal_sup_of_split hsplit hU

/-- **Finiteness of the class number of a group of multiplicative type**, as a statement about
indices. For a group `T` of multiplicative type over a number field `F` and an open subgroup `U` of
`T(𝔸_{F,f})`, the subgroup `T(F) U` of `T(𝔸_{F,f})` has finite index. The finite adeles are formed
with a Dedekind domain `R` that is integral over `ℤ` with fraction field `F`, such as `𝓞 F`, or `ℤ`
for `F = ℚ`. -/
theorem finiteIndex_range_finiteDiagonal_sup (hT : multiplicativeTypeCommHopfAlgProperty F T)
    {U : Subgroup (FiniteAdelicPoints R F T.obj)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F T.obj))) :
    ((finiteDiagonal R F T.obj).range ⊔ U).FiniteIndex := by
  -- `R` is the ring of integers of `F`, so the finite adeles may be formed with `𝓞 F`.
  have : IsIntegralClosure R ℤ F := .of_isIntegrallyClosed R ℤ F
  let i : R ≃ₐ[ℤ] 𝓞 F := IsIntegralClosure.equiv ℤ R F (𝓞 F)
  let : Algebra R (𝓞 F) := i.toRingHom.toAlgebra
  have : IsScalarTower R (𝓞 F) F :=
    .of_algebraMap_eq fun r ↦ (IsIntegralClosure.algebraMap_equiv ℤ R F (𝓞 F) r).symm
  have : Algebra.IsIntegral R (𝓞 F) := .tower_top (R := ℤ)
  let j := finiteAdelicPointsExtensionContinuousMulEquiv R F T.obj (𝓞 F)
  have hU' : IsOpen (U.map j.toMulEquiv.toMonoidHom : Set (FiniteAdelicPoints (𝓞 F) F T.obj)) :=
    j.toHomeomorph.isOpenMap _ hU
  have h := finiteIndex_range_finiteDiagonal_sup_ringOfIntegers hT hU'
  have hj : (finiteDiagonal (𝓞 F) F T.obj).range =
      (finiteDiagonal R F T.obj).range.map j.toMulEquiv.toMonoidHom := by
    rw [MonoidHom.map_range]
    congr 1
    ext1 g
    exact (finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal g).symm
  rw [hj, ← Subgroup.map_sup] at h
  exact ⟨(Subgroup.index_map_equiv _ j.toMulEquiv).symm.trans_ne h.index_ne_zero⟩

/-- **Finiteness of the class number of a group of multiplicative type.** For a group `T` of
multiplicative type over a number field `F` and an open subgroup `U` of `T(𝔸_{F,f})`, the double
coset space `T(F) \ T(𝔸_{F,f}) / U` is finite. The finite adeles are formed with a Dedekind domain
`R` that is integral over `ℤ` with fraction field `F`, such as `𝓞 F`, or `ℤ` for `F = ℚ`. -/
theorem finite_doubleCosetQuotient_finiteDiagonal (hT : multiplicativeTypeCommHopfAlgProperty F T)
    {U : Subgroup (FiniteAdelicPoints R F T.obj)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F T.obj))) :
    Finite (DoubleCoset.Quotient ((finiteDiagonal R F T.obj).range :
      Set (FiniteAdelicPoints R F T.obj)) U) := by
  have := hT.isCocomm
  have := finiteIndex_range_finiteDiagonal_sup R hT hU
  exact Subgroup.finite_doubleCosetQuotient_of_finiteIndex_sup _ U

end

end TauCeti.AdelicPoints
