/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Topology
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.GroupTheory.Index.Pi
import TauCeti.GroupTheory.Index.Supremum
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GaloisDescent
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Finiteness of the class number of a torus

Let `T` be a torus over a number field `F`, and let `U` be an open subgroup of the group
`T(𝔸_{F,f})` of finite adelic points. This file proves that the double coset space
`T(F) \ T(𝔸_{F,f}) / U` is finite. For `T = 𝔾ₘ` and `U` the group of everywhere integral units it
is the ideal class group of `F`.

The torus need not be split. Let `L / F` be a finite Galois extension splitting `T`, with group `G`.

* Over `L` the group `T(𝔸_{L,f})` is a finite power of the group of finite ideles of `L`. Let
  `W` be the subgroup of families of everywhere integral units. The finiteness of the class group of
  `L` says that `T(L) W` has finite index, and Dirichlet's unit theorem says that `T(L) ⊓ W` is
  finitely generated.
* The group `W` is `G`-stable, although the splitting need not be `G`-equivariant: `W` contains
  every compact subgroup of `T(𝔸_{L,f})`, and `G` acts by continuous automorphisms.
* It follows from the finiteness of `G` that `T(L)^G W^G` has finite index in `T(𝔸_{L,f})^G`
  (`Subgroup.finiteIndex_comap_sup_comap_of_range_eq_fixedPoints`). By Galois descent for the finite
  adeles, `T(𝔸_{L,f})^G = T(𝔸_{F,f})` and `T(L)^G = T(F)`.
* The map `T(𝔸_{F,f}) → T(𝔸_{L,f})` is a closed embedding, so the preimage of `W` is compact, and an
  open subgroup `U` has finite index in it.

## Main results

* `TauCeti.AdelicPoints.finiteIndex_range_finiteDiagonal_sup`: for a torus `T` and an open subgroup
  `U` of `T(𝔸_{F,f})`, the subgroup `T(F) U` has finite index.
* `TauCeti.AdelicPoints.finite_doubleCosetQuotient_finiteDiagonal`: the double coset space
  `T(F) \ T(𝔸_{F,f}) / U` is finite.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 5.1, p. 19, for all linear algebraic groups.
* T. Ono, *Arithmetic of algebraic tori*, Ann. of Math. 74 (1961), 101–139.
-/

public section

open CategoryTheory IsDedekindDomain NumberField Topology WithConv
open TauCeti.GlobalNumberFields TauCeti.PointTopology TauCeti.SplitTorus
open scoped TensorProduct

universe u

namespace TauCeti.AdelicPoints

noncomputable section

/-! ### Families of finite ideles -/

section Families

open FiniteAdeleRing

variable (L σ : Type*) [Field L] [NumberField L]

/-- The families of everywhere integral units. -/
private def integralFamilies : Subgroup (σ → (FiniteAdeleRing (𝓞 L) L)ˣ) :=
  .pi .univ fun _ ↦ integralUnits (𝓞 L) L

/-- The families of principal finite ideles. -/
private def principalFamilies : Subgroup (σ → (FiniteAdeleRing (𝓞 L) L)ˣ) :=
  .pi .univ fun _ ↦ (unitEmbedding (𝓞 L) L).range

private theorem isCompact_integralFamilies :
    IsCompact (integralFamilies L σ : Set (σ → (FiniteAdeleRing (𝓞 L) L)ˣ)) :=
  isCompact_univ_pi fun _ ↦ isCompact_integralUnits _ _

variable {L σ} in
/-- The families of everywhere integral units contain every compact subgroup. -/
private theorem le_integralFamilies {V : Subgroup (σ → (FiniteAdeleRing (𝓞 L) L)ˣ)}
    (hV : IsCompact (V : Set (σ → (FiniteAdeleRing (𝓞 L) L)ˣ))) : V ≤ integralFamilies L σ :=
  fun _ hx i _ ↦ le_integralUnits_of_isCompact (H := V.map (Pi.evalMonoidHom _ i))
    (hV.image (continuous_apply i)) ⟨_, hx, rfl⟩

/-- Principal and everywhere integral families together have finite index, by finiteness of the
class group. -/
private theorem finiteIndex_principalFamilies_sup_integralFamilies [Finite σ] :
    (principalFamilies L σ ⊔ integralFamilies L σ).FiniteIndex := by
  rw [sup_comm, principalFamilies, integralFamilies, ← Subgroup.pi_sup]
  have := finiteIndex_integralUnits_sup_range_unitEmbedding (𝓞 L) L
  infer_instance

/-- The everywhere integral principal families form a finitely generated group, by Dirichlet's unit
theorem. -/
private theorem isMulFG_principalFamilies_inf_integralFamilies [Finite σ] :
    IsMulFG ↥(principalFamilies L σ ⊓ integralFamilies L σ) := by
  have : IsMulFG ↥((unitEmbedding (𝓞 L) L).range ⊓ integralUnits (𝓞 L) L) := by
    rw [← Subgroup.map_comap_eq, comap_unitEmbedding_integralUnits]
    infer_instance
  rw [principalFamilies, integralFamilies, ← Subgroup.pi_inf]
  exact (isMulFG_congr (Subgroup.piEquiv _)).2 inferInstance

end Families

/-! ### The class number of a torus split by a Galois extension -/

section Split

variable {F L H : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [CommRing H] [HopfAlgebra F H]

private local instance (priority := 50) : Algebra F (FiniteAdeleRing (𝓞 L) L) :=
  Algebra.compHom _ (algebraMap F L)

private local instance (priority := 50) : IsScalarTower F L (FiniteAdeleRing (𝓞 L) L) :=
  IsScalarTower.of_algebraMap_eq' rfl

variable {σ : Type*} (e : MonoidAlgebra L (Multiplicative (σ →₀ ℤ)) ≃ₐc[L] L ⊗[F] H)

/-- The subgroup of `G(𝔸_{L,f})` of families of everywhere integral units. -/
private def integralPoints : Subgroup (FiniteAdelicPointsOver F (𝓞 L) L H) :=
  (integralFamilies L σ).comap
    (pointsMulEquivOfSplitting (FiniteAdeleRing (𝓞 L) L) e).toMonoidHom

omit [NumberField F] in
/-- Rational points correspond to families of principal finite ideles. -/
private theorem range_finiteDiagonalOver_eq_comap :
    (finiteDiagonalOver F (𝓞 L) L H).range = (principalFamilies L σ).comap
      (pointsMulEquivOfSplitting (FiniteAdeleRing (𝓞 L) L) e).toMonoidHom := by
  let Φ := pointsMulEquivOfSplitting (FiniteAdeleRing (𝓞 L) L) e
  let Ψ := pointsMulEquivOfSplitting L e
  have h : Φ.toMonoidHom.comp (finiteDiagonalOver F (𝓞 L) L H) =
      (MonoidHom.piMap fun _ ↦ FiniteAdeleRing.unitEmbedding (𝓞 L) L).comp Ψ.toMonoidHom := by
    ext1 g
    funext i
    refine Eq.trans ?_ ((pointsMulEquivOfSplitting_mapValue e
      (Algebra.ofId L (FiniteAdeleRing (𝓞 L) L)) g i).trans <| Units.ext <| by simp [Ψ])
    simp [Φ, finiteDiagonalOver_def]
  calc (finiteDiagonalOver F (𝓞 L) L H).range
    _ = ((finiteDiagonalOver F (𝓞 L) L H).range.map Φ.toMonoidHom).comap Φ.toMonoidHom :=
      (Subgroup.comap_map_eq_self_of_injective Φ.injective _).symm
    _ = _ := by
      rw [← MonoidHom.range_comp, h, MonoidHom.range_comp_of_surjective _ _ Ψ.surjective,
        MonoidHom.range_piMap, principalFamilies]

omit [NumberField F] in
private theorem isCompact_integralPoints :
    IsCompact (integralPoints e : Set (FiniteAdelicPointsOver F (𝓞 L) L H)) :=
  (isHomeomorph_pointsMulEquivOfSplitting e).isClosedEmbedding.isCompact_preimage
    (isCompact_integralFamilies L σ)

omit [NumberField F] in
/-- The integral points contain every compact subgroup, so they are Galois-stable. -/
private theorem galoisAction_mem_integralPoints (s : L ≃ₐ[F] L)
    {x : FiniteAdelicPointsOver F (𝓞 L) L H} (hx : x ∈ integralPoints e) :
    finiteAdelicPointsGaloisAction F L H s x ∈ integralPoints e := by
  let f : FiniteAdelicPointsOver F (𝓞 L) L H →* (σ → (FiniteAdeleRing (𝓞 L) L)ˣ) :=
    (pointsMulEquivOfSplitting (FiniteAdeleRing (𝓞 L) L) e).toMonoidHom.comp
      (MulEquiv.toMonoidHom (finiteAdelicPointsGaloisAction F L H s))
  have hf : Continuous f := (isHomeomorph_pointsMulEquivOfSplitting e).continuous.comp
    (continuous_finiteAdelicPointsGaloisAction s)
  exact le_integralFamilies (V := (integralPoints e).map f)
    ((isCompact_integralPoints e).image hf) ⟨x, hx, rfl⟩

variable [IsGalois F L]

/-- For a torus split by `L`, the rational points and the points of `G(𝔸_{F,f})` that are integral
over `L` together have finite index. -/
private theorem finiteIndex_range_finiteDiagonal_sup_comap_integralPoints
    [Coalgebra.IsCocomm F H] [Finite σ] :
    ((finiteDiagonal (𝓞 F) F H).range ⊔
      (integralPoints e).comap (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H)).FiniteIndex := by
  have : FiniteDimensional F L := .of_restrictScalars_finite ℚ F L
  let Φ := pointsMulEquivOfSplitting (FiniteAdeleRing (𝓞 L) L) e
  have : ((finiteDiagonalOver F (𝓞 L) L H).range ⊔ integralPoints e).FiniteIndex := by
    have := finiteIndex_principalFamilies_sup_integralFamilies L σ
    rw [range_finiteDiagonalOver_eq_comap e, integralPoints,
      Subgroup.comap_sup_eq Φ.toMonoidHom _ _ Φ.surjective]
    infer_instance
  have hfg : IsMulFG ↥((finiteDiagonalOver F (𝓞 L) L H).range ⊓ integralPoints e) := by
    have := isMulFG_principalFamilies_inf_integralFamilies L σ
    rw [range_finiteDiagonalOver_eq_comap e, integralPoints, ← Subgroup.comap_inf]
    exact .of_injective _ (Φ.toMonoidHom.subgroupComap_injective _ Φ.injective)
  let := MulDistribMulAction.compHom (FiniteAdelicPointsOver F (𝓞 L) L H)
    (finiteAdelicPointsGaloisAction F L H)
  -- This is the definition of `MulDistribMulAction.compHom`.
  have hsmul (s : L ≃ₐ[F] L) (x : FiniteAdelicPointsOver F (𝓞 L) L H) :
      s • x = finiteAdelicPointsGaloisAction F L H s x := rfl
  have hrange : (finiteDiagonal (𝓞 F) F H).range = (finiteDiagonalOver F (𝓞 L) L H).range.comap
      (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H) := by
    ext x
    simpa only [MonoidHom.mem_range, Subgroup.mem_comap, MonoidHom.mem_mrange,
      Submonoid.mem_comap] using SetLike.ext_iff.1 (mrange_finiteDiagonal_eq_comap (L := L)) x
  rw [hrange]
  refine Subgroup.finiteIndex_comap_sup_comap_of_range_eq_fixedPoints (G := L ≃ₐ[F] L)
    ?_ (fun s x hx ↦ ?_) hfg ?_
  · rintro s _ ⟨g, rfl⟩
    rw [hsmul, finiteAdelicPointsGaloisAction_finiteDiagonalOver]
    exact ⟨_, rfl⟩
  · rw [hsmul]
    exact galoisAction_mem_integralPoints e s hx
  · ext x
    rw [MonoidHom.mem_range, ← MonoidHom.mem_mrange, mem_mrange_finiteAdelicPointsExtension_iff]
    simp only [FixedPoints.mem_subgroup, hsmul]

include e in
/-- For a torus split by `L`, the rational points and an open subgroup together have finite
index. -/
private theorem finiteIndex_range_finiteDiagonal_sup_of_split [Coalgebra.IsCocomm F H] [Finite σ]
    {U : Subgroup (FiniteAdelicPoints (𝓞 F) F H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F H))) :
    ((finiteDiagonal (𝓞 F) F H).range ⊔ U).FiniteIndex := by
  set D := (finiteDiagonal (𝓞 F) F H).range
  let V := (integralPoints e).comap (finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H)
  have hV : IsCompact (V : Set (FiniteAdelicPoints (𝓞 F) F H)) :=
    (isClosedEmbedding_finiteAdelicPointsExtension (𝓞 F) F (𝓞 L) L H).isCompact_preimage
      (isCompact_integralPoints e)
  have hDV : (D ⊔ V).index ≠ 0 :=
    (finiteIndex_range_finiteDiagonal_sup_comap_integralPoints e).index_ne_zero
  -- `U` has finite index in the compact group `V`, so `D ⊔ U` has finite index in `D ⊔ V`.
  have hUV : (D ⊔ U).relIndex V ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_left le_sup_right)
      (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hU hV)
  rw [← Subgroup.relIndex_sup_right] at hUV
  have hle : D ⊔ V ≤ V ⊔ (D ⊔ U) := sup_le (le_sup_left.trans le_sup_right) le_sup_left
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_top_right] at hDV ⊢
  exact Subgroup.relIndex_ne_zero_trans (mt (Subgroup.relIndex_eq_zero_of_le_right hle) hUV) hDV

end Split

/-! ### The class number of a torus -/

variable (R : Type*) {F : Type u} [CommRing R] [IsDedekindDomain R] [Algebra.IsIntegral ℤ R]
  [Field F] [NumberField F] [Algebra R F] [IsFractionRing R F] {T : FiniteTypeCommHopfAlgCat.{u} F}

/-- The case `R = 𝓞 F` of `finiteIndex_range_finiteDiagonal_sup`. -/
private theorem finiteIndex_range_finiteDiagonal_sup_ringOfIntegers
    (hT : torusCommHopfAlgProperty F T) {U : Subgroup (FiniteAdelicPoints (𝓞 F) F T.obj)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F T.obj))) :
    ((finiteDiagonal (𝓞 F) F T.obj).range ⊔ U).FiniteIndex := by
  have := hT.isCocomm
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_split
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff _ _).1 hL
  have : NumberField L := .of_module_finite F L
  exact finiteIndex_range_finiteDiagonal_sup_of_split (L := L) (CommHopfAlgCat.ofIso <|
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} L) (CommHopfAlgCat.{u} L)).mapIso i) hU

/-- **Finiteness of the class number of a torus**, as a statement about indices. For a torus `T`
over a number field `F` and an open subgroup `U` of `T(𝔸_{F,f})`, the subgroup `T(F) U` of
`T(𝔸_{F,f})` has finite index. The finite adeles are formed with a Dedekind domain `R` that is
integral over `ℤ` with fraction field `F`, such as `𝓞 F`, or `ℤ` for `F = ℚ`. -/
theorem finiteIndex_range_finiteDiagonal_sup (hT : torusCommHopfAlgProperty F T)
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

/-- **Finiteness of the class number of a torus.** For a torus `T` over a number field `F` and an
open subgroup `U` of `T(𝔸_{F,f})`, the double coset space `T(F) \ T(𝔸_{F,f}) / U` is finite. The
finite adeles are formed with a Dedekind domain `R` that is integral over `ℤ` with fraction field
`F`, such as `𝓞 F`, or `ℤ` for `F = ℚ`. -/
theorem finite_doubleCosetQuotient_finiteDiagonal (hT : torusCommHopfAlgProperty F T)
    {U : Subgroup (FiniteAdelicPoints R F T.obj)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F T.obj))) :
    Finite (DoubleCoset.Quotient ((finiteDiagonal R F T.obj).range :
      Set (FiniteAdelicPoints R F T.obj)) U) := by
  have := hT.isCocomm
  have := finiteIndex_range_finiteDiagonal_sup R hT hU
  exact Subgroup.finite_doubleCosetQuotient_of_finiteIndex_sup _ U

end

end TauCeti.AdelicPoints
