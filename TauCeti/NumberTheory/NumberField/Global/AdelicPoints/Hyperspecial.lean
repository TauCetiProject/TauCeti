/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ReductiveModel
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct.Independence

/-!
# Hyperspecial subgroups of the local points at almost all places

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a number
field, let `G = Spec H` be an affine group of finite type over `K`, and let `v` be a finite place. A
subgroup of `G(K_v)` is hyperspecial when it is the group of `𝒪_v`-points of a reductive model over
`𝒪_v` of the group `G` over `K_v`.

If `𝓗` is a reductive integral model of `G` away from `S`, then `𝓗(𝒪_v)` is hyperspecial for every
`v ∉ S`, because `𝒪_v ⊗ 𝓗` is a reductive model over `𝒪_v`. A connected reductive group over a
field `K` of characteristic zero has a reductive model away from some finite set of places, and any
two integral models have the same `𝒪_v`-points at almost all places. Hence the integral points of
*every* integral model, and the components of *every* compact open subgroup of `G(𝔸_{K,f})`, are
hyperspecial at almost all places. In particular a compact open subgroup of the form `∏_v K_v` has
`K_v` hyperspecial at almost all `v`, such subgroups exist, and by
`AdelicPoints.eventually_eq_of_productLevel` any two of them agree at almost all places. This is
what makes the unramified components of an automorphic representation independent of the choice of a
maximal compact subgroup, up to finitely many places.

## Main declarations

* `TauCeti.AdelicPoints.IsHyperspecial`: hyperspecial subgroups of `G(K_v)`.
* `TauCeti.AdelicPoints.IsHyperspecial.isOpen`, `TauCeti.AdelicPoints.IsHyperspecial.isCompact`,
  `TauCeti.AdelicPoints.IsHyperspecial.map_conj`: they are open, compact when `𝒪_v` is, and
  stable under conjugation.
* `TauCeti.AdelicPoints.isHyperspecial_comap_generalLinear`: an isomorphism of `G` with `GLₙ` over
  `K_v` gives a hyperspecial subgroup, the preimage of `GLₙ(𝒪_v)`.
* `TauCeti.IntegralModel.SIntegerModel.IsReductive.isHyperspecial_localPoints`: the integral points
  of a reductive model are hyperspecial.
* `TauCeti.IntegralModel.SIntegerModel.eventually_isHyperspecial_level`: the integral points of any
  model of a connected reductive group are hyperspecial at almost all places.
* `TauCeti.AdelicPoints.eventually_isHyperspecial_map_finiteLocalProjection`: so are the components
  of a compact open subgroup.
* `TauCeti.AdelicPoints.exists_productLevel_isHyperspecial`: compact open subgroups `∏_v K_v` with
  `K_v` hyperspecial at almost all places exist.

## References

* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.8.1.
-/

public section

open CategoryTheory Filter IsDedekindDomain TensorProduct

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]

namespace AdelicPoints

variable {v : HeightOneSpectrum R}

/-- A subgroup `P` of the local points `G(K_v)` is hyperspecial when it is the group of
`𝒪_v`-points of a reductive model over `𝒪_v` of the base change of `G` to `K_v`, the points
`Hom_K(H, K_v)` being identified with `Hom_{K_v}(K_v ⊗[K] H, K_v)`. -/
def IsHyperspecial (P : Subgroup (LocalPoints R K H v)) : Prop :=
  IntegralModel.IsHyperspecialSubgroup (v.adicCompletionIntegers K)
    (H := FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K)
      (FiniteTypeCommHopfAlgCat.of K H))
    (P.map (AlgHom.baseChangePointsMulEquiv (k := K) (K := v.adicCompletion K) (A := H)
      (R := v.adicCompletion K)).toMonoidHom)

/-- Unfolding lemma for `AdelicPoints.IsHyperspecial`. -/
theorem isHyperspecial_iff {P : Subgroup (LocalPoints R K H v)} :
    IsHyperspecial P ↔ IntegralModel.IsHyperspecialSubgroup (v.adicCompletionIntegers K)
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K)
        (FiniteTypeCommHopfAlgCat.of K H))
      (P.map (AlgHom.baseChangePointsMulEquiv (k := K) (K := v.adicCompletion K) (A := H)
        (R := v.adicCompletion K)).toMonoidHom) :=
  Iff.rfl

/-- Conjugates of hyperspecial subgroups are hyperspecial. -/
theorem IsHyperspecial.map_conj {P : Subgroup (LocalPoints R K H v)} (hP : IsHyperspecial P)
    (g : LocalPoints R K H v) : IsHyperspecial (P.map (MulAut.conj g).toMonoidHom) := by
  let e := AlgHom.baseChangePointsMulEquiv (k := K) (K := v.adicCompletion K) (A := H)
    (R := v.adicCompletion K)
  rw [isHyperspecial_iff] at hP ⊢
  convert hP.map_conj (e g) using 1
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext1 x
  exact (map_mul e _ _).trans (by
    rw [map_mul, map_inv]
    exact (MulAut.conj_apply (e g) (e x)).symm)

/-- A hyperspecial subgroup corresponds to the integral points of a smooth model. -/
private theorem IsHyperspecial.exists_preimage_eq {P : Subgroup (LocalPoints R K H v)}
    (hP : IsHyperspecial P) :
    ∃ 𝒢 : IntegralModel.SmoothModel (v.adicCompletionIntegers K) (v.adicCompletion K)
        (FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K)
          (FiniteTypeCommHopfAlgCat.of K H)),
      (P : Set (LocalPoints R K H v)) =
        (PointTopology.baseChangePointsContinuousMulEquiv (k := K) (K := v.adicCompletion K)
          (A := H) (R := v.adicCompletion K)).toHomeomorph ⁻¹'
            (𝒢.pointsIn (⊥ : Subalgebra (v.adicCompletionIntegers K) (v.adicCompletion K))) := by
  obtain ⟨𝒢, -, h𝒢⟩ := (IntegralModel.isHyperspecialSubgroup_iff _ _).1 (isHyperspecial_iff.1 hP)
  refine ⟨𝒢, ?_⟩
  rw [← 𝒢.integralPoints_eq_pointsIn_bot, h𝒢]
  ext g
  let e := AlgHom.baseChangePointsMulEquiv (k := K) (K := v.adicCompletion K) (A := H)
    (R := v.adicCompletion K)
  refine (Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective).symm.trans ?_
  exact iff_of_eq (congrArg (· ∈ P.map e.toMonoidHom)
    (PointTopology.baseChangePointsContinuousMulEquiv_apply (K := v.adicCompletion K) g).symm)

variable (K v) in
/-- The image of `𝒪_v` in `K_v`, as a set. -/
private theorem coe_bot_adicCompletionIntegers :
    ((⊥ : Subalgebra (v.adicCompletionIntegers K) (v.adicCompletion K)) :
      Set (v.adicCompletion K)) = v.adicCompletionIntegers K := by
  rw [Algebra.coe_bot]
  exact Subtype.range_coe

/-- Hyperspecial subgroups are open. -/
theorem IsHyperspecial.isOpen {P : Subgroup (LocalPoints R K H v)} (hP : IsHyperspecial P) :
    IsOpen (P : Set (LocalPoints R K H v)) := by
  obtain ⟨𝒢, h𝒢⟩ := hP.exists_preimage_eq
  rw [h𝒢, Homeomorph.isOpen_preimage]
  exact 𝒢.isOpen_pointsIn (coe_bot_adicCompletionIntegers K v ▸ Valued.isOpen_valuationSubring _)

/-- Hyperspecial subgroups are compact when `𝒪_v` is, for instance over a number field. -/
theorem IsHyperspecial.isCompact [CompactSpace (v.adicCompletionIntegers K)]
    {P : Subgroup (LocalPoints R K H v)} (hP : IsHyperspecial P) :
    IsCompact (P : Set (LocalPoints R K H v)) := by
  obtain ⟨𝒢, h𝒢⟩ := hP.exists_preimage_eq
  rw [h𝒢, Homeomorph.isCompact_preimage]
  exact 𝒢.isCompact_pointsIn
    (coe_bot_adicCompletionIntegers K v ▸ isCompact_iff_compactSpace.mpr inferInstance)

/-- **A splitting gives a hyperspecial subgroup.** For an isomorphism `φ` over `K_v` of `G` with
`GLₙ`, given on coordinate algebras by `e`, the subgroup `φ⁻¹(GLₙ(𝒪_v))` of `G(K_v)` is
hyperspecial. -/
theorem isHyperspecial_comap_generalLinear {n : ℕ}
    (e : GeneralLinear.finiteTypeCoordinateHopfAlgebra (v.adicCompletion K) n ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K)
        (FiniteTypeCommHopfAlgCat.of K H)) :
    IsHyperspecial (R := R) (((IntegralModel.SmoothModel.generalLinear (v.adicCompletionIntegers K)
        (v.adicCompletion K) n).integralPoints.comap
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.hom))).comap
        (AlgHom.baseChangePointsMulEquiv (k := K) (K := v.adicCompletion K) (A := H)
          (R := v.adicCompletion K)).toMonoidHom) := by
  rw [isHyperspecial_iff, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]
  exact (IntegralModel.SmoothModel.isHyperspecialSubgroup_generalLinear _ _ n).comap_mapDomain e

end AdelicPoints

namespace IntegralModel.SIntegerModel

open AdelicPoints

variable {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- An integral model with smooth coordinate algebra, as a smooth model of `G` over the
`S`-integers. -/
noncomputable def toSmoothModel (hM : Algebra.Smooth (S.integer K) M.coord) :
    SmoothModel (S.integer K) K (FiniteTypeCommHopfAlgCat.of K H) where
  coord := ⟨M.coord, have := M.finitePresentation
    inferInstanceAs (Algebra.FiniteType (S.integer K) M.coord)⟩
  smooth := hM
  genericFiberIso := ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk M.genericFiberEquiv)

/-- The coordinate algebra of the smooth model is that of the integral model. -/
@[simp]
theorem toSmoothModel_coord (hM : Algebra.Smooth (S.integer K) M.coord) :
    (M.toSmoothModel hM).coord = M.finiteTypeCoord :=
  ObjectProperty.FullSubcategory.ext M.finiteTypeCoord_obj.symm

/-- The points of the smooth model with values in `𝒪_v` are the integral points at `v`. -/
@[simp]
theorem pointsIn_toSmoothModel (hM : Algebra.Smooth (S.integer K) M.coord)
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (M.toSmoothModel hM).pointsIn (v.adicCompletionIntegersSubalgebra K hv) =
      M.localPoints v hv := by
  ext g
  rw [SmoothModel.mem_pointsIn_iff, mem_localPoints_iff]
  -- Both sides run over the coordinate algebra `M.coord`, with the same generic fibre map.
  exact forall_congr' fun _ ↦ v.mem_adicCompletionIntegersSubalgebra K hv

variable {M}

/-- **The integral points of a reductive model are hyperspecial** at every place outside `S`. -/
theorem IsReductive.isHyperspecial_localPoints (hM : M.IsReductive) {v : HeightOneSpectrum R}
    (hv : v ∉ S) : IsHyperspecial (M.localPoints v hv) := by
  let : Algebra (S.integer K) (v.adicCompletionIntegers K) :=
    ((algebraMap (S.integer K) (v.adicCompletion K)).codRestrict (v.adicCompletionIntegers K)
      fun x ↦ (v.mem_adicCompletionIntegersSubalgebra K hv).1
        ((v.adicCompletionIntegersSubalgebra K hv).algebraMap_mem x)).toAlgebra
  have : IsScalarTower (S.integer K) (v.adicCompletionIntegers K) (v.adicCompletion K) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have hrange : (IsScalarTower.toAlgHom (S.integer K) (v.adicCompletionIntegers K)
      (v.adicCompletion K)).range = v.adicCompletionIntegersSubalgebra K hv := by
    ext x
    simp
  have hsmooth := ((isReductive_iff M).1 hM).1
  rw [← M.pointsIn_toSmoothModel hsmooth hv, ← hrange]
  exact SmoothModel.isHyperspecialSubgroup_map_pointsIn_range _ _
    (M.toSmoothModel_coord hsmooth ▸ (isReductive_def M).1 hM)

/-- The restricting subgroup of a reductive model is hyperspecial at every place outside `S`. -/
theorem IsReductive.isHyperspecial_level (hM : M.IsReductive) {v : HeightOneSpectrum R}
    (hv : v ∉ S) : IsHyperspecial (M.level v) :=
  M.level_of_notMem hv ▸ hM.isHyperspecial_localPoints hv

/-- **The integral points of any model of a reductive group are hyperspecial at almost all places.**
Here `G` is a connected reductive group over `K` of characteristic zero, for instance over a number
field, and the integral model, defined away from a finite set of places, need not be reductive. -/
theorem eventually_isHyperspecial_level [CharZero K]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H))
    (M : SIntegerModel R K H S) (hS : S.Finite) :
    ∀ᶠ v in cofinite, IsHyperspecial (M.level v) := by
  obtain ⟨T, hT⟩ := exists_finset_forall_exists_isReductive (R := R) hH
  obtain ⟨N, hN⟩ := hT T subset_rfl
  filter_upwards [M.eventually_level_eq N hS T.finite_toSet,
    T.finite_toSet.eventually_cofinite_notMem] with v hv hvT
  exact hv ▸ hN.isHyperspecial_level hvT

end IntegralModel.SIntegerModel

namespace AdelicPoints

open IntegralModel

variable [CharZero K]

/-- **Compact open subgroups are hyperspecial at almost all places.** For a connected reductive
group `G` over `K` of characteristic zero, the component in `G(K_v)` of a compact open subgroup of
`G(𝔸_{K,f})` is hyperspecial at almost all places `v`. -/
theorem eventually_isHyperspecial_map_finiteLocalProjection
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H))
    {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, IsHyperspecial (U.map (finiteLocalProjection R K H v)) := by
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  filter_upwards [M.eventually_map_finiteLocalProjection_eq_level Set.finite_empty hUo hUc,
    SIntegerModel.eventually_isHyperspecial_level hH M Set.finite_empty] with v hU hM
  exact hU ▸ hM

/-- If the product level `∏_v U_v` of a connected reductive group is compact and open, then `U_v` is
hyperspecial at almost all places. -/
theorem eventually_isHyperspecial_of_productLevel
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H))
    {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (hUo : IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (productLevel U : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, IsHyperspecial (U v) := by
  simpa using eventually_isHyperspecial_map_finiteLocalProjection hH hUo hUc

/-- **Compact open subgroups `∏_v K_v` with `K_v` hyperspecial at almost all places exist**, for a
connected reductive group over `K` of characteristic zero with compact completed local integers, for
instance over a number field. Every factor `K_v` is compact and open. -/
theorem exists_productLevel_isHyperspecial
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H)) :
    ∃ U : ∀ v, Subgroup (LocalPoints R K H v),
      (∀ v, IsOpen (U v : Set (LocalPoints R K H v))) ∧
      (∀ v, IsCompact (U v : Set (LocalPoints R K H v))) ∧
      (∀ᶠ v in cofinite, IsHyperspecial (U v)) ∧
      IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)) ∧
      IsCompact (productLevel U : Set (FiniteAdelicPoints R K H)) := by
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  have hc v := M.isCompact_level v (Set.notMem_empty v)
  exact ⟨M.level, M.isOpen_level, hc,
    SIntegerModel.eventually_isHyperspecial_level hH M Set.finite_empty,
    M.isOpen_productLevel M.isOpen_level (.of_forall fun _ ↦ le_rfl),
    M.isCompact_productLevel Set.finite_empty hc (.of_forall fun _ ↦ le_rfl)⟩

end AdelicPoints

end TauCeti
