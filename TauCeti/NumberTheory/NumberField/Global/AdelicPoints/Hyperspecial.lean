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
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct.Independence

/-!
# Hyperspecial subgroups of the local points at almost all places

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a number
field, let `G = Spec H` be an affine group of finite type over `K`, and let `v` be a finite place. A
subgroup of `G(K_v)` is hyperspecial when it is the group of `𝒪_v`-points of a reductive model over
`𝒪_v` of the group `G` over `K_v`.

If `𝓗` is a reductive integral model of `G` away from `S`, then `𝓗(𝒪_v)` is hyperspecial for every
`v ∉ S`, because `𝒪_v ⊗ 𝓗` is a reductive model over `𝒪_v`. Any two integral models away from
finite sets of places have the same `𝒪_v`-points at almost all places. Hence, if `G` has a reductive
model away from some finite set of places, the integral points of *every* integral model away from a
finite set of places, and the components of *every* compact open subgroup of `G(𝔸_{K,f})`, are
hyperspecial at almost all places. This applies to `GLₙ` in every characteristic, and to every
connected reductive group when `K` has characteristic zero, since such a group has a reductive model
away from a finite set of places. In particular a compact open subgroup of the form `∏_v U_v` has
`U_v` hyperspecial at almost all `v`, and by `AdelicPoints.eventually_eq_of_productLevel` any two of
them agree at almost all places. Such subgroups exist when every `𝒪_v` is compact, for instance over
a number field. This is what makes the unramified components of an automorphic representation
independent of the choice of a maximal compact subgroup, up to finitely many places.

## Main declarations

* `TauCeti.AdelicPoints.IsHyperspecial`: hyperspecial subgroups of `G(K_v)`.
* `TauCeti.AdelicPoints.IsHyperspecial.isOpen`, `TauCeti.AdelicPoints.IsHyperspecial.isCompact`,
  `TauCeti.AdelicPoints.IsHyperspecial.map_conj`: they are open, compact when `𝒪_v` is, and
  stable under conjugation.
* `TauCeti.AdelicPoints.isHyperspecial_comap_mapDomain`: an isomorphism over `K_v` of `G` with a
  group `G'` pulls hyperspecial subgroups of `G'(K_v)` back to hyperspecial subgroups of `G(K_v)`.
* `TauCeti.AdelicPoints.isHyperspecial_comap_generalLinear`: an isomorphism of `G` with `GLₙ` over
  `K_v` gives a hyperspecial subgroup, the preimage of `GLₙ(𝒪_v)`.
* `TauCeti.IntegralModel.SIntegerModel.IsReductive.isHyperspecial_localPoints`: the integral points
  of a reductive model are hyperspecial.
* `TauCeti.IntegralModel.SIntegerModel.IsReductive.eventually_isHyperspecial_level`: if a group has
  a reductive model away from a finite set of places, then the integral points of any model away
  from a finite set of places are hyperspecial at almost all places. The lemmas
  `IsReductive.eventually_isHyperspecial_map_finiteLocalProjection`,
  `IsReductive.eventually_isHyperspecial_of_productLevel` and
  `IsReductive.exists_productLevel_isHyperspecial` are the corresponding statements on compact open
  subgroups.
* `TauCeti.IntegralModel.SIntegerModel.eventually_isHyperspecial_level`: the integral points of any
  model, away from a finite set of places, of a connected reductive group over `K` of characteristic
  zero are hyperspecial at almost all places.
* `TauCeti.AdelicPoints.eventually_isHyperspecial_map_finiteLocalProjection`: so are the components
  of a compact open subgroup.
* `TauCeti.AdelicPoints.exists_productLevel_isHyperspecial`: compact open subgroups `∏_v U_v` with
  `U_v` hyperspecial at almost all places exist when every `𝒪_v` is compact.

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
  rw [Subgroup.map_map_conj]
  exact hP.map_conj (e g)

omit [Algebra.FiniteType K H] in
/-- A subgroup of `G(K_v)` is the preimage of its image under the homeomorphism with the points of
the base change of `G` to `K_v`. -/
private theorem coe_eq_preimage_map (P : Subgroup (LocalPoints R K H v)) :
    (P : Set (LocalPoints R K H v)) =
      (PointTopology.baseChangePointsContinuousMulEquiv (k := K) (K := v.adicCompletion K)
        (A := H) (R := v.adicCompletion K)).toHomeomorph ⁻¹'
          (P.map (AlgHom.baseChangePointsMulEquiv (k := K) (K := v.adicCompletion K) (A := H)
            (R := v.adicCompletion K)).toMonoidHom) := by
  ext g
  simp [PointTopology.coe_baseChangeConvHomeomorph_symm]

/-- Hyperspecial subgroups are open. -/
theorem IsHyperspecial.isOpen {P : Subgroup (LocalPoints R K H v)} (hP : IsHyperspecial P) :
    IsOpen (P : Set (LocalPoints R K H v)) := by
  have hO : Set.range (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) =
      v.adicCompletionIntegers K := Set.ext fun _ ↦ by simp
  rw [coe_eq_preimage_map, Homeomorph.isOpen_preimage]
  exact (isHyperspecial_iff.1 hP).isOpen (hO ▸ Valued.isOpen_valuationSubring _)

/-- Hyperspecial subgroups are compact when `𝒪_v` is, for instance over a number field. -/
theorem IsHyperspecial.isCompact [CompactSpace (v.adicCompletionIntegers K)]
    {P : Subgroup (LocalPoints R K H v)} (hP : IsHyperspecial P) :
    IsCompact (P : Set (LocalPoints R K H v)) := by
  have hO : Set.range (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) =
      v.adicCompletionIntegers K := Set.ext fun _ ↦ by simp
  rw [coe_eq_preimage_map, Homeomorph.isCompact_preimage]
  exact (isHyperspecial_iff.1 hP).isCompact (hO ▸ isCompact_iff_compactSpace.2 inferInstance)

/-- **Hyperspecial subgroups are transported along isomorphisms over `K_v`.** For an isomorphism
`φ : G_{K_v} ≅ G'` over `K_v`, given on coordinate algebras by `e`, and a hyperspecial subgroup `P`
of `G'(K_v)`, the subgroup `φ⁻¹(P)` of `G(K_v)` is hyperspecial. -/
theorem isHyperspecial_comap_mapDomain
    {H' : FiniteTypeCommHopfAlgCat.{u, u} (v.adicCompletion K)}
    {P : Subgroup (WithConv (H' →ₐ[v.adicCompletion K] v.adicCompletion K))}
    (hP : IntegralModel.IsHyperspecialSubgroup (v.adicCompletionIntegers K) P)
    (e : H' ≅ FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K)
      (FiniteTypeCommHopfAlgCat.of K H)) :
    IsHyperspecial (R := R) ((P.comap
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.hom))).comap
        (AlgHom.baseChangePointsMulEquiv (k := K) (K := v.adicCompletion K) (A := H)
          (R := v.adicCompletion K)).toMonoidHom) := by
  rw [isHyperspecial_iff, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]
  exact hP.comap_mapDomain e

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
          (R := v.adicCompletion K)).toMonoidHom) :=
  isHyperspecial_comap_mapDomain
    (IntegralModel.SmoothModel.isHyperspecialSubgroup_generalLinear _ _ n) e

end AdelicPoints

namespace IntegralModel.SIntegerModel

open AdelicPoints

variable {S : Set (HeightOneSpectrum R)} {M : SIntegerModel R K H S}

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
  rw [← M.pointsIn_toSmoothModel_eq_localPoints hsmooth hv, ← hrange, isHyperspecial_iff]
  exact SmoothModel.isHyperspecialSubgroup_map_pointsIn_range _ _
    (M.toSmoothModel_coord hsmooth ▸ (isReductive_def M).1 hM)

/-- The restricting subgroup of a reductive model is hyperspecial at every place outside `S`. -/
theorem IsReductive.isHyperspecial_level (hM : M.IsReductive) {v : HeightOneSpectrum R}
    (hv : v ∉ S) : IsHyperspecial (M.level v) :=
  M.level_of_notMem hv ▸ hM.isHyperspecial_localPoints hv

/-- **The integral points of any model are hyperspecial at almost all places**, for a group `G` with
a reductive model `N` away from a finite set of places. The integral model `M`, defined away from a
finite set of places, need not be reductive. -/
theorem IsReductive.eventually_isHyperspecial_level {T : Set (HeightOneSpectrum R)}
    {N : SIntegerModel R K H T} (hN : N.IsReductive) (hT : T.Finite)
    (M : SIntegerModel R K H S) (hS : S.Finite) :
    ∀ᶠ v in cofinite, IsHyperspecial (M.level v) := by
  filter_upwards [M.eventually_level_eq N hS hT, hT.eventually_cofinite_notMem] with v hv hvT
  exact hv ▸ hN.isHyperspecial_level hvT

/-- **Compact open subgroups are hyperspecial at almost all places**, for a group `G` with a
reductive model away from a finite set of places: the component in `G(K_v)` of a compact open
subgroup of `G(𝔸_{K,f})` is hyperspecial at almost all places `v`. -/
theorem IsReductive.eventually_isHyperspecial_map_finiteLocalProjection (hM : M.IsReductive)
    (hS : S.Finite) {U : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, IsHyperspecial (U.map (finiteLocalProjection R K H v)) := by
  filter_upwards [M.eventually_map_finiteLocalProjection_eq_level hS hUo hUc,
    hM.eventually_isHyperspecial_level hS M hS] with v hU hv
  exact hU ▸ hv

/-- For a group with a reductive model away from a finite set of places, if the product level
`∏_v U_v` is compact and open, then `U_v` is hyperspecial at almost all places. -/
theorem IsReductive.eventually_isHyperspecial_of_productLevel (hM : M.IsReductive)
    (hS : S.Finite) {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (hUo : IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (productLevel U : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, IsHyperspecial (U v) := by
  simpa using hM.eventually_isHyperspecial_map_finiteLocalProjection hS hUo hUc

/-- **Compact open subgroups `∏_v U_v` with `U_v` hyperspecial at almost all places exist**, for a
group with a reductive model away from a finite set of places, when every `𝒪_v` is compact. Every
factor `U_v` is compact and open. -/
theorem IsReductive.exists_productLevel_isHyperspecial
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (hM : M.IsReductive) (hS : S.Finite) :
    ∃ U : ∀ v, Subgroup (LocalPoints R K H v),
      (∀ v, IsOpen (U v : Set (LocalPoints R K H v))) ∧
      (∀ v, IsCompact (U v : Set (LocalPoints R K H v))) ∧
      (∀ᶠ v in cofinite, IsHyperspecial (U v)) ∧
      IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)) ∧
      IsCompact (productLevel U : Set (FiniteAdelicPoints R K H)) := by
  obtain ⟨N⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  have hc v := N.isCompact_level v (Set.notMem_empty v)
  exact ⟨N.level, N.isOpen_level, hc,
    hM.eventually_isHyperspecial_level hS N Set.finite_empty,
    N.isOpen_productLevel N.isOpen_level (.of_forall fun _ ↦ le_rfl),
    N.isCompact_productLevel Set.finite_empty hc (.of_forall fun _ ↦ le_rfl)⟩

/-- **The integral points of any model of a reductive group are hyperspecial at almost all places.**
Here `G` is a connected reductive group over `K` of characteristic zero, for instance over a number
field, and the integral model, defined away from a finite set of places, need not be reductive. -/
theorem eventually_isHyperspecial_level [CharZero K]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H))
    (M : SIntegerModel R K H S) (hS : S.Finite) :
    ∀ᶠ v in cofinite, IsHyperspecial (M.level v) := by
  obtain ⟨T, hT⟩ := exists_finset_forall_exists_isReductive (R := R) hH
  obtain ⟨N, hN⟩ := hT T subset_rfl
  exact hN.eventually_isHyperspecial_level T.finite_toSet M hS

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
  obtain ⟨T, hT⟩ := SIntegerModel.exists_finset_forall_exists_isReductive (R := R) hH
  obtain ⟨N, hN⟩ := hT T subset_rfl
  exact hN.eventually_isHyperspecial_map_finiteLocalProjection T.finite_toSet hUo hUc

/-- If the product level `∏_v U_v` of a connected reductive group over `K` of characteristic zero is
compact and open, then `U_v` is hyperspecial at almost all places. -/
theorem eventually_isHyperspecial_of_productLevel
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H))
    {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (hUo : IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (productLevel U : Set (FiniteAdelicPoints R K H))) :
    ∀ᶠ v in cofinite, IsHyperspecial (U v) := by
  simpa using eventually_isHyperspecial_map_finiteLocalProjection hH hUo hUc

/-- **Compact open subgroups `∏_v U_v` with `U_v` hyperspecial at almost all places exist**, for a
connected reductive group over `K` of characteristic zero with compact completed local integers, for
instance over a number field. Every factor `U_v` is compact and open. -/
theorem exists_productLevel_isHyperspecial
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H)) :
    ∃ U : ∀ v, Subgroup (LocalPoints R K H v),
      (∀ v, IsOpen (U v : Set (LocalPoints R K H v))) ∧
      (∀ v, IsCompact (U v : Set (LocalPoints R K H v))) ∧
      (∀ᶠ v in cofinite, IsHyperspecial (U v)) ∧
      IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)) ∧
      IsCompact (productLevel U : Set (FiniteAdelicPoints R K H)) := by
  obtain ⟨T, hT⟩ := SIntegerModel.exists_finset_forall_exists_isReductive (R := R) hH
  obtain ⟨N, hN⟩ := hT T subset_rfl
  exact hN.exists_productLevel_isHyperspecial T.finite_toSet

end AdelicPoints

end TauCeti
