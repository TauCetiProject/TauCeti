/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ReductiveModel
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.Derived.Geometric
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.Image
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.ShortExact
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.SpreadingOut

/-!
# Integral points of the abelianization of a reductive group

Let `R` be a Dedekind domain with finite residue fields and fraction field `K` of characteristic
zero, for instance the ring of integers of a number field. Let `G` be a connected reductive group
over `K` with derived group `G^der`, and let `ν : G → D = G/G^der` be the quotient map onto the
abelianization. There is a finite set `B` of places such that `G` and `D` have reductive models over
the `B`-integers to which `ν` extends, and `ν : G(𝒪_v) → D(𝒪_v)` is surjective for every place
`v ∉ B`.

This is usually stated for groups `G` with simply connected derived group, for which
`G(K_v) → D(K_v)` is surjective at every finite place `v` too. Surjectivity on integral points at
almost all places only needs `G^der` to be connected and smooth. The same holds for every quotient
map `G → G'` with connected kernel, for instance for a z-extension.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive_surjective`: a
  quotient map `G → G'` with connected kernel, where `G` is reductive, extends to a smooth quotient
  map of reductive models away from a finite set of places, surjective on `𝒪_v`-points at every
  other place `v`.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive_abelianization`: the
  case of the abelianization `ν : G → G/G^der`.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_map_localPoints_eq_abelianization`: for
  a smooth connected group `G` and arbitrary integral models, `ν(G(𝒪_v)) = D(𝒪_v)` at almost all
  places.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Lemma 5.21(b), p. 61.
-/

public section

open CategoryTheory IsDedekindDomain IsLocalRing TensorProduct

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K]
  [∀ v : HeightOneSpectrum R, Finite (ResidueField (v.adicCompletionIntegers K))]
  {H : Type u} [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  {S S' : Set (HeightOneSpectrum R)}

namespace IntegralModel.SIntegerModel

variable (R) in
/-- **Quotient maps of reductive groups with connected kernel extend to reductive models, and are
surjective on integral points.** Let `G → G'` be a quotient map with connected kernel of affine
groups over `K`, with coordinate map `φ`, where `G` is connected reductive. There is a finite set
`B` of places such that for every `T ⊇ B` the groups `G` and `G'` have reductive models `M` and `N`
over the `T`-integers and `G → G'` extends to a smooth quotient map `M → N`, for which
`M(𝒪_v) → N(𝒪_v)` is surjective at every place `v ∉ T`. -/
theorem exists_finset_forall_exists_isReductive_surjective [CharZero K] {H' : Type u}
    [CommRing H'] [HopfAlgebra K H'] (hH : reductiveCommHopfAlgProperty K (.of K H))
    {φ : H' →ₐc[K] H}
    {C : CommHopfAlgCat.{u} K} {i : CommHopfAlgCat.of K H ⟶ C}
    (h : CommHopfAlgCat.IsShortExact (CommHopfAlgCat.ofHom φ) i)
    (hC : geometricallyConnectedCommHopfAlgProperty K C) :
    ∃ B : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (B : Set _) ⊆ T →
      ∃ (M : SIntegerModel R K H T) (N : SIntegerModel R K H' T), M.IsReductive ∧ N.IsReductive ∧
        ∃ F : N.coord →ₐc[T.integer K] M.coord,
          (∀ a, M.genericFiberEquiv (1 ⊗ₜ F a) = φ (N.genericFiberEquiv (1 ⊗ₜ a))) ∧
          F.toAlgHom.toRingHom.FaithfullyFlat ∧ F.toAlgHom.toRingHom.Smooth ∧
          ∀ (v : HeightOneSpectrum R) (hv : v ∉ T), Function.Surjective
            (BialgHom.mapDomain (A := v.adicCompletionIntegersSubalgebra K hv) F) := by
  classical
  have hφ : Function.Injective φ := h.faithfullyFlat.injective
  have : Algebra.FiniteType K H' :=
    _root_.CommHopfAlgCat.finiteType_of_injective (CommHopfAlgCat.ofHom φ) hφ
  have hH' : reductiveCommHopfAlgProperty K (.of K H') :=
    hH.of_injective (Q := .of K H') (CommHopfAlgCat.ofHom φ) hφ
  have : Algebra.FiniteType K C := .of_surjective i.hom.toAlgHom h.surjective
  have : Algebra.Smooth K C := HopfAlgebra.smooth_of_charZero K C
  -- Extend `G → G'` to reductive models over the `T₁`-integers, for a finite set `T₁`.
  obtain ⟨M₀⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  obtain ⟨N₀⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H') ∅
  obtain ⟨S₁, h₁⟩ := M₀.exists_finset_forall_isReductive_enlarge hH
  obtain ⟨S₂, h₂⟩ := N₀.exists_finset_forall_isReductive_enlarge hH'
  obtain ⟨S₃, h₃⟩ := M₀.exists_finset_existsUnique_bialgHom_enlarge N₀ φ
  let T₁ : Finset (HeightOneSpectrum R) := S₁ ∪ S₂ ∪ S₃
  have hT₁ := Set.integer_mono K (Set.empty_subset (T₁ : Set (HeightOneSpectrum R)))
  let := (Subalgebra.inclusion hT₁).toAlgebra
  have : IsScalarTower _ ((T₁ : Set (HeightOneSpectrum R)).integer K) K :=
    Subalgebra.inclusion.isScalarTower_right hT₁ K
  obtain ⟨F, hF, -⟩ := h₃ T₁ (Finset.coe_subset.mpr Finset.subset_union_right)
  have hM := h₁ T₁ (Finset.coe_subset.mpr
    (Finset.subset_union_left.trans Finset.subset_union_left))
  have hN := h₂ T₁ (Finset.coe_subset.mpr
    (Finset.subset_union_right.trans Finset.subset_union_left))
  -- After enlarging `T₁` this is a quotient map with smooth and fibrewise connected kernel.
  obtain ⟨S₄, h₄⟩ := (M₀.enlarge T₁).exists_finset_forall_isShortExact_enlarge (N₀.enlarge T₁)
    (F := CommHopfAlgCat.ofHom F) hF h hC
  refine ⟨T₁ ∪ S₄, fun T hT ↦ ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at hT
  let := (Subalgebra.inclusion (Set.integer_mono K hT.1)).toAlgebra
  have : IsScalarTower _ (T.integer K) K :=
    Subalgebra.inclusion.isScalarTower_right (Set.integer_mono K hT.1) K
  obtain ⟨C', i', hi', _, hC'⟩ := h₄ T hT.2
  exact ⟨_, _, hM.enlarge T, hN.enlarge T, _,
    enlarge_genericFiberEquiv_one_tmul_baseChangeMap _ _ hF T, hi'.faithfullyFlat,
    hi'.smooth_iff_algebraSmooth.mpr inferInstance,
    fun v hv ↦ hi'.mapDomain_surjective_adicCompletionIntegersSubalgebra hC' v hv⟩

variable (R) in
/-- **Integral lifting for the abelianization of a reductive group** (Milne, Lemma 5.21(b)). Let `G`
be a connected reductive group over `K`, and let `ν : G → D` be its abelianization: a quotient map
whose kernel is the derived group of `G`, for instance the projection `G → G/G^der`
(`CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient`). There is a finite set `B` of places such
that for every `T ⊇ B` the groups `G` and `D` have reductive models over the `T`-integers and `ν`
extends to a smooth quotient map between them, for which `ν : G(𝒪_v) → D(𝒪_v)` is surjective at
every place `v ∉ T`. -/
theorem exists_finset_forall_exists_isReductive_abelianization [CharZero K]
    (hH : reductiveCommHopfAlgProperty K (.of K H)) {D : CommHopfAlgCat.{u} K}
    {ν : D ⟶ CommHopfAlgCat.of K H} (hν : CommHopfAlgCat.IsShortExact ν
      (CommHopfAlgCat.mkQuotient _ (CommHopfAlgCat.derivedDefiningIdeal (CommHopfAlgCat.of K H)))) :
    ∃ B : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (B : Set _) ⊆ T →
      ∃ (M : SIntegerModel R K H T) (N : SIntegerModel R K D T), M.IsReductive ∧ N.IsReductive ∧
        ∃ F : N.coord →ₐc[T.integer K] M.coord,
          (∀ a, M.genericFiberEquiv (1 ⊗ₜ F a) = ν.hom (N.genericFiberEquiv (1 ⊗ₜ a))) ∧
          F.toAlgHom.toRingHom.FaithfullyFlat ∧ F.toAlgHom.toRingHom.Smooth ∧
          ∀ (v : HeightOneSpectrum R) (hv : v ∉ T), Function.Surjective
            (BialgHom.mapDomain (A := v.adicCompletionIntegersSubalgebra K hv) F) :=
  exists_finset_forall_exists_isReductive_surjective R hH hν hH.geometricallyConnected.derived

omit [Algebra.FiniteType K H] in
/-- **The abelianization is surjective on integral points at almost all places.** Let `G` be a
smooth connected affine group over `K`, for instance a connected reductive group, and let
`ν : G → D` be its abelianization, a quotient map whose kernel is the derived group of `G`. Let `M`
and `N` be arbitrary integral models of `G` and `D`. Then `ν` maps `M(𝒪_v)` onto `N(𝒪_v)` at all
places `v` outside `S`, `S'` and a finite set. -/
theorem exists_finset_forall_map_localPoints_eq_abelianization [Algebra.Smooth K H]
    (hH : geometricallyConnectedCommHopfAlgProperty K (.of K H)) {D : CommHopfAlgCat.{u} K}
    {ν : D ⟶ CommHopfAlgCat.of K H} (hν : CommHopfAlgCat.IsShortExact ν
      (CommHopfAlgCat.mkQuotient _ (CommHopfAlgCat.derivedDefiningIdeal (CommHopfAlgCat.of K H))))
    (M : SIntegerModel R K H S) (N : SIntegerModel R K D S') :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ (hv : v ∉ S) (hv' : v ∉ S'),
      (M.localPoints v hv).map (BialgHom.mapDomain ν.hom) = N.localPoints v hv' :=
  have : Algebra.Smooth K (CommHopfAlgCat.quotient (CommHopfAlgCat.of K H)
      (CommHopfAlgCat.derivedDefiningIdeal (CommHopfAlgCat.of K H))) :=
    (smoothCommHopfAlgProperty_iff _).mp
      ((smoothCommHopfAlgProperty_iff (.of K H)).mpr ‹_›).derived
  have : Algebra.FiniteType K H := inferInstance
  M.exists_finset_forall_map_localPoints_eq N hν hH.derived

end IntegralModel.SIntegerModel

end TauCeti
