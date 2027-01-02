/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ReductiveModel
import TauCeti.Algebra.AlgebraicGroup.Derived.Geometric
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.ReductiveQuotient
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel.ShortExact

/-!
# Integral points of the abelianization of a reductive group

Let `R` be a Dedekind domain with fraction field `K` of characteristic zero, for instance the ring
of integers of a number field. Let `G` be a connected reductive group over `K` with derived group
`G^der`, and let `ν : G → D = G/G^der` be the quotient map onto the abelianization. There is a
finite set `B` of places such that `G` and `D` have reductive models over the `B`-integers to which
`ν` extends, and `ν : G(𝒪_v) → D(𝒪_v)` is surjective for every place `v ∉ B` with finite residue
field.

Over a number field this is usually stated for groups `G` with simply connected derived group, for
which `G(K_v) → D(K_v)` is surjective at every finite place `v` too. Surjectivity on integral points
at almost all places only needs `G^der` to be connected and smooth. The same holds for every
quotient map `G → G'` with connected kernel, for instance for a z-extension
(`TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive_surjective`).

## Main results

* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive_abelianization`: the
  abelianization `ν : G → D` of a connected reductive group extends to a smooth quotient map of
  reductive models away from a finite set of places, surjective on `𝒪_v`-points at every other
  place `v` with finite residue field.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_map_localPoints_eq_abelianization`: for
  a smooth connected group `G` and arbitrary integral models, `ν(G(𝒪_v)) = D(𝒪_v)` at almost all
  places with finite residue field.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Lemma 5.21(b), p. 61.
-/

public section

open CategoryTheory IsDedekindDomain IsLocalRing TensorProduct

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K]
  {H : Type u} [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  {S S' : Set (HeightOneSpectrum R)}

namespace IntegralModel.SIntegerModel

variable (R) in
/-- **Integral lifting for the abelianization of a reductive group** (Milne, Lemma 5.21(b)). Let `G`
be a connected reductive group over `K`, and let `ν : G → D` be its abelianization: a quotient map
whose kernel is the derived group of `G`, for instance the projection `G → G/G^der`
(`CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient`). There is a finite set `B` of places such
that for every `T ⊇ B` the groups `G` and `D` have reductive models over the `T`-integers and `ν`
extends to a smooth quotient map between them, for which `ν : G(𝒪_v) → D(𝒪_v)` is surjective at
every place `v ∉ T` with finite residue field. -/
theorem exists_finset_forall_exists_isReductive_abelianization [CharZero K]
    (hH : reductiveCommHopfAlgProperty K (.of K H)) {D : CommHopfAlgCat.{u} K}
    {ν : D ⟶ CommHopfAlgCat.of K H} (hν : CommHopfAlgCat.IsShortExact ν
      (CommHopfAlgCat.mkQuotient _ (CommHopfAlgCat.derivedDefiningIdeal (CommHopfAlgCat.of K H)))) :
    ∃ B : Finset (HeightOneSpectrum R), ∀ T : Set (HeightOneSpectrum R), (B : Set _) ⊆ T →
      ∃ (M : SIntegerModel R K H T) (N : SIntegerModel R K D T), M.IsReductive ∧ N.IsReductive ∧
        ∃ F : N.coord →ₐc[T.integer K] M.coord,
          (∀ a, M.genericFiberEquiv (1 ⊗ₜ F a) = ν.hom (N.genericFiberEquiv (1 ⊗ₜ a))) ∧
          F.toAlgHom.toRingHom.FaithfullyFlat ∧ F.toAlgHom.toRingHom.Smooth ∧
          ∀ (v : HeightOneSpectrum R) (hv : v ∉ T)
            [Finite (ResidueField (v.adicCompletionIntegers K))], Function.Surjective
              (BialgHom.mapDomain (A := v.adicCompletionIntegersSubalgebra K hv) F) :=
  exists_finset_forall_exists_isReductive_surjective R hH hν hH.geometricallyConnected.derived

omit [Algebra.FiniteType K H] in
/-- **The abelianization is surjective on integral points at almost all places.** Let `G` be a
smooth connected affine group over `K`, for instance a connected reductive group, and let
`ν : G → D` be its abelianization, a quotient map whose kernel is the derived group of `G`. Let `M`
and `N` be arbitrary integral models of `G` and `D`. Then `ν` maps `M(𝒪_v)` onto `N(𝒪_v)` at all
places `v` with finite residue field outside `S`, `S'` and a finite set. -/
theorem exists_finset_forall_map_localPoints_eq_abelianization [Algebra.Smooth K H]
    (hH : geometricallyConnectedCommHopfAlgProperty K (.of K H)) {D : CommHopfAlgCat.{u} K}
    {ν : D ⟶ CommHopfAlgCat.of K H} (hν : CommHopfAlgCat.IsShortExact ν
      (CommHopfAlgCat.mkQuotient _ (CommHopfAlgCat.derivedDefiningIdeal (CommHopfAlgCat.of K H))))
    (M : SIntegerModel R K H S) (N : SIntegerModel R K D S') :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ v ∉ S₀, ∀ (hv : v ∉ S) (hv' : v ∉ S')
      [Finite (ResidueField (v.adicCompletionIntegers K))],
      (M.localPoints v hv).map (BialgHom.mapDomain ν.hom) = N.localPoints v hv' :=
  have : Algebra.Smooth K (CommHopfAlgCat.quotient (CommHopfAlgCat.of K H)
      (CommHopfAlgCat.derivedDefiningIdeal (CommHopfAlgCat.of K H))) :=
    (smoothCommHopfAlgProperty_iff _).mp
      ((smoothCommHopfAlgProperty_iff (.of K H)).mpr ‹_›).derived
  have : Algebra.FiniteType K H := inferInstance
  M.exists_finset_forall_map_localPoints_eq N hν hH.derived

end IntegralModel.SIntegerModel

end TauCeti
