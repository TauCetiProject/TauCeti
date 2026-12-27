/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import TauCeti.Algebra.Group.Subgroup.Indicator
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Commute
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Realization

/-!
# Commuting families of local and spherical Hecke operators

For a CM field `E`, let `G_f = finiteAdelicUnitaryGroup E (Fin n)`. Given a local retraction
`(a, r)` at `S` (`TauCeti.finiteAdelicUnitaryGroup.IsLocalRetraction`), a representation `ρ` of
`G_f`, subgroups `L ≤ G_f` and `L₀ ≤ H` with `L₀ ≤ L.comap a`, `L ≤ L₀.comap r`, and `L`
integral at `{u x, (u x).conjPlace}`, a family of `L₀`-bi-invariant functions `F_j : H → A` whose
Hecke operators commute on the `L`-fixed vectors of `ρ`, and split places `u_x` outside
`S ∪ conjPlace ⁻¹' S` with `K_{u_x} ≤ L`:

* The local operators `heckeOperator (ρ.comp a) L₀ (F j)` and the spherical split Hecke operators
  `ρ.splitHeckeOperator (u x) (hu x) i` preserve the `L`-fixed vectors and commute pairwise there
  (`Representation.isCommutingLocalSplitHeckeFamily_of_isLocalRetraction`).
* Given a stability witness `hmaps` for `localSplitHeckeFamily` when `L = L₀.comap r ⊓ (B ⊓ C)`
  with `a(H) ≤ B ⊓ C` and each `F_j` right `L₀`-invariant with finite coset support, there is a
  relation `Rel k t φ` recording operators `t` on the `L`-fixed vectors realized by
  `(F k ∘ r) * (φ * 1_C)`, containing the base restricted local operators with `φ = 1_B`, closed
  under left composition with the restricted local operators `T_{F i}` (moving `k` to `j` whenever
  `family (.inl i) * family (.inl k) = family (.inl j)`), and closed under left composition with
  the restricted split operators `T_{u x, m}` whenever `supportedOn {u x, (u x).conjPlace} ≤ C`
  (`Representation.exists_isLocalSplitHeckeRelation_of_mapsTo`, and combined with
  `IsCommutingLocalSplitHeckeFamily` in `Representation.exists_isLocalSplitHeckeRelation`).

## Main definitions

* `Representation.localSplitHeckeFamily`: combined family of local Hecke operators and split
  spherical Hecke operators.
* `Representation.restrictLocalSplitHeckeFamily`: restriction of `localSplitHeckeFamily` to the
  `L`-fixed vectors given a stability witness.
* `Representation.IsCommutingLocalSplitHeckeFamily`: stability and pairwise commutation of
  `localSplitHeckeFamily` on `L`-fixed vectors.
* `Representation.IsLocalSplitHeckeRelation`: predicate on a relation `Rel` asserting that, for the
  restricted `localSplitHeckeFamily` determined by a stability witness `hmaps`, `Rel` contains the
  base restricted local operators, every related triple is realized by `(F k ∘ r) * (φ * 1_C)`,
  `Rel` is closed under left composition with the restricted `T_{F i}` (moving `k` to `j` when
  `family (.inl i) * family (.inl k) = family (.inl j)`), and `Rel` is closed under left
  composition with the restricted `T_{u x, m}` when `supportedOn {u x, (u x).conjPlace} ≤ C`.

## Main results

* `Representation.localSplitHeckeFamily_inl` and `Representation.localSplitHeckeFamily_inr`:
  evaluation of `localSplitHeckeFamily` on local and split indices.
* `Representation.mapsTo_heckeOperator_of_mapsTo_localSplitHeckeFamily` and
  `Representation.mapsTo_splitHeckeOperator_of_mapsTo_localSplitHeckeFamily`: specialization of a
  family stability witness to individual local and split operators.
* `Representation.coe_restrictLocalSplitHeckeFamily_apply`,
  `Representation.restrictLocalSplitHeckeFamily_inl`,
  `Representation.restrictLocalSplitHeckeFamily_inr`, and
  `Representation.restrictLocalSplitHeckeFamily_inr_eq_splitHeckeOperatorRestrict`: evaluation and
  endomorphism-level identifications of `restrictLocalSplitHeckeFamily`.
* `Representation.isCommutingLocalSplitHeckeFamily_of_isLocalRetraction`: local and spherical
  split Hecke operators preserve `L`-fixed vectors and commute there.
* `Representation.exists_isLocalSplitHeckeRelation_of_mapsTo`: existence of a relation `Rel`
  satisfying `IsLocalSplitHeckeRelation` from a stability witness without assuming local
  commutation.
* `Representation.exists_isLocalSplitHeckeRelation`: combined existence of
  `IsCommutingLocalSplitHeckeFamily` and `IsLocalSplitHeckeRelation`.

## Provenance

Adapted and generalized from `New.heckeFamily`, `New.IsCommutingHeckeFamily`,
`New.IsHeckeFunctionRelation`, `New.isCommutingHeckeFamily_of_isLocalRetraction`, and
`New.exists_isHeckeFunctionRelation` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Function Set IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace Representation

open TauCeti TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {A W H J X : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [Group H]

/-- The combined family of local Hecke operators `heckeOperator (ρ.comp a) L₀ (F j)` and split
spherical Hecke operators `ρ.splitHeckeOperator (u x) (hu x) i`. -/
noncomputable def localSplitHeckeFamily
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n)) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x) :
    J ⊕ X × ℕ → Module.End A W :=
  Sum.elim (fun j ↦ heckeOperator (ρ.comp a) L₀ (F j))
    (fun ⟨x, i⟩ ↦ ρ.splitHeckeOperator (u x) (hu x) i)

/-- Evaluation of `localSplitHeckeFamily` at a local index `.inl j`. -/
@[simp]
theorem localSplitHeckeFamily_inl
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n)) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x) (j : J) :
    localSplitHeckeFamily ρ a L₀ F hu (.inl j) = heckeOperator (ρ.comp a) L₀ (F j) :=
  (rfl)

/-- Evaluation of `localSplitHeckeFamily` at a split spherical index `.inr (x, i)`. -/
@[simp]
theorem localSplitHeckeFamily_inr
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n)) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x) (x : X) (i : ℕ) :
    localSplitHeckeFamily ρ a L₀ F hu (.inr (x, i)) = ρ.splitHeckeOperator (u x) (hu x) i :=
  (rfl)

/-- Restriction of `localSplitHeckeFamily` to the `L`-fixed vectors of `ρ`, given a stability
witness `hmaps`. -/
noncomputable def restrictLocalSplitHeckeFamily
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n))
    (L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    (idx : J ⊕ X × ℕ) : Module.End A (weightSpace (ρ.comp L.subtype) 1) :=
  (localSplitHeckeFamily ρ a L₀ F hu idx).restrict (fun _ hv ↦ hmaps idx hv)

/-- Evaluation of `restrictLocalSplitHeckeFamily` at any index `idx`. -/
@[simp]
theorem coe_restrictLocalSplitHeckeFamily_apply
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n))
    (L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    (idx : J ⊕ X × ℕ) (v : weightSpace (ρ.comp L.subtype) 1) :
    (restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps idx v : W) =
      localSplitHeckeFamily ρ a L₀ F hu idx v := by
  rw [restrictLocalSplitHeckeFamily, LinearMap.coe_restrict_apply]

/-- Specialize a stability witness for `localSplitHeckeFamily` to a local operator `.inl j`. -/
theorem mapsTo_heckeOperator_of_mapsTo_localSplitHeckeFamily
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {a : H →* finiteAdelicUnitaryGroup E (Fin n)}
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {L₀ : Subgroup H} {F : J → H → A}
    {u : X → HeightOneSpectrum (𝓞 E)} {hu : ∀ x : X, (u x).conjPlace ≠ u x}
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    (j : J) :
    ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      heckeOperator (ρ.comp a) L₀ (F j) v ∈ weightSpace (ρ.comp L.subtype) 1 :=
  fun _ hv ↦ localSplitHeckeFamily_inl ρ a L₀ F hu j ▸ hmaps (.inl j) hv

/-- Specialize a stability witness for `localSplitHeckeFamily` to a split operator `.inr (x, i)`.
-/
theorem mapsTo_splitHeckeOperator_of_mapsTo_localSplitHeckeFamily
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {a : H →* finiteAdelicUnitaryGroup E (Fin n)}
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {L₀ : Subgroup H} {F : J → H → A}
    {u : X → HeightOneSpectrum (𝓞 E)} {hu : ∀ x : X, (u x).conjPlace ≠ u x}
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    (x : X) (i : ℕ) :
    ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      ρ.splitHeckeOperator (u x) (hu x) i v ∈ weightSpace (ρ.comp L.subtype) 1 :=
  fun _ hv ↦ localSplitHeckeFamily_inr ρ a L₀ F hu x i ▸ hmaps (.inr (x, i)) hv

/-- Endomorphism-level identification of `restrictLocalSplitHeckeFamily` at a local index `.inl j`.
-/
theorem restrictLocalSplitHeckeFamily_inl
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n))
    (L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    (j : J) :
    restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inl j) =
      (heckeOperator (ρ.comp a) L₀ (F j)).restrict
        (mapsTo_heckeOperator_of_mapsTo_localSplitHeckeFamily hmaps j) :=
  LinearMap.ext fun v ↦ Subtype.ext (by
    simp only [coe_restrictLocalSplitHeckeFamily_apply, localSplitHeckeFamily_inl,
      LinearMap.coe_restrict_apply])

/-- Endomorphism-level identification of `restrictLocalSplitHeckeFamily` at a split spherical index
`.inr (x, i)`. -/
theorem restrictLocalSplitHeckeFamily_inr
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n))
    (L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    (x : X) (i : ℕ) :
    restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inr (x, i)) =
      (ρ.splitHeckeOperator (u x) (hu x) i).restrict
        (mapsTo_splitHeckeOperator_of_mapsTo_localSplitHeckeFamily hmaps x i) :=
  LinearMap.ext fun v ↦ Subtype.ext (by
    simp only [coe_restrictLocalSplitHeckeFamily_apply, localSplitHeckeFamily_inr,
      LinearMap.coe_restrict_apply])

/-- On a level `L` containing `K_{u x}` and integral at `{u x, (u x).conjPlace}`, the restricted
split family operator at `.inr (x, i)` equals `ρ.splitHeckeOperatorRestrict`. -/
theorem restrictLocalSplitHeckeFamily_inr_eq_splitHeckeOperatorRestrict
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n))
    (L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    {x : X} (h_sph : sphericalSubgroup E (Fin n) (u x) (hu x) ≤ L)
    (hK : L ≤ integralOn E (Fin n) {u x, (u x).conjPlace}) (i : ℕ) :
    restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inr (x, i)) =
      ρ.splitHeckeOperatorRestrict (hu x) h_sph hK i :=
  LinearMap.ext fun v ↦ Subtype.ext (by simp [coe_splitHeckeOperatorRestrict_apply])

/-- Stability and pairwise commutation of `localSplitHeckeFamily` on the `L`-fixed vectors of
`ρ`. -/
structure IsCommutingLocalSplitHeckeFamily
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n))
    (L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (L₀ : Subgroup H) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x) : Prop where
  /-- Every operator in `localSplitHeckeFamily` preserves the `L`-fixed vectors. -/
  mapsTo_family (idx : J ⊕ X × ℕ) :
    Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
      (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1)
  /-- The restrictions of `localSplitHeckeFamily` to the `L`-fixed vectors commute pairwise. -/
  commute_restrict (idx₁ idx₂ : J ⊕ X × ℕ) :
    Commute (restrictLocalSplitHeckeFamily ρ a L L₀ F hu mapsTo_family idx₁)
      (restrictLocalSplitHeckeFamily ρ a L L₀ F hu mapsTo_family idx₂)

/-- Predicate on a relation `Rel` asserting that, for the restricted `localSplitHeckeFamily`
determined by `hmaps`, `Rel` contains the base restricted local operators (with `φ = 1_B`), every
related triple `(k, t, φ)` realizes `t` on `L`-fixed vectors by `(F k ∘ r) * (φ * 1_C)`, `Rel` is
closed under left composition with the restricted local operator `T_{F i}` (moving `k` to `j` when
`family (.inl i) * family (.inl k) = family (.inl j)`), and `Rel` is closed under left composition
with the restricted split operator `T_{u x, m}` when `supportedOn {u x, (u x).conjPlace} ≤ C`. -/
structure IsLocalSplitHeckeRelation
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n))
    (r : finiteAdelicUnitaryGroup E (Fin n) →* H)
    (L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (L₀ : Subgroup H)
    (B C : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    (Rel : J → Module.End A (weightSpace (ρ.comp L.subtype) 1) →
      (finiteAdelicUnitaryGroup E (Fin n) → A) → Prop) : Prop where
  /-- The restricted local operator of index `k` is related to the indicator of `B`. -/
  base (k : J) :
    Rel k (restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inl k))
      ((B : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1)
  /-- Every related triple realizes `t` as the Hecke operator of `(F k ∘ r) * (φ * 1_C)`. -/
  isHeckeOperatorOf {k : J} {t : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
      {φ : finiteAdelicUnitaryGroup E (Fin n) → A} (h : Rel k t φ) :
    IsHeckeOperatorOf ρ L t
      ((F k ∘ r) * (φ * (C : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1))
  /-- Composing with a restricted local operator `T_{F i}` updates the local index whenever the
  restricted family satisfies `family (.inl i) * family (.inl k) = family (.inl j)`. -/
  mul_local {k : J} {t : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
      {φ : finiteAdelicUnitaryGroup E (Fin n) → A} (h : Rel k t φ) {i j : J}
      (hprod : restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inl i) *
        restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inl k) =
        restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inl j)) :
    Rel j (restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inl i) * t) φ
  /-- Composing with the restricted split operator `T_{u x, m}` updates `φ` to `T_{u x, m} φ` in
  the `funLeft` representation (the sum of left translates over the chosen `q.out` local coset
  representatives, as in `IsHeckeOperatorOf.splitHeckeOperator_mul`), provided every element
  supported on `{u x, (u x).conjPlace}` lies in `C`. -/
  mul_split {k : J} {t : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
      {φ : finiteAdelicUnitaryGroup E (Fin n) → A} (h : Rel k t φ) (x : X) (m : ℕ)
      (hC : supportedOn E (Fin n) {u x, (u x).conjPlace} ≤ C) :
    Rel k (restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inr (x, m)) * t)
      ((funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))).splitHeckeOperator (u x) (hu x) m φ)

private lemma commute_restrictLocalSplitHeckeFamily_inr_inl
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {a : H →* finiteAdelicUnitaryGroup E (Fin n)}
    {r : finiteAdelicUnitaryGroup E (Fin n) →* H}
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {L₀ : Subgroup H} {F : J → H → A}
    {u : X → HeightOneSpectrum (𝓞 E)} {hu : ∀ x : X, (u x).conjPlace ≠ u x}
    (h_retract : IsLocalRetraction a r S)
    (h_off : ∀ x : X, u x ∉ S ∪ conjPlace ⁻¹' S)
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1))
    (j : J) (x : X) (m : ℕ) :
    Commute (restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inr (x, m)))
      (restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps (.inl j)) := by
  rw [restrictLocalSplitHeckeFamily_inr, restrictLocalSplitHeckeFamily_inl]
  have h_sub_compl :
      S ∪ conjPlace ⁻¹' S ⊆ ({u x, (u x).conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ :=
    subset_compl_comm.mp
      (Function.Involutive.pair_subset_compl_union_preimage conjPlace_conjPlace (h_off x))
  exact LinearMap.restrict_commute
    (commute_splitHeckeOperator_heckeOperator_of_mem_supportedOn ρ (hu x)
      (fun h _ ↦ supportedOn_mono h_sub_compl (h_retract.map_mem_supportedOn h)) m) _ _

/-- **Commuting local and spherical Hecke family.** Given a local retraction `(a, r)` at `S`,
subgroups `L ≤ G_f` and `L₀ ≤ H` with `L₀ ≤ L.comap a`, `L ≤ L₀.comap r`, and `L` integral at
`{u x, (u x).conjPlace}`, `L₀`-bi-invariant functions `F j` whose local Hecke operators commute
on `L`-fixed vectors, and split places `u x` outside `S ∪ conjPlace ⁻¹' S` with `K_{u x} ≤ L`,
the local and spherical split Hecke operators preserve the `L`-fixed vectors and commute pairwise
there. -/
theorem isCommutingLocalSplitHeckeFamily_of_isLocalRetraction
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {a : H →* finiteAdelicUnitaryGroup E (Fin n)}
    {r : finiteAdelicUnitaryGroup E (Fin n) →* H}
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {L₀ : Subgroup H}
    {F : J → H → A} {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (h_retract : IsLocalRetraction a r S)
    (hL₀ : L₀ ≤ L.comap a) (hL_le : L ≤ L₀.comap r)
    (hK : ∀ x : X, L ≤ integralOn E (Fin n) {u x, (u x).conjPlace})
    (hF_right : ∀ j h, ∀ k ∈ L₀, F j (h * k) = F j h)
    (hF_left : ∀ j, ∀ k ∈ L₀, ∀ h, F j (k * h) = F j h)
    (h_comm : ∀ i j : J, ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      heckeOperator (ρ.comp a) L₀ (F i) (heckeOperator (ρ.comp a) L₀ (F j) v) =
        heckeOperator (ρ.comp a) L₀ (F j) (heckeOperator (ρ.comp a) L₀ (F i) v))
    (h_off : ∀ x : X, u x ∉ S ∪ conjPlace ⁻¹' S)
    (h_sph : ∀ x : X, sphericalSubgroup E (Fin n) (u x) (hu x) ≤ L) :
    IsCommutingLocalSplitHeckeFamily ρ a L L₀ F hu := by
  have h_comm_triv (h : H) (k : finiteAdelicUnitaryGroup E (Fin n))
      (hk : k ∈ r.ker ⊓ L) : Commute (a h) k :=
    commute_of_mem_supportedOn_of_disjoint disjoint_compl_right
      (h_retract.map_mem_supportedOn h) (h_retract.ker_eq ▸ hk.left)
  have h_mapsTo : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1) := by
    rintro (j | ⟨x, i⟩) v hv
    · rw [localSplitHeckeFamily_inl]
      exact heckeOperator_comp_apply_mem_weightSpace_of_retraction h_retract.leftInverse hL₀ hL_le
        (hF_right j) (hF_left j) (fun h _ k hk ↦ h_comm_triv h k hk) hv
    · rw [localSplitHeckeFamily_inr]
      exact splitHeckeOperator_apply_mem_weightSpace (hu x)
        (weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le (hu x) (h_sph x) hv)
        (hK x) hv i
  have h_mixed (j : J) (z : X) (k : ℕ) :=
    commute_restrictLocalSplitHeckeFamily_inr_inl h_retract h_off h_mapsTo j z k
  refine ⟨h_mapsTo, fun idx₁ idx₂ ↦ ?_⟩
  rcases idx₁ with i | ⟨x, m⟩ <;> rcases idx₂ with j | ⟨y, m'⟩
  · refine LinearMap.ext fun v ↦ Subtype.ext ?_
    simp only [mul_apply_eq_comp, coe_restrictLocalSplitHeckeFamily_apply,
      localSplitHeckeFamily_inl]
    exact h_comm i j v v.property
  · exact (h_mixed i y m').symm
  · exact h_mixed j x m
  · rw [restrictLocalSplitHeckeFamily_inr_eq_splitHeckeOperatorRestrict _ _ _ _ _ _ _ (h_sph x)
        (hK x),
      restrictLocalSplitHeckeFamily_inr_eq_splitHeckeOperatorRestrict _ _ _ _ _ _ _ (h_sph y)
        (hK y)]
    exact commute_splitHeckeOperatorRestrict (hu x) (hu y) (h_sph x) (hK x) (h_sph y)
      (hK y) m m'

/-- **Existence of the Hecke function realization relation from stability.** Given a local
retraction `(a, r)` at `S`, `L = L₀.comap r ⊓ (B ⊓ C)` with `a(H) ≤ B ⊓ C`, right `L₀`-invariant
functions `F j` of finite coset support, split places `u x ∉ S ∪ conjPlace ⁻¹' S`, and a
stability witness `hmaps` for `localSplitHeckeFamily` on `L`-fixed vectors (with no assumption that
the local operators commute with one another), there is a relation `Rel` satisfying
`IsLocalSplitHeckeRelation`. -/
theorem exists_isLocalSplitHeckeRelation_of_mapsTo
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {a : H →* finiteAdelicUnitaryGroup E (Fin n)}
    {r : finiteAdelicUnitaryGroup E (Fin n) →* H}
    {L B C : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {L₀ : Subgroup H}
    {F : J → H → A} {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (h_retract : IsLocalRetraction a r S)
    (hL : L = L₀.comap r ⊓ (B ⊓ C))
    (haBC : ∀ h : H, a h ∈ B ⊓ C)
    (hF_right : ∀ j h, ∀ k ∈ L₀, F j (h * k) = F j h)
    (hF_fin : ∀ j : J, (support fun q : H ⧸ L₀ ↦ F j q.out).Finite)
    (h_off : ∀ x : X, u x ∉ S ∪ conjPlace ⁻¹' S)
    (hmaps : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1)) :
    ∃ Rel : J → Module.End A (weightSpace (ρ.comp L.subtype) 1) →
        (finiteAdelicUnitaryGroup E (Fin n) → A) → Prop,
      IsLocalSplitHeckeRelation ρ a r L L₀ B C F hu hmaps Rel := by
  classical
  let family := restrictLocalSplitHeckeFamily ρ a L L₀ F hu hmaps
  have h_mixed (i : J) (x : X) (m : ℕ) :=
    commute_restrictLocalSplitHeckeFamily_inr_inl h_retract h_off hmaps i x m
  let Rel (k : J) (t : Module.End A (weightSpace (ρ.comp L.subtype) 1))
      (φ : finiteAdelicUnitaryGroup E (Fin n) → A) : Prop :=
    ∃ s : Module.End A (weightSpace (ρ.comp L.subtype) 1), t = family (.inl k) * s ∧
      ∀ i : J, IsHeckeOperatorOf ρ L (family (.inl i) * s)
        ((F i ∘ r) * (φ * (C : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1))
  refine ⟨Rel, fun k ↦ ⟨1, (mul_one _).symm, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [family]
    rw [mul_one, ← Set.inter_indicator_one, ← Subgroup.coe_inf, restrictLocalSplitHeckeFamily_inl]
    exact isHeckeOperatorOf_heckeOperator_comp_of_retraction h_retract.leftInverse hL haBC
      (hF_right i) (hF_fin i) (mapsTo_heckeOperator_of_mapsTo_localSplitHeckeFamily hmaps i)
  · rintro k t φ ⟨s, rfl, hs⟩; exact hs k
  · rintro k t φ ⟨s, rfl, hs⟩ i j hprod
    exact ⟨s, by rw [← mul_assoc, hprod], hs⟩
  · rintro k t φ ⟨s, rfl, hs⟩ x m hC
    refine ⟨family (.inr (x, m)) * s, (h_mixed k x m).left_comm s, fun i ↦ ?_⟩
    rw [(h_mixed i x m).symm.left_comm, restrictLocalSplitHeckeFamily_inr]
    obtain ⟨ϖ, π, hϖ, hπ, _⟩ := ρ.exists_splitHeckeOperator_eq (hu x)
    have h_sub :=
      Function.Involutive.pair_subset_compl_union_preimage conjPlace_conjPlace (h_off x)
    have hT : IsHeckeOperatorOf ρ L (family (.inl i) * s)
        (((F i ∘ r) * (C : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1) * φ) := by
      have hsi := hs i; rwa [mul_comm φ, ← mul_assoc] at hsi
    have hstep := hT.splitHeckeOperator_mul (hu x) hϖ hπ m (fun h _ y ↦
      C.mul_indicator_one_comp_inv_mul_eq (F i)
        ⟨h_retract.ker_eq.ge (supportedOn_mono h_sub (ofSplitPlace_mem_supportedOn (hu x) h)),
          hC (ofSplitPlace_mem_supportedOn (hu x) h)⟩ y)
      (mapsTo_splitHeckeOperator_of_mapsTo_localSplitHeckeFamily hmaps x m)
    rw [mul_assoc, mul_comm ((C : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1)] at hstep
    exact hstep

/-- **Existence of a commuting family and Hecke function realization relation.** Under the
hypotheses of `isCommutingLocalSplitHeckeFamily_of_isLocalRetraction`, with `L₀ ≤ L.comap a` and
`L ≤ L₀.comap r` replaced by `L = L₀.comap r ⊓ (B ⊓ C)` and `a(H) ≤ B ⊓ C` and assuming each
`F j` has finite coset support, there is a commuting family witness `hfam` and a relation `Rel`
satisfying `IsLocalSplitHeckeRelation` for the restricted `localSplitHeckeFamily` on the
`L`-fixed vectors of `ρ`. -/
theorem exists_isLocalSplitHeckeRelation
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {a : H →* finiteAdelicUnitaryGroup E (Fin n)}
    {r : finiteAdelicUnitaryGroup E (Fin n) →* H}
    {L B C : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {L₀ : Subgroup H}
    {F : J → H → A} {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (h_retract : IsLocalRetraction a r S)
    (hL : L = L₀.comap r ⊓ (B ⊓ C))
    (hK : ∀ x : X, L ≤ integralOn E (Fin n) {u x, (u x).conjPlace})
    (haBC : ∀ h : H, a h ∈ B ⊓ C)
    (hF_right : ∀ j h, ∀ k ∈ L₀, F j (h * k) = F j h)
    (hF_left : ∀ j, ∀ k ∈ L₀, ∀ h, F j (k * h) = F j h)
    (hF_fin : ∀ j : J, (support fun q : H ⧸ L₀ ↦ F j q.out).Finite)
    (h_comm : ∀ i j : J, ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      heckeOperator (ρ.comp a) L₀ (F i) (heckeOperator (ρ.comp a) L₀ (F j) v) =
        heckeOperator (ρ.comp a) L₀ (F j) (heckeOperator (ρ.comp a) L₀ (F i) v))
    (h_off : ∀ x : X, u x ∉ S ∪ conjPlace ⁻¹' S)
    (h_sph : ∀ x : X, sphericalSubgroup E (Fin n) (u x) (hu x) ≤ L) :
    ∃ hfam : IsCommutingLocalSplitHeckeFamily ρ a L L₀ F hu,
      ∃ Rel : J → Module.End A (weightSpace (ρ.comp L.subtype) 1) →
          (finiteAdelicUnitaryGroup E (Fin n) → A) → Prop,
        IsLocalSplitHeckeRelation ρ a r L L₀ B C F hu hfam.mapsTo_family Rel := by
  have hL₀ : L₀ ≤ L.comap a := fun h hh ↦
    hL.ge ⟨by simpa [Subgroup.mem_comap, h_retract.leftInverse] using hh, haBC h⟩
  have hL_le : L ≤ L₀.comap r := hL.le.trans inf_le_left
  have hfam := isCommutingLocalSplitHeckeFamily_of_isLocalRetraction hu h_retract hL₀ hL_le hK
    hF_right hF_left h_comm h_off h_sph
  exact ⟨hfam, exists_isLocalSplitHeckeRelation_of_mapsTo hu h_retract hL haBC hF_right hF_fin
    h_off hfam.mapsTo_family⟩

end Representation
