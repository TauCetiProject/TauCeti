/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import TauCeti.Data.Set.Image
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Commute
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Commuting families of local and spherical Hecke operators

For a CM field `E`, let `G_f = finiteAdelicUnitaryGroup E (Fin n)`. Given a local retraction
`(a, r)` at `S` (`TauCeti.finiteAdelicUnitaryGroup.IsLocalRetraction`), a representation `ρ` of
`G_f`, a subgroup `L₀ ≤ H`, subgroups `B, C ≤ G_f` containing `a(H)` with
`L = L₀.comap r ⊓ (B ⊓ C)` integral at `{u x, (u x).conjPlace}`, a family of `L₀`-bi-invariant
functions `F_j : H → A` with finite coset support whose Hecke operators commute on the `L₀`-fixed
vectors of `ρ ∘ a`, and split places `u_x` outside `S ∪ conjPlace ⁻¹' S` with `K_{u_x} ≤ L`:

* The local operators `heckeOperator (ρ.comp a) L₀ (F j)` and the spherical split Hecke operators
  `ρ.splitHeckeOperator (u x) (hu x) i` preserve the `L`-fixed vectors and commute pairwise there
  (`Representation.isCommutingLocalSplitHeckeFamily_of_isLocalRetraction`).
* There is a relation `Rel k t φ` recording operators `t` on the `L`-fixed vectors realized by
  `(F k ∘ r) * (φ * 1_C)`, containing the base local operators with `φ = 1_B`, closed under left
  composition with `T_{F i}` (moving `k` to `j` whenever `T_{F i} ∘ T_{F k} = T_{F j}` on
  `L₀`-fixed vectors), and closed under left composition with `T_{u x, m}` whenever
  `supportedOn {u x, (u x).conjPlace} ≤ C`
  (`Representation.exists_isLocalSplitHeckeRelation`).

## Main definitions

* `Representation.localSplitHeckeFamily`: combined family of local Hecke operators and split
  spherical Hecke operators.
* `Representation.IsCommutingLocalSplitHeckeFamily`: stability and pairwise commutation of
  `localSplitHeckeFamily` on `L`-fixed vectors.
* `Representation.IsLocalSplitHeckeRelation`: predicate on a relation `Rel` asserting that `Rel`
  contains the base local operators, every related triple is realized by `(F k ∘ r) * (φ * 1_C)`,
  `Rel` is closed under left composition with `T_{F i}` (moving `k` to `j` when
  `T_{F i} ∘ T_{F k} = T_{F j}` on `L₀`-fixed vectors), and `Rel` is closed under left composition
  with `T_{u x, m}` when `supportedOn {u x, (u x).conjPlace} ≤ C`.

## Main results

* `Representation.localSplitHeckeFamily_inl` and `Representation.localSplitHeckeFamily_inr`:
  evaluation of `localSplitHeckeFamily` on local and split indices.
* `Representation.commute_splitHeckeOperator_map_of_mem_supportedOn` and
  `Representation.commute_splitHeckeOperator_heckeOperator_of_mem_supportedOn`: split-place Hecke
  operators outside `S ∪ conjPlace ⁻¹' S` commute with `ρ g` for elements `g` supported on
  `S ∪ conjPlace ⁻¹' S` and with local Hecke operators along a homomorphism landing there.
* `Representation.isCommutingLocalSplitHeckeFamily_of_isLocalRetraction`: local and spherical
  split Hecke operators preserve `L`-fixed vectors and commute there.
* `Representation.IsHeckeOperatorOf.splitHeckeOperator_mul`: left-composing a realized Hecke
  operator with a split-place Hecke operator commutes past left-invariant factors.
* `Representation.exists_isLocalSplitHeckeRelation`: existence of a relation `Rel` satisfying
  `IsLocalSplitHeckeRelation` for products of local and spherical split Hecke operators.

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

/-- A split-place Hecke operator at a place `w` outside `S ∪ conjPlace ⁻¹' S` commutes with `ρ g`
whenever `g` is supported on `S ∪ conjPlace ⁻¹' S`. -/
theorem commute_splitHeckeOperator_map_of_mem_supportedOn
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {S : Set (HeightOneSpectrum (𝓞 E))} {g : finiteAdelicUnitaryGroup E (Fin n)}
    (hg : g ∈ supportedOn E (Fin n) (S ∪ conjPlace ⁻¹' S))
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hw_off : w ∉ S ∪ conjPlace ⁻¹' S) (i : ℕ) :
    Commute (ρ.splitHeckeOperator w hw i) (ρ g) := by
  have hsub : S ∪ conjPlace ⁻¹' S ⊆ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ :=
    subset_compl_comm.mp
      (Function.Involutive.pair_subset_compl_union_preimage conjPlace_conjPlace hw_off)
  rw [commute_iff_eq]
  exact LinearMap.ext fun v ↦
    (splitHeckeOperator_apply_comm hw (supportedOn_mono hsub hg) i v).symm

/-- A split-place Hecke operator at a place `w` outside `S ∪ conjPlace ⁻¹' S` commutes with every
local Hecke operator along `a` with finite coset support whenever `a` lands in
`supportedOn E (Fin n) (S ∪ conjPlace ⁻¹' S)`. -/
theorem commute_splitHeckeOperator_heckeOperator_of_mem_supportedOn
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {a : H →* finiteAdelicUnitaryGroup E (Fin n)} {S : Set (HeightOneSpectrum (𝓞 E))}
    (ha : ∀ h : H, a h ∈ supportedOn E (Fin n) (S ∪ conjPlace ⁻¹' S))
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hw_off : w ∉ S ∪ conjPlace ⁻¹' S) (i : ℕ)
    {L₀ : Subgroup H} {f : H → A} (hf : (support fun q : H ⧸ L₀ ↦ f q.out).Finite) :
    Commute (ρ.splitHeckeOperator w hw i) (heckeOperator (ρ.comp a) L₀ f) := by
  rw [commute_iff_eq]
  refine LinearMap.ext fun v ↦ heckeOperator_apply_map hf (ρ.splitHeckeOperator w hw i)
    (fun h _ y ↦ LinearMap.congr_fun
      (commute_splitHeckeOperator_map_of_mem_supportedOn (ρ := ρ) (ha h) hw hw_off i).eq y) v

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
    Commute ((localSplitHeckeFamily ρ a L₀ F hu idx₁).restrict (mapsTo_family idx₁))
      ((localSplitHeckeFamily ρ a L₀ F hu idx₂).restrict (mapsTo_family idx₂))

/-- Predicate on a relation `Rel` asserting that `Rel` contains the base local operators (with
`φ = 1_B`), every related triple `(k, t, φ)` realizes `t` on `L`-fixed vectors by
`(F k ∘ r) * (φ * 1_C)`, `Rel` is closed under left composition with `T_{F i}` (moving `k` to `j`
when `T_{F i} ∘ T_{F k} = T_{F j}` on `L₀`-fixed vectors), and `Rel` is closed under left
composition with `T_{u x, m}` when `supportedOn {u x, (u x).conjPlace} ≤ C`. -/
structure IsLocalSplitHeckeRelation
    (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (a : H →* finiteAdelicUnitaryGroup E (Fin n))
    (r : finiteAdelicUnitaryGroup E (Fin n) →* H)
    (L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (L₀ : Subgroup H)
    (B C : Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (F : J → H → A)
    {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (family : J ⊕ X × ℕ → Module.End A (weightSpace (ρ.comp L.subtype) 1))
    (Rel : J → Module.End A (weightSpace (ρ.comp L.subtype) 1) →
      (finiteAdelicUnitaryGroup E (Fin n) → A) → Prop) : Prop where
  /-- The local operator of index `k` is related to the indicator of `B`. -/
  base (k : J) :
    Rel k (family (.inl k)) ((B : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1)
  /-- Every related triple realizes `t` as the Hecke operator of `(F k ∘ r) * (φ * 1_C)`. -/
  isHeckeOperatorOf {k : J} {t : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
      {φ : finiteAdelicUnitaryGroup E (Fin n) → A} (h : Rel k t φ) :
    IsHeckeOperatorOf ρ L t
      ((F k ∘ r) * (φ * (C : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1))
  /-- Composing with the local operator of index `i` replaces `k` by `j` whenever the local
  operator of `F i` composed with that of `F k` agrees with that of `F j` on `L₀`-fixed vectors. -/
  mul_local {k : J} {t : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
      {φ : finiteAdelicUnitaryGroup E (Fin n) → A} (h : Rel k t φ) {i j : J}
      (hprod : ∀ v ∈ weightSpace ((ρ.comp a).comp L₀.subtype) 1,
        heckeOperator (ρ.comp a) L₀ (F i) (heckeOperator (ρ.comp a) L₀ (F k) v) =
          heckeOperator (ρ.comp a) L₀ (F j) v) :
    Rel j (family (.inl i) * t) φ
  /-- Composing with `T_{u x, m}` applies left-translation `T_{u x, m}` to `φ`, provided every
  element supported on `{u x, (u x).conjPlace}` lies in `C`. -/
  mul_split {k : J} {t : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
      {φ : finiteAdelicUnitaryGroup E (Fin n) → A} (h : Rel k t φ) (x : X) (m : ℕ)
      (hC : supportedOn E (Fin n) {u x, (u x).conjPlace} ≤ C) :
    Rel k (family (.inr (x, m)) * t)
      ((funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))).splitHeckeOperator (u x) (hu x) m φ)

/-- **Commuting local and spherical Hecke family.** Given a local retraction `(a, r)` at `S`,
a level `L = L₀.comap r ⊓ N` with `a(H) ≤ N` that is integral at `{u x, (u x).conjPlace}`,
`L₀`-bi-invariant functions `F j` with finite coset support whose local Hecke operators commute on
`L₀`-fixed vectors, and split places `u x` outside `S ∪ conjPlace ⁻¹' S` with `K_{u x} ≤ L`, the
local and spherical split Hecke operators preserve the `L`-fixed vectors and commute pairwise
there. -/
theorem isCommutingLocalSplitHeckeFamily_of_isLocalRetraction
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {a : H →* finiteAdelicUnitaryGroup E (Fin n)}
    {r : finiteAdelicUnitaryGroup E (Fin n) →* H}
    {L N : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {L₀ : Subgroup H}
    {F : J → H → A} {u : X → HeightOneSpectrum (𝓞 E)} (hu : ∀ x : X, (u x).conjPlace ≠ u x)
    (h_retract : IsLocalRetraction a r S)
    (hL : L = L₀.comap r ⊓ N) (hK : ∀ x : X, L ≤ integralOn E (Fin n) {u x, (u x).conjPlace})
    (haN : ∀ h : H, a h ∈ N)
    (hF_right : ∀ j h, ∀ k ∈ L₀, F j (h * k) = F j h)
    (hF_left : ∀ j, ∀ k ∈ L₀, ∀ h, F j (k * h) = F j h)
    (hF_fin : ∀ j : J, (support fun q : H ⧸ L₀ ↦ F j q.out).Finite)
    (h_comm : ∀ i j : J, ∀ v ∈ weightSpace ((ρ.comp a).comp L₀.subtype) 1,
      heckeOperator (ρ.comp a) L₀ (F i) (heckeOperator (ρ.comp a) L₀ (F j) v) =
        heckeOperator (ρ.comp a) L₀ (F j) (heckeOperator (ρ.comp a) L₀ (F i) v))
    (h_off : ∀ x : X, u x ∉ S ∪ conjPlace ⁻¹' S)
    (h_sph : ∀ x : X, sphericalSubgroup E (Fin n) (u x) (hu x) ≤ L) :
    IsCommutingLocalSplitHeckeFamily ρ a L L₀ F hu := by
  have hL₀ : L₀ ≤ L.comap a := fun h hh ↦
    hL.ge ⟨by simpa [Subgroup.mem_comap, h_retract.leftInverse] using hh, haN h⟩
  have hL_le : L ≤ L₀.comap r := hL.le.trans inf_le_left
  have h_fixed := weightSpace_eq_inf_of_retraction ρ h_retract.leftInverse hL₀ hL_le
  have h_comm_triv (h : H) (k : finiteAdelicUnitaryGroup E (Fin n))
      (hk : k ∈ r.ker ⊓ L) : Commute (a h) k :=
    commute_of_mem_supportedOn_of_disjoint disjoint_compl_right
      (h_retract.map_mem_supportedOn h) (h_retract.ker_eq ▸ hk.left)
  have h_sph_mem (x : X) {v : W} (hv : v ∈ weightSpace (ρ.comp L.subtype) 1) :
      v ∈ ρ.splitSphericalVectors (u x) (hu x) :=
    (mem_splitSphericalVectors_iff (hu x)).mpr fun k hk ↦ by
      simpa using mem_weightSpace.mp hv ⟨k, h_sph x hk⟩
  have h_mapsTo : ∀ idx : J ⊕ X × ℕ,
      Set.MapsTo (localSplitHeckeFamily ρ a L₀ F hu idx)
        (weightSpace (ρ.comp L.subtype) 1) (weightSpace (ρ.comp L.subtype) 1) := by
    rintro (j | ⟨x, i⟩) v hv
    · exact heckeOperator_comp_apply_mem_weightSpace_of_retraction h_retract.leftInverse hL₀ hL_le
        (hF_right j) (hF_left j) (hF_fin j) (fun h _ k hk ↦ h_comm_triv h k hk) hv
    · exact splitHeckeOperator_apply_mem_weightSpace (hu x) (h_sph_mem x hv) (hK x) hv i
  refine ⟨h_mapsTo, ?_⟩
  rintro (i | ⟨x, m⟩) (j | ⟨y, m'⟩)
  · rw [commute_iff_eq]; ext ⟨v, hv⟩; exact h_comm i j v ((h_fixed.le.trans inf_le_left) hv)
  · rw [commute_iff_eq]; ext ⟨v, hv⟩
    exact (LinearMap.congr_fun (commute_splitHeckeOperator_heckeOperator_of_mem_supportedOn
      (ρ := ρ) h_retract.map_mem_supportedOn (hu y) (h_off y) m' (hF_fin i)).eq v).symm
  · rw [commute_iff_eq]; ext ⟨v, hv⟩
    exact LinearMap.congr_fun (commute_splitHeckeOperator_heckeOperator_of_mem_supportedOn
      (ρ := ρ) h_retract.map_mem_supportedOn (hu x) (h_off x) m (hF_fin j)).eq v
  · rw [commute_iff_eq]; ext ⟨v, hv⟩
    exact splitHeckeOperator_apply_splitHeckeOperator_apply_comm (hu x) (hu y)
      (h_sph_mem x hv) m m'

/-- Left-composing a realized Hecke operator of `ψ * φ` on `W^L` with a split-place Hecke operator
`T_{w, m}` realizes `ψ` times the left-translated `T_{w, m} φ`, provided `ψ` is left-invariant
under every element of `G_f` supported on `{w, w.conjPlace}`. -/
theorem IsHeckeOperatorOf.splitHeckeOperator_mul
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    {T : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
    {ψ φ : finiteAdelicUnitaryGroup E (Fin n) → A}
    (hT : IsHeckeOperatorOf ρ L T (ψ * φ))
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (m : ℕ)
    (hψ : ∀ g ∈ supportedOn E (Fin n) {w, w.conjPlace},
      ∀ x : finiteAdelicUnitaryGroup E (Fin n), ψ (g⁻¹ * x) = ψ x)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      ρ.splitHeckeOperator w hw m v ∈ weightSpace (ρ.comp L.subtype) 1) :
    IsHeckeOperatorOf ρ L ((ρ.splitHeckeOperator w hw m).restrict h_mem * T)
      (ψ * (funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))).splitHeckeOperator w hw m φ) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := exists_irreducible_algebraMap_eq_unit w
  have hstep := hT.heckeOperator_mul_of_leftInvariant (a := ofSplitPlace E (Fin n) w hw)
    (QuotientGroup.finite_support_indicator_doubleCoset
      (K := HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
      (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _)
      (HeckeRing.GLn.minusculeDiag π n m))
    (fun h _ x ↦ hψ _ (ofSplitPlace_mem_supportedOn hw h) x) (fun v hv ↦ by
      have hm := h_mem v hv
      rwa [splitHeckeOperator_eq hw ρ hϖ hπ m, doubleCosetOperator_def] at hm)
  simpa only [splitHeckeOperator_eq hw ρ hϖ hπ m,
    splitHeckeOperator_eq hw
      (funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))) hϖ hπ m,
    doubleCosetOperator_def] using hstep

/-- **Existence of the Hecke function realization relation.** Under the hypotheses of
`isCommutingLocalSplitHeckeFamily_of_isLocalRetraction` with `L = L₀.comap r ⊓ (B ⊓ C)` and
`a(H) ≤ B ⊓ C`, there is a relation `Rel` satisfying `IsLocalSplitHeckeRelation` for the
restricted family on the `L`-fixed vectors of `ρ`. -/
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
    (h_comm : ∀ i j : J, ∀ v ∈ weightSpace ((ρ.comp a).comp L₀.subtype) 1,
      heckeOperator (ρ.comp a) L₀ (F i) (heckeOperator (ρ.comp a) L₀ (F j) v) =
        heckeOperator (ρ.comp a) L₀ (F j) (heckeOperator (ρ.comp a) L₀ (F i) v))
    (h_off : ∀ x : X, u x ∉ S ∪ conjPlace ⁻¹' S)
    (h_sph : ∀ x : X, sphericalSubgroup E (Fin n) (u x) (hu x) ≤ L) :
    ∃ hfam : IsCommutingLocalSplitHeckeFamily ρ a L L₀ F hu,
      ∃ Rel : J → Module.End A (weightSpace (ρ.comp L.subtype) 1) →
          (finiteAdelicUnitaryGroup E (Fin n) → A) → Prop,
        IsLocalSplitHeckeRelation ρ a r L L₀ B C F hu
          (fun idx ↦ (localSplitHeckeFamily ρ a L₀ F hu idx).restrict (hfam.mapsTo_family idx))
          Rel := by
  classical
  have hL₀ : L₀ ≤ L.comap a := fun h hh ↦
    hL.ge ⟨by simpa [Subgroup.mem_comap, h_retract.leftInverse] using hh, haBC h⟩
  have h_fixed :=
    weightSpace_eq_inf_of_retraction ρ h_retract.leftInverse hL₀ (hL.le.trans inf_le_left)
  have hfam := isCommutingLocalSplitHeckeFamily_of_isLocalRetraction hu h_retract hL hK haBC
    hF_right hF_left hF_fin h_comm h_off h_sph
  let family (idx : J ⊕ X × ℕ) : Module.End A (weightSpace (ρ.comp L.subtype) 1) :=
    (localSplitHeckeFamily ρ a L₀ F hu idx).restrict (hfam.mapsTo_family idx)
  let Rel (k : J) (t : Module.End A (weightSpace (ρ.comp L.subtype) 1))
      (φ : finiteAdelicUnitaryGroup E (Fin n) → A) : Prop :=
    ∃ s : Module.End A (weightSpace (ρ.comp L.subtype) 1), t = family (.inl k) * s ∧
      ∀ i : J, IsHeckeOperatorOf ρ L (family (.inl i) * s)
        ((F i ∘ r) * (φ * (C : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1))
  refine ⟨hfam, Rel, fun k ↦ ⟨1, (mul_one _).symm, fun i ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [mul_one, ← Set.inter_indicator_one, ← Subgroup.coe_inf]
    exact isHeckeOperatorOf_heckeOperator_comp_of_retraction h_retract.leftInverse hL haBC
      (hF_right i) (hF_fin i) (hfam.mapsTo_family (.inl i))
  · rintro k t φ ⟨s, rfl, hs⟩; exact hs k
  · rintro k t φ ⟨s, rfl, hs⟩ i j hprod
    refine ⟨s, LinearMap.ext fun v ↦ Subtype.ext ?_, hs⟩
    exact hprod (s v) ((h_fixed.le.trans inf_le_left) (s v).property)
  · rintro k t φ ⟨s, rfl, hs⟩ x m hC
    refine ⟨family (.inr (x, m)) * s, (hfam.commute_restrict _ _).left_comm s, fun i ↦ ?_⟩
    rw [(hfam.commute_restrict _ _).left_comm]
    have h_sub :=
      Function.Involutive.pair_subset_compl_union_preimage conjPlace_conjPlace (h_off x)
    have hT : IsHeckeOperatorOf ρ L (family (.inl i) * s)
        (((F i ∘ r) * (C : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1) * φ) := by
      have hsi := hs i
      rwa [mul_comm φ, ← mul_assoc] at hsi
    have hstep := hT.splitHeckeOperator_mul (hu x) m (fun g hg y ↦ by
      have h_ker : r g = 1 := h_retract.ker_eq.ge (supportedOn_mono h_sub hg)
      simp only [Pi.mul_apply, Function.comp_apply, map_mul, map_inv, h_ker, inv_one, one_mul,
        Set.indicator_apply, SetLike.mem_coe, C.mul_mem_cancel_left (C.inv_mem (hC hg)),
        Pi.one_apply])
      (hfam.mapsTo_family (.inr (x, m)))
    rw [mul_assoc, mul_comm ((C : Set (finiteAdelicUnitaryGroup E (Fin n))).indicator 1)] at hstep
    exact hstep

end Representation
