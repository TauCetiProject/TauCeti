/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap
import TauCeti.RingTheory.Valuation.ValuativeRel.Finite
import TauCeti.RingTheory.Valuation.ValuativeRel.Henselian
import TauCeti.RingTheory.Valuation.ValuativeRel.RingEquiv
import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing

/-!
# Higher local fields

A `0`-dimensional local field is a finite field, and an `(n + 1)`-dimensional local field is a
complete discretely valued field whose residue field is an `n`-dimensional local field. Thus a
one-dimensional local field is a nonarchimedean local field, such as `ℚ_[p]` or `𝔽_p((t))`, while
`ℚ_[p]((t))` and `𝔽_p((t))((u))` are two-dimensional.

The definition asks for *some* valuative relation on the residue field, but nothing is chosen: a
field of positive dimension is Henselian, so by F. K. Schmidt's theorem it carries only one
nontrivial discrete valuation of rank one, and a finite field carries only the trivial valuation.
Hence every ring isomorphism between higher local fields respects their valuations, and both the
valuation and the dimension of a higher local field are determined by the underlying field.

## Main definitions

* `TauCeti.IsHigherLocalField n F`: `F` is an `n`-dimensional local field for its valuative
  relation.

## Main results

* `TauCeti.isHigherLocalField_one_iff`: one-dimensional local fields are the nonarchimedean local
  fields.
* `TauCeti.IsHigherLocalField.isDiscrete`, `TauCeti.IsHigherLocalField.isRankLeOne`,
  `TauCeti.IsHigherLocalField.completeSpace`,
  `TauCeti.IsHigherLocalField.isAdicComplete_maximalIdeal`, and
  `TauCeti.IsHigherLocalField.henselianRing_integer`: basic valuation and adic-completeness
  properties in every dimension.
* `TauCeti.IsHigherLocalField.isNontrivial` and
  `TauCeti.IsHigherLocalField.isDiscreteValuationRing_integer`: nontriviality and discrete
  valuation ring structure in positive dimension.
* `TauCeti.IsHigherLocalField.map_vle_map_iff`: a ring isomorphism between higher local fields
  preserves and reflects the valuative relations.
* `TauCeti.IsHigherLocalField.valuativeRel_eq`: a field is a higher local field for at most one
  valuative relation.
* `TauCeti.IsHigherLocalField.existsUnique_residue_valuativeRel`: the residue field of an
  `(n + 1)`-dimensional local field has exactly one valuative relation making it an
  `n`-dimensional local field.
* `TauCeti.IsHigherLocalField.of_ringEquiv`: the property passes along ring isomorphisms that
  respect the valuative relations.
* `TauCeti.IsHigherLocalField.eq_of_ringEquiv`: isomorphic higher local fields have the same
  dimension.

## Implementation notes

Completeness refers to `ValuativeRel.uniformSpace F`, the uniform structure of the valuation, which
is not an instance. No topology on `F` is part of the definition, because in dimension at least two
the valuation topology is not the topology of interest.

## References

* I. Zhukov, *Higher dimensional local fields*, in *Invitation to higher local fields*, Geometry &
  Topology Monographs 3 (2000), 5–18, §1.1.
* F. K. Schmidt, *Mehrfach perfekte Körper*, Math. Ann. 108 (1933), 1–25.
-/

public section

open ValuativeRel

universe u v

namespace TauCeti

/-- `F` is an **`n`-dimensional local field** for its valuative relation: for `n = 0` it is finite,
and for positive `n` it is complete for a nontrivial discrete valuation of rank one, and its residue
field is an `(n - 1)`-dimensional local field for some valuative relation, which is then unique by
`TauCeti.IsHigherLocalField.existsUnique_residue_valuativeRel`. -/
def IsHigherLocalField : ℕ → (F : Type u) → [Field F] → [ValuativeRel F] → Prop
  | 0, F, _, _ => Finite F
  | n + 1, F, _, _ =>
      IsDiscrete F ∧ IsNontrivial F ∧ IsRankLeOne F ∧
        @CompleteSpace F (ValuativeRel.uniformSpace F) ∧
        ∃ _ : ValuativeRel 𝓀[F], IsHigherLocalField n 𝓀[F]

variable {F : Type u} {F' : Type v} [Field F] [ValuativeRel F] [Field F'] [ValuativeRel F']
  {m n : ℕ}

/-- Zero-dimensional local fields are the finite fields. -/
@[simp]
theorem isHigherLocalField_zero_iff : IsHigherLocalField 0 F ↔ Finite F := (Iff.rfl)

/-- An `(n + 1)`-dimensional local field is a complete discretely valued field whose residue field
is an `n`-dimensional local field. -/
theorem isHigherLocalField_succ_iff :
    IsHigherLocalField (n + 1) F ↔
      IsDiscrete F ∧ IsNontrivial F ∧ IsRankLeOne F ∧
        @CompleteSpace F (ValuativeRel.uniformSpace F) ∧
        ∃ _ : ValuativeRel 𝓀[F], IsHigherLocalField n 𝓀[F] := (Iff.rfl)

namespace IsHigherLocalField

/-- The valuation of a higher local field is nontrivial exactly in positive dimension. -/
theorem isNontrivial_iff (h : IsHigherLocalField n F) : IsNontrivial F ↔ n ≠ 0 := by
  cases n with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 h
    simp [not_isNontrivial_of_finite F]
  | succ n =>
    obtain ⟨_, hnt, _⟩ := isHigherLocalField_succ_iff.1 h
    simp [hnt]

/-- Every higher local field has a discrete valuative relation (trivial in dimension `0`). -/
theorem isDiscrete (h : IsHigherLocalField n F) : IsDiscrete F := by
  cases n with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 h
    refine ⟨0, zero_lt_one, fun δ hδ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := valuation_surjective δ
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exfalso
      apply not_isNontrivial_of_finite F
      exact ⟨⟨valuation F x, (valuation F).ne_zero_iff.2 hx, hδ.ne⟩⟩
  | succ n => exact (isHigherLocalField_succ_iff.1 h).1

/-- A positive-dimensional higher local field has a nontrivial valuative relation. -/
theorem isNontrivial (h : IsHigherLocalField (n + 1) F) : IsNontrivial F :=
  (isHigherLocalField_succ_iff.1 h).2.1

/-- Every higher local field has a valuative relation of rank at most one. -/
theorem isRankLeOne (h : IsHigherLocalField n F) : IsRankLeOne F := by
  cases n with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 h
    rw [isRankLeOne_iff_mulArchimedean]
    refine ⟨fun _ y hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := valuation_surjective y
    have hx : x ≠ 0 := by rintro rfl; simp at hy
    exact absurd ⟨⟨valuation F x, (valuation F).ne_zero_iff.2 hx, hy.ne'⟩⟩
      (not_isNontrivial_of_finite F)
  | succ n => exact (isHigherLocalField_succ_iff.1 h).2.2.1

/-- A positive-dimensional higher local field has a discrete valuation ring as its valuation
ring. -/
theorem isDiscreteValuationRing_integer (h : IsHigherLocalField (n + 1) F) :
    IsDiscreteValuationRing 𝒪[F] := by
  have := h.isDiscrete
  have := h.isNontrivial
  have := h.isRankLeOne
  exact ValuativeRel.isDiscreteValuationRing_integer

/-- The valuation ring of every higher local field is `𝓂[F]`-adically complete. -/
theorem isAdicComplete_maximalIdeal (h : IsHigherLocalField n F) :
    IsAdicComplete 𝓂[F] 𝒪[F] := by
  cases n with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 h
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp (Finite.isField_of_domain 𝒪[F])]
    infer_instance
  | succ n =>
    have := h.isDiscreteValuationRing_integer
    let _ := ValuativeRel.uniformSpace F
    have := ValuativeRel.isUniformAddGroup F
    have : CompleteSpace F := (isHigherLocalField_succ_iff.1 h).2.2.2.1
    exact TauCeti.isAdicComplete_maximalIdeal F

/-- Every higher local field is complete for its valuation uniformity. -/
theorem completeSpace (h : IsHigherLocalField n F) :
    @CompleteSpace F (ValuativeRel.uniformSpace F) := by
  let _ := ValuativeRel.uniformSpace F
  have := ValuativeRel.isUniformAddGroup F
  have := h.isAdicComplete_maximalIdeal
  exact TauCeti.completeSpace_of_isAdicComplete_maximalIdeal F

/-- The valuation ring of every higher local field is Henselian along its maximal ideal. -/
theorem henselianRing_integer (h : IsHigherLocalField n F) :
    HenselianRing 𝒪[F] 𝓂[F] := by
  have := h.isAdicComplete_maximalIdeal
  infer_instance

/-- **Ring isomorphisms between higher local fields respect the valuations.** The dimensions are not
assumed equal; they are by `TauCeti.IsHigherLocalField.eq_of_ringEquiv`. -/
theorem map_vle_map_iff (hF : IsHigherLocalField m F) (hF' : IsHigherLocalField n F')
    (e : F ≃+* F') (x y : F) : e x ≤ᵥ e y ↔ x ≤ᵥ y := by
  match m, n, hF, hF' with
  | 0, _, hF, _ =>
    have : Finite F := isHigherLocalField_zero_iff.1 hF
    exact (e : F →+* F').map_vle_map_iff_of_finite x y
  | _ + 1, 0, _, hF' =>
    have : Finite F' := isHigherLocalField_zero_iff.1 hF'
    have : Finite F := .of_equiv F' e.symm
    exact (e : F →+* F').map_vle_map_iff_of_finite x y
  | _ + 1, _ + 1, hF, hF' =>
    have := hF.isNontrivial
    have := hF.isRankLeOne
    have := hF.henselianRing_integer
    have := hF'.isDiscrete
    have := hF'.isNontrivial
    have := hF'.isRankLeOne
    exact e.map_vle_map_iff_of_henselianRing x y

/-- **A field is a higher local field for at most one valuative relation**, whatever the
dimensions. -/
theorem valuativeRel_eq {K : Type u} [Field K] {v w : ValuativeRel K}
    (hv : @IsHigherLocalField m K _ v) (hw : @IsHigherLocalField n K _ w) : v = w := by
  ext x y
  exact (@map_vle_map_iff _ _ _ v _ w _ _ hv hw (.refl K) x y).symm

/-- **The valuative relation of the residue field is unique**: the residue field of an
`(n + 1)`-dimensional local field has exactly one valuative relation making it an `n`-dimensional
local field. -/
theorem existsUnique_residue_valuativeRel (h : IsHigherLocalField (n + 1) F) :
    ∃! _ : ValuativeRel 𝓀[F], IsHigherLocalField n 𝓀[F] := by
  obtain ⟨-, -, -, -, v, hv⟩ := isHigherLocalField_succ_iff.1 h
  exact ⟨v, hv, fun _ hw ↦ valuativeRel_eq hw hv⟩

/-- **Transport of structure**: a field isomorphic to an `n`-dimensional local field, by an
isomorphism respecting the valuative relations, is an `n`-dimensional local field. -/
theorem of_ringEquiv (h : IsHigherLocalField n F) (e : F ≃+* F')
    (he : ∀ x y, e x ≤ᵥ e y ↔ x ≤ᵥ y) : IsHigherLocalField n F' := by
  induction n generalizing F F' with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 h
    exact isHigherLocalField_zero_iff.2 (.of_equiv F e)
  | succ n ih =>
    obtain ⟨_, _, _, _, v, hv⟩ := isHigherLocalField_succ_iff.1 h
    let _ : Algebra F F' := (e : F →+* F').toAlgebra
    have halg (x : F) : algebraMap F F' x = e x := by
      rw [RingHom.algebraMap_toAlgebra, RingHom.coe_coe]
    have : ValuativeExtension F F' := ⟨fun {x y} ↦ by simp only [halg, he x y]⟩
    have hsurj : Function.Surjective (ValuativeExtension.mapValueGroupWithZero F F') :=
      ValuativeExtension.mapValueGroupWithZero_surjective_of_forall_exists_veq fun x ↦
        ⟨e.symm x, by simp [halg]⟩
    let eres := e.residueFieldEquivOfVleIff he
    -- Give `𝓀[F']` the relation transported from `𝓀[F]`.
    refine isHigherLocalField_succ_iff.2 ⟨.of_surjective_mapValueGroupWithZero hsurj,
      .of_valuativeExtension F, .of_surjective_mapValueGroupWithZero hsurj, ?_,
      v.comap (eres.symm : 𝓀[F'] →+* 𝓀[F]), ?_⟩
    · let _ := ValuativeRel.uniformSpace F
      have := ValuativeRel.isUniformAddGroup F
      let _ := ValuativeRel.uniformSpace F'
      have := ValuativeRel.isUniformAddGroup F'
      refine ((isUniformEmbedding_algebraMap_of_coinitial F F' fun y hy ↦ ⟨e.symm y, ?_, ?_⟩)
        |>.completeSpace_congr fun y ↦ ⟨e.symm y, by simp [halg]⟩).1 ‹_›
      · simpa using hy
      · simp [halg]
    · let _ := v.comap (eres.symm : 𝓀[F'] →+* 𝓀[F])
      exact ih hv eres fun x y ↦ by simp

/-- **The dimension of a higher local field is determined by the field**: isomorphic higher local
fields have the same dimension. -/
theorem eq_of_ringEquiv (hF : IsHigherLocalField m F) (hF' : IsHigherLocalField n F')
    (e : F ≃+* F') : m = n := by
  induction m generalizing n F F' with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 hF
    have : Finite F' := .of_equiv F e
    simpa [not_isNontrivial_of_finite F', eq_comm] using hF'.isNontrivial_iff
  | succ m ih =>
    cases n with
    | zero =>
      have : Finite F' := isHigherLocalField_zero_iff.1 hF'
      have : Finite F := .of_equiv F' e.symm
      exact absurd (hF.isNontrivial_iff.2 m.succ_ne_zero) (not_isNontrivial_of_finite F)
    | succ n =>
      obtain ⟨-, -, -, -, _, hv⟩ := isHigherLocalField_succ_iff.1 hF
      obtain ⟨-, -, -, -, _, hw⟩ := isHigherLocalField_succ_iff.1 hF'
      rw [ih hv hw (e.residueFieldEquivOfVleIff (map_vle_map_iff hF hF' e))]

end IsHigherLocalField

/-- **One-dimensional local fields are the nonarchimedean local fields**: a complete discretely
valued field has finite residue field if and only if it is locally compact. -/
theorem isHigherLocalField_one_iff [TopologicalSpace F] [IsValuativeTopology F] :
    IsHigherLocalField 1 F ↔ IsNonarchimedeanLocalField F := by
  -- Both topologies are valuative, and the valuative relation determines the topology.
  have htop (t : TopologicalSpace F) (_ : IsValuativeTopology F) :
      t = (valuation F).subgroups_basis.topology := (valuation F).toTopologicalSpace_eq
  obtain rfl : ‹TopologicalSpace F› = ValuativeRel.topologicalSpace F :=
    (htop _ ‹_›).trans (htop _ (ValuativeRel.isValuativeTopology F)).symm
  let _ := ValuativeRel.uniformSpace F
  have := ValuativeRel.isUniformAddGroup F
  simp only [isHigherLocalField_succ_iff, isHigherLocalField_zero_iff]
  constructor
  · rintro ⟨_, _, _, _, _, _⟩
    -- Pass from `valuation F` to `Valued.v`, for which local compactness is stated.
    have : (Valued.v (R := F)).IsRankOneDiscrete := by
      rw [IsValuativeTopology.v_eq_valuation]
      exact isRankOneDiscrete_valuation
    have hint : 𝒪[F] = Valued.integer F :=
      congrArg Valuation.integer IsValuativeTopology.v_eq_valuation.symm
    have : Finite (Valued.ResidueField F) :=
      .of_equiv 𝓀[F] (IsLocalRing.ResidueField.mapEquiv (.subringCongr hint)).toEquiv
    have : LocallyCompactSpace F := Valued.integer.locallyCompactSpace_of_finite_residueField
    exact {}
  · intro _
    classical
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, trivialRel, inferInstance⟩

end TauCeti
