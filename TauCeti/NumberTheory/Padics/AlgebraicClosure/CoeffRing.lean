/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.RingTheory.Valuation.NormNormalization

import Mathlib.Algebra.AlgebraicCard
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.Analysis.Normed.Field.Dense
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.NormedAlgebra
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# p-adic coefficient rings in the algebraic closure of `ℚ_p`

Let `p` be a prime and `PadicAlgCl p` the algebraic closure of `ℚ_p` equipped with its unique
ultrametric norm extending that of `ℚ_p`. A *p-adic coefficient ring*
(`TauCeti.PadicAlgCl.CoeffRing p`) is the ring of integers `𝒪[PadicAlgCl p] ∩ K` of a finite
Galois intermediate field `K : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p)`, viewed as a
`ℤ_p`-subalgebra of `PadicAlgCl p`.

These coefficient rings form a directed system ordered by inclusion whose union is the valuation
ring `𝒪[PadicAlgCl p]`. Each `O : CoeffRing p` is a compact discrete valuation ring that is finite
and free as a `ℤ_p`-module, with finite residue field and finite quotients by all nonzero ideals.
Divisibility in `O.val` is characterized by the norm (equivalently, by `AddValuation.ofNorm`), so
the canonical inclusion `O.toInteger : O.val →+* 𝒪[PadicAlgCl p]` reflects divisibility.

Each `O` carries a canonical normalized length `O.normLength : ℕ∞ →+ WithTop ℝ`, sending `n` to
`n * (-Real.logb p ‖ϖ‖)` for any uniformizer `ϖ` of `O.val` and `⊤` to `⊤`. This rescales the
discrete valuation `IsDiscreteValuationRing.addVal O.val` to match the normalized `p`-adic
valuation `AddValuation.ofNorm (p : ℝ)` on `PadicAlgCl p` (where `p` has valuation `1`), allowing
lengths and polynomial valuations to be compared compatibly across directed inclusions `O ≤ O'`.

## Main definitions

* `TauCeti.PadicAlgCl.integerSubalgebra`: `𝒪[PadicAlgCl p]` as a `ℤ_p`-subalgebra of
  `PadicAlgCl p`.
* `TauCeti.PadicAlgCl.CoeffRing`: the subtype of `ℤ_p`-subalgebras of `PadicAlgCl p` arising as
  rings of integers of finite Galois extensions of `ℚ_p` inside `PadicAlgCl p`.
* `TauCeti.PadicAlgCl.CoeffRing.ofField`: the coefficient ring associated to a finite Galois
  intermediate field `K` of `PadicAlgCl p / ℚ_p`.
* `TauCeti.PadicAlgCl.CoeffRing.toInteger`: the canonical inclusion `O.val →+* 𝒪[PadicAlgCl p]`.
* `TauCeti.PadicAlgCl.CoeffRing.normLength`: the canonical rescaling `ℕ∞ →+ WithTop ℝ` matching
  `IsDiscreteValuationRing.addVal O.val` with `AddValuation.ofNorm (p : ℝ)` on `PadicAlgCl p`.

## Main results

* `TauCeti.PadicAlgCl.CoeffRing.instModuleFinite`, `instModuleFree`,
  `instIsDiscreteValuationRing`, `instCompactSpace`, `instHasFiniteQuotients`,
  `instFiniteResidueField`, `isClosed`: algebraic and topological structure of each coefficient
  ring.
* `TauCeti.PadicAlgCl.CoeffRing.exists_countable_forall_mem`: countably many coefficient rings
  cover the closed unit ball of `PadicAlgCl p`.
* `TauCeti.PadicAlgCl.CoeffRing.instIsDirectedOrder`, `eventually_mem`,
  `eventually_exists_toInteger_eq`, `eventually_exists_isPrimitiveRoot`: directed-limit lifting
  into sufficiently large coefficient rings.
* `TauCeti.PadicAlgCl.CoeffRing.toInteger_dvd_iff`: `O.toInteger` reflects divisibility.
* `TauCeti.PadicAlgCl.CoeffRing.isUnit_natCast_of_not_dvd`: any natural number not divisible by `p`
  is a unit in every coefficient ring.
* `TauCeti.PadicAlgCl.CoeffRing.instAlgebraInteger`,
  `TauCeti.PadicAlgCl.CoeffRing.instIsLocalHomAlgebraMapInteger`: `𝒪[PadicAlgCl p]` is an algebra
  over each coefficient ring `O`, with local structure map, so its residue field `κ` is an
  `O`-algebra; `TauCeti.PadicAlgCl.CoeffRing.continuous_algebraMap_residueField`: the reduction
  `O → κ` is continuous for the discrete topology on `κ`.
* `TauCeti.PadicAlgCl.CoeffRing.addVal_p_le_finrank`: if a coefficient ring `O` is contained in a
  finite intermediate extension `K / ℚ_[p]`, then `addVal O.val (p : O.val) ≤ finrank ℚ_[p] K`.
* `TauCeti.PadicAlgCl.CoeffRing.normLength_addVal`, `normLength_addVal_natCast`,
  `normLength_addVal_p`, `normLength_addVal_eval₂`: compatibility of `normLength` with
  `AddValuation.ofNorm (p : ℝ)` and multivariate polynomial evaluation across inclusions `O ≤ O'`.

## Provenance

Adapted from `lsernau/grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`), files
`grh/src/Lib/General/NumberTheory/CoefficientRings.lean`,
`grh/src/Lib/General/NumberTheory/CoefficientInclusion.lean`,
`grh/src/Lib/General/NumberTheory/LargeResidueField.lean` (`New.Selmer.addVal_ell_le_finrank`), and
`grh/src/Lib/General/NumberTheory/PadicLimitsValuation.lean`, with subsequent edits from
`leanprover-community/riemann-hypothesis` (commits `47fcde57c4`, `dba5aded4b`, `481b12ae76`,
`05482aea96`, `c062f892f6`, `8fb11c2f6e`), unified onto `TauCeti`'s `AddValuation.ofNorm`,
`Valued.integer`, and `TauCeti.PadicAlgCl.isIntegral_of_norm_le_one` APIs.
`exists_countable_forall_mem` isolates a step of the proof of `New.eventually_exists_isLatticeIn`
in `grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean` of the same grh-lean
commit.
-/

public section

noncomputable section

open IsDiscreteValuationRing IsLocalRing Valued
open scoped NNReal

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime]

/-- The valuation ring `𝒪[PadicAlgCl p]` viewed as a `ℤ_p`-subalgebra of `PadicAlgCl p`. -/
def integerSubalgebra (p : ℕ) [Fact p.Prime] : Subalgebra ℤ_[p] (PadicAlgCl p) :=
  { (𝒪[PadicAlgCl p]).toSubsemiring with
    algebraMap_mem' := fun r ↦ Valued.integer.mem_iff.2 <| by
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
        PadicInt.algebraMap_eq_coe_ringHom]
      exact (PadicAlgCl.norm_extends p _).trans_le (PadicInt.norm_coe_ringHom_le_one r) }

/-- An element of `PadicAlgCl p` belongs to `integerSubalgebra p` iff its norm is at most `1`. -/
@[simp]
theorem mem_integerSubalgebra_iff {x : PadicAlgCl p} : x ∈ integerSubalgebra p ↔ ‖x‖ ≤ 1 :=
  Valued.integer.mem_iff

/-- The p-adic coefficient rings inside `PadicAlgCl p`: the `ℤ_p`-subalgebras cut out as
`𝒪[PadicAlgCl p] ∩ K` for finite Galois extensions `K` of `ℚ_p` inside `PadicAlgCl p`. -/
abbrev CoeffRing (p : ℕ) [Fact p.Prime] : Type :=
  Set.range fun K : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p) ↦
    integerSubalgebra p ⊓ K.toSubalgebra.restrictScalars ℤ_[p]

namespace CoeffRing

/-- The coefficient ring `𝒪[PadicAlgCl p] ∩ K` attached to a finite Galois intermediate field `K`
of `PadicAlgCl p / ℚ_p`. -/
def ofField (K : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p)) : CoeffRing p :=
  ⟨integerSubalgebra p ⊓ K.toSubalgebra.restrictScalars ℤ_[p], K, rfl⟩

/-- Every coefficient ring is of the form `ofField K` for some finite Galois intermediate field
`K` of `PadicAlgCl p / ℚ_p`. -/
theorem ofField_surjective : Function.Surjective (ofField (p := p)) :=
  fun ⟨_, K, hK⟩ ↦ ⟨K, Subtype.ext hK⟩

/-- An element of `PadicAlgCl p` lies in `ofField K` iff it has norm at most `1` and lies in `K`. -/
@[simp]
theorem mem_ofField_iff {K : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p)}
    {x : PadicAlgCl p} :
    x ∈ (ofField K).val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField := by
  simp only [ofField, Algebra.mem_inf, mem_integerSubalgebra_iff, Subalgebra.mem_restrictScalars,
    IntermediateField.mem_toSubalgebra]

/-- Every coefficient ring is cut out by some finite Galois extension `K` of `ℚ_p` inside
`PadicAlgCl p`. -/
theorem exists_mem_iff (O : CoeffRing p) :
    ∃ K : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p),
      ∀ x : PadicAlgCl p, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField := by
  obtain ⟨K, rfl⟩ := ofField_surjective O
  exact ⟨K, fun _ ↦ mem_ofField_iff⟩

open Filter Topology in
/-- The elements of every coefficient ring are fixed on a neighborhood of the identity in the
absolute Galois group. -/
theorem eventually_fixed (O : CoeffRing p) :
    ∀ᶠ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1,
      ∀ o : O.val, s (o : PadicAlgCl p) = o := by
  obtain ⟨K, hK⟩ := O.exists_mem_iff
  have h := (IntermediateField.fixingSubgroup_isOpen K.toIntermediateField).mem_nhds
    K.toIntermediateField.fixingSubgroup.one_mem
  exact Filter.mem_of_superset h fun s hs o ↦
    (K.toIntermediateField.mem_fixingSubgroup_iff s).mp hs _ ((hK o).mp o.property).2

/-- Elements of a coefficient ring have norm at most `1`. -/
@[simp]
theorem norm_le_one {O : CoeffRing p} (x : O.val) : ‖(x : PadicAlgCl p)‖ ≤ 1 := by
  obtain ⟨K, rfl⟩ := ofField_surjective O
  exact (mem_ofField_iff.1 x.property).1

/-- Inclusion of coefficient rings `ofField K₁ ≤ ofField K₂` is equivalent to `K₁ ≤ K₂`. -/
@[simp]
theorem ofField_le_iff {K₁ K₂ : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p)} :
    ofField K₁ ≤ ofField K₂ ↔ K₁ ≤ K₂ := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦
    mem_ofField_iff.2 ⟨(mem_ofField_iff.1 hx).1, h (mem_ofField_iff.1 hx).2⟩⟩
  obtain ⟨m, hm⟩ := TauCeti.exists_pow_mul_norm_le_one (p := p) x
  have hpx_mem : (p : PadicAlgCl p) ^ m * x ∈ (ofField K₁).val :=
    mem_ofField_iff.2 ⟨hm, mul_mem (pow_mem (natCast_mem _ p) m) hx⟩
  have hpx_K₂ : (p : PadicAlgCl p) ^ m * x ∈ K₂.toIntermediateField :=
    (mem_ofField_iff.1 (h hpx_mem)).2
  have hp_ne : (p : PadicAlgCl p) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← mul_div_cancel_left₀ x hp_ne]
  exact div_mem hpx_K₂ (pow_mem (natCast_mem _ p) m)

/-- `ofField` is monotone with respect to inclusion. -/
theorem ofField_mono : Monotone (ofField (p := p)) :=
  fun _ _ h ↦ ofField_le_iff.2 h

/-- `ofField` is injective. -/
theorem ofField_injective : Function.Injective (ofField (p := p)) :=
  fun _ _ h ↦ le_antisymm (ofField_le_iff.1 h.le) (ofField_le_iff.1 h.ge)

/-! ### Algebraic and topological structure -/

/-- Every coefficient ring is a finite `ℤ_p`-module. -/
instance instModuleFinite (O : CoeffRing p) : Module.Finite ℤ_[p] O.val := by
  obtain ⟨K, rfl⟩ := ofField_surjective O
  have hfin : Module.Finite ℤ_[p] (integralClosure ℤ_[p] K.toIntermediateField) :=
    IsIntegralClosure.finite ℤ_[p] ℚ_[p] K (integralClosure ℤ_[p] K)
  let incl : integralClosure ℤ_[p] K.toIntermediateField →ₐ[ℤ_[p]] PadicAlgCl p :=
    (K.toIntermediateField.val.restrictScalars ℤ_[p]).comp (integralClosure ℤ_[p] K).val
  refine .of_fg ((hfin.fg_top.map incl.toLinearMap).of_le
    (S := (ofField K).val.toSubmodule) fun x hx ↦ ?_)
  obtain ⟨hnorm, hmem⟩ := mem_ofField_iff.1 hx
  exact ⟨⟨⟨x, hmem⟩, IntermediateField.coe_isIntegral_iff.mp (isIntegral_of_norm_le_one hnorm)⟩,
    trivial, rfl⟩

/-- Every coefficient ring is a free `ℤ_p`-module. -/
instance instModuleFree (O : CoeffRing p) : Module.Free ℤ_[p] O.val :=
  Module.free_of_finite_type_torsion_free'

/-- In a coefficient ring, `x` divides `y` iff `‖y‖ ≤ ‖x‖`. -/
theorem dvd_iff_norm_le {O : CoeffRing p} {x y : O.val} :
    x ∣ y ↔ ‖(y : PadicAlgCl p)‖ ≤ ‖(x : PadicAlgCl p)‖ := by
  obtain ⟨K, rfl⟩ := ofField_surjective O
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    simpa [Subalgebra.coe_mul, norm_mul] using
      mul_le_of_le_one_right (norm_nonneg (x : PadicAlgCl p)) (norm_le_one c)
  · have hmem (z : (ofField K).val) : (z : PadicAlgCl p) ∈ K.toIntermediateField :=
      (mem_ofField_iff.1 z.property).2
    have hnorm : ‖(y : PadicAlgCl p) / (x : PadicAlgCl p)‖ ≤ 1 := by
      simpa [norm_div] using div_le_one_of_le₀ hle (norm_nonneg _)
    have hquot : (y : PadicAlgCl p) / (x : PadicAlgCl p) ∈ (ofField K).val :=
      mem_ofField_iff.2 ⟨hnorm, div_mem (hmem y) (hmem x)⟩
    have hzero (hx : (x : PadicAlgCl p) = 0) : (y : PadicAlgCl p) = 0 := by
      simpa [hx] using hle
    exact ⟨⟨(y : PadicAlgCl p) / (x : PadicAlgCl p), hquot⟩,
      Subtype.ext (mul_div_cancel_of_imp' hzero).symm⟩

/-- An element of a coefficient ring is a unit iff its norm equals `1`. -/
theorem isUnit_iff_norm_eq_one {O : CoeffRing p} {x : O.val} :
    IsUnit x ↔ ‖(x : PadicAlgCl p)‖ = 1 := by
  simp [isUnit_iff_dvd_one, dvd_iff_norm_le, le_antisymm_iff]

/-- A nonzero element of a coefficient ring has positive norm in `PadicAlgCl p`. -/
theorem norm_pos_of_ne_zero {O : CoeffRing p} {x : O.val} (hx : x ≠ 0) :
    0 < ‖(x : PadicAlgCl p)‖ :=
  norm_pos_iff.2 fun h ↦ hx (Subtype.ext h)

/-- A nonunit of a coefficient ring has norm strictly less than `1` in `PadicAlgCl p`. -/
theorem norm_lt_one_of_not_isUnit {O : CoeffRing p} {x : O.val} (hx : ¬IsUnit x) :
    ‖(x : PadicAlgCl p)‖ < 1 :=
  lt_of_le_of_ne (norm_le_one x) fun h ↦ hx (isUnit_iff_norm_eq_one.2 h)

/-- Any element `x` of a coefficient ring `O` with `‖x‖ < 1` satisfies `p ∣ x ^ e` for some
`e : ℕ`. -/
theorem exists_dvd_pow_of_norm_lt_one {O : CoeffRing p} {x : O.val}
    (h : ‖(x : PadicAlgCl p)‖ < 1) : ∃ e : ℕ, (p : O.val) ∣ x ^ e := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (norm_pos_of_ne_zero (NeZero.ne (p : O.val))) h
  exact ⟨e, dvd_iff_norm_le.2 (by simpa [norm_pow] using he.le)⟩

/-- Any natural number `m` not divisible by `p` is a unit in every coefficient ring `O`. -/
theorem isUnit_natCast_of_not_dvd (O : CoeffRing p) {m : ℕ} (hm : ¬ p ∣ m) :
    IsUnit (m : O.val) := by
  simpa using (PadicInt.isUnit_natCast_iff.mpr hm).map (algebraMap ℤ_[p] O.val)

/-- Every coefficient ring is a discrete valuation ring. -/
instance instIsDiscreteValuationRing (O : CoeffRing p) : IsDiscreteValuationRing O.val :=
  haveI : IsNoetherianRing O.val := .of_finite ℤ_[p] O.val
  have htotal (x y : O.val) : x ∣ y ∨ y ∣ x := by simp [dvd_iff_norm_le, le_total]
  haveI : ValuationRing O.val := ValuationRing.iff_dvd_total.2 ⟨htotal⟩
  { not_a_field' :=
      Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field ℤ_[p]) _ }

/-- If a coefficient ring `O` is contained in a finite extension `K` of `ℚ_[p]` inside
`PadicAlgCl p`, then its ramification index `addVal O.val p` is at most `[K : ℚ_[p]]`. -/
theorem addVal_p_le_finrank (O : CoeffRing p) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] (hK : ∀ x ∈ O.val, x ∈ K) :
    IsDiscreteValuationRing.addVal O.val (p : O.val) ≤ Module.finrank ℚ_[p] K := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O.val
  let d : ℕ := (minpoly ℚ_[p] (ϖ : PadicAlgCl p)).natDegree
  have hnorm : ‖(ϖ : PadicAlgCl p)‖ < 1 := norm_lt_one_of_not_isUnit hϖ.not_isUnit
  have hdvd : (p : O.val) ∣ ϖ ^ d := by
    rw [dvd_iff_norm_le]
    push_cast
    rw [norm_pow, TauCeti.norm_natCast_p]
    exact TauCeti.norm_pow_natDegree_minpoly_le (Algebra.IsAlgebraic.isAlgebraic _) hnorm
  have hdeg : d ≤ Module.finrank ℚ_[p] K := by
    simpa only [d, K.minpoly_eq] using
      minpoly.natDegree_le (A := ℚ_[p]) (⟨(ϖ : PadicAlgCl p), hK _ ϖ.property⟩ : K)
  calc
    IsDiscreteValuationRing.addVal O.val (p : O.val)
        ≤ IsDiscreteValuationRing.addVal O.val (ϖ ^ d) :=
      IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdvd
    _ = d := hϖ.addVal_pow d
    _ ≤ Module.finrank ℚ_[p] K := Nat.cast_le.mpr hdeg

/-- Every coefficient ring is compact, being a finite module over the compact ring `ℤ_p`. -/
instance instCompactSpace (O : CoeffRing p) : CompactSpace O.val :=
  Module.Finite.compactSpace ℤ_[p] O.val

/-- Every coefficient ring has finite quotients by nonzero ideals. -/
instance instHasFiniteQuotients (O : CoeffRing p) : Ring.HasFiniteQuotients O.val where
  finiteQuotient hI := AddSubgroup.quotient_finite_of_isOpen _ (isOpen_iff.mpr hI)

/-- The residue field of every coefficient ring is finite. -/
instance instFiniteResidueField (O : CoeffRing p) : Finite (ResidueField O.val) :=
  Ring.HasFiniteQuotients.finiteQuotient (IsDiscreteValuationRing.not_a_field O.val)

/-- Every coefficient ring is closed in `PadicAlgCl p`, being compact. -/
theorem isClosed (O : CoeffRing p) : IsClosed (O.val : Set (PadicAlgCl p)) :=
  (isCompact_iff_compactSpace.mpr (instCompactSpace O)).isClosed

/-- The inclusion of a coefficient ring in `PadicAlgCl p` is continuous. -/
theorem continuous_algebraMap (O : CoeffRing p) : Continuous (algebraMap O.val (PadicAlgCl p)) :=
  continuous_subtypeVal

/-! ### Directed system and inclusions into `𝒪[PadicAlgCl p]` -/

/-- `CoeffRing p` is nonempty (containing `ofField ⊥`, the integers of `ℚ_p` inside
`PadicAlgCl p`). -/
instance instNonempty : Nonempty (CoeffRing p) :=
  ⟨ofField ⊥⟩

/-- The coefficient rings are directed by inclusion. -/
instance instIsDirectedOrder : IsDirectedOrder (CoeffRing p) :=
  have hmono : Monotone fun K : FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p) ↦
      K.toSubalgebra.restrictScalars ℤ_[p] := fun _ _ h ↦ h
  (monotone_const.inf hmono).directed_le.directedOn_range.isDirectedOrder

/-- For any finite subset `s` of `PadicAlgCl p`, some coefficient ring contains all elements of
`ℚ_p(s)` of norm at most `1`. -/
theorem exists_mem_of_mem_adjoin (s : Set (PadicAlgCl p)) [Finite s] :
    ∃ O : CoeffRing p, ∀ x ∈ IntermediateField.adjoin ℚ_[p] s, ‖x‖ ≤ 1 → x ∈ O.val :=
  ⟨ofField (FiniteGaloisIntermediateField.adjoin ℚ_[p] s),
    fun _ hx hnorm ↦ mem_ofField_iff.2 ⟨hnorm, IntermediateField.le_normalClosure _ hx⟩⟩

/-- Every element of `PadicAlgCl p` of norm at most `1` belongs to all sufficiently large
coefficient rings. -/
theorem eventually_mem {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) :
    ∀ᶠ O : CoeffRing p in Filter.atTop, x ∈ O.val := by
  obtain ⟨O, hO⟩ := exists_mem_of_mem_adjoin ({x} : Set (PadicAlgCl p))
  exact (Filter.eventually_ge_atTop O).mono fun _ hle ↦
    hle (hO x (IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)) hx)

/-- Countably many coefficient rings cover the closed unit ball of `PadicAlgCl p`. -/
theorem exists_countable_forall_mem :
    ∃ S : Set (CoeffRing p), S.Countable ∧ ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ∃ O ∈ S, x ∈ O.val := by
  -- The elements algebraic over `ℚ` form a countable set `D` generating `PadicAlgCl p` over `ℚ_p`;
  -- a ring containing `ℚ_p(t)` for every finite `t ⊆ D` suffices.
  let D : Set (PadicAlgCl p) := algebraicClosure ℚ (PadicAlgCl p)
  have hD : D.Countable := (Algebraic.countable ℚ (PadicAlgCl p)).mono fun _ ↦
    mem_algebraicClosure_iff.mp
  have := (Set.countable_ofPred_finite_subset hD).to_subtype
  choose O hO using fun t : {t : Set (PadicAlgCl p) | t.Finite ∧ t ⊆ D} ↦
    haveI := t.property.1.to_subtype; exists_mem_of_mem_adjoin t.val
  refine ⟨Set.range O, Set.countable_range O, fun x hx ↦ ?_⟩
  have htop := TauCeti.IntermediateField.adjoin_algebraicClosure_eq_top_of_denseRange
    (Ω := PadicAlgCl p) (Padic.denseRange_ratCast p)
  obtain ⟨T, hTD, hT⟩ := IntermediateField.exists_finset_of_mem_adjoin
    (htop.symm ▸ IntermediateField.mem_top : x ∈ _)
  exact ⟨O ⟨T, T.finite_toSet, hTD⟩, Set.mem_range_self _, hO _ _ hT hx⟩

/-- The canonical inclusion of a coefficient ring `O` into `𝒪[PadicAlgCl p]`. -/
def toInteger (O : CoeffRing p) : O.val →+* 𝒪[PadicAlgCl p] :=
  O.val.val.toRingHom.codRestrict 𝒪[PadicAlgCl p] fun x ↦ Valued.integer.mem_iff.2 (norm_le_one x)

/-- Coercing `O.toInteger x` to `PadicAlgCl p` recovers the underlying element `x`. -/
@[simp]
theorem coe_toInteger {O : CoeffRing p} (x : O.val) :
    (O.toInteger x : PadicAlgCl p) = (x : PadicAlgCl p) :=
  (rfl)

/-- The canonical inclusion `O.toInteger : O.val →+* 𝒪[PadicAlgCl p]` is injective. -/
theorem toInteger_injective (O : CoeffRing p) : Function.Injective O.toInteger :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : 𝒪[PadicAlgCl p] ↦ (z : PadicAlgCl p)) h)

/-- Inclusion `O ≤ O'` commutes with the canonical inclusions into `𝒪[PadicAlgCl p]`. -/
@[simp]
theorem toInteger_inclusion {O O' : CoeffRing p} (hO : O ≤ O') (x : O.val) :
    O'.toInteger (Subalgebra.inclusion hO x) = O.toInteger x :=
  Subtype.ext (rfl)

/-- Composing `O'.toInteger` with `Subalgebra.inclusion hO` yields `O.toInteger`. -/
theorem toInteger_comp_inclusion {O O' : CoeffRing p} (hO : O ≤ O') :
    O'.toInteger.comp (Subalgebra.inclusion hO).toRingHom = O.toInteger :=
  RingHom.ext (toInteger_inclusion hO)

/-- The inclusion `O.toInteger : O.val →+* 𝒪[PadicAlgCl p]` preserves and reflects divisibility. -/
@[simp]
theorem toInteger_dvd_iff {O : CoeffRing p} {x y : O.val} :
    O.toInteger x ∣ O.toInteger y ↔ x ∣ y := by
  rw [Valued.integer.dvd_iff_norm_le, coe_toInteger, coe_toInteger, dvd_iff_norm_le]

/-- Any finite family of elements of `𝒪[PadicAlgCl p]` lifts to all sufficiently large coefficient
rings. -/
theorem eventually_exists_toInteger_eq {σ : Type*} [Finite σ] (x : σ → 𝒪[PadicAlgCl p]) :
    ∀ᶠ O : CoeffRing p in Filter.atTop,
      ∃ x' : σ → O.val, ∀ j : σ, O.toInteger (x' j) = x j := by
  have hmem : ∀ᶠ O : CoeffRing p in Filter.atTop, ∀ j : σ, (x j : PadicAlgCl p) ∈ O.val :=
    Filter.eventually_all.2 fun j ↦ eventually_mem (Valued.integer.norm_le_one (x j))
  filter_upwards [hmem] with O hO
  exact ⟨fun j ↦ ⟨(x j : PadicAlgCl p), hO j⟩, fun j ↦ Subtype.ext (coe_toInteger _)⟩

/-- For every positive order `k : ℕ` (`k ≠ 0`), all sufficiently large coefficient rings contain a
primitive `k`-th root of unity. -/
theorem eventually_exists_isPrimitiveRoot (k : ℕ) (hk : k ≠ 0) :
    ∀ᶠ O : CoeffRing p in Filter.atTop, ∃ ζ : O.val, IsPrimitiveRoot ζ k := by
  have : NeZero (k : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) k
  filter_upwards [eventually_mem (hζ.isOfFinOrder hk).norm_eq_one.le] with O hO
  exact ⟨⟨ζ, hO⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ⟩

/-! ### Normalized `p`-adic valuation and rescaled length -/

/-- In a coefficient ring, `x` divides `y` iff
`AddValuation.ofNorm b hb x ≤ AddValuation.ofNorm b hb y` for any base `b > 1`. -/
theorem dvd_iff_ofNorm_le {O : CoeffRing p} {b : ℝ} (hb : 1 < b) {x y : O.val} :
    x ∣ y ↔
      AddValuation.ofNorm b hb (x : PadicAlgCl p) ≤
        AddValuation.ofNorm b hb (y : PadicAlgCl p) := by
  rw [dvd_iff_norm_le, AddValuation.ofNorm_le_ofNorm_iff hb]

/-- Any two uniformizers of a coefficient ring `O` have the same norm in `PadicAlgCl p`. -/
theorem norm_eq_of_irreducible {O : CoeffRing p} {ϖ₁ ϖ₂ : O.val}
    (h₁ : Irreducible ϖ₁) (h₂ : Irreducible ϖ₂) :
    ‖(ϖ₁ : PadicAlgCl p)‖ = ‖(ϖ₂ : PadicAlgCl p)‖ := by
  obtain ⟨u, hu⟩ := associated_of_irreducible O.val h₁ h₂
  have hunit : ‖((u : O.val) : PadicAlgCl p)‖ = 1 := isUnit_iff_norm_eq_one.1 u.isUnit
  rw [← hu, Subalgebra.coe_mul, norm_mul, hunit, mul_one]

private lemma neg_logb_norm_pos {O : CoeffRing p} {x : O.val}
    (hx₀ : x ≠ 0) (hxu : ¬IsUnit x) :
    0 < -Real.logb p ‖(x : PadicAlgCl p)‖ :=
  neg_pos.2 <|
    Real.logb_neg TauCeti.one_lt_natCast_p (norm_pos_of_ne_zero hx₀)
      (norm_lt_one_of_not_isUnit hxu)

/-- The canonical normalized length `O.normLength : ℕ∞ →+ WithTop ℝ` of a coefficient ring `O`:
it sends `n : ℕ` to `n * (-Real.logb p ‖ϖ‖)` for any uniformizer `ϖ` of `O.val`, and `⊤` to `⊤`.
Because any two uniformizers have the same norm, this map is independent of the choice of `ϖ`. -/
def normLength (O : CoeffRing p) : ℕ∞ →+ WithTop ℝ where
  toFun := ENat.map
    ({ toFun := fun n : ℕ ↦
        (n : ℝ) * (-Real.logb p ‖((exists_irreducible O.val).choose : PadicAlgCl p)‖)
       map_zero' := by simp
       map_add' := fun _ _ ↦ by push_cast; ring } : ℕ →+ ℝ)
  map_zero' := by simp
  map_add' a b := WithTop.map_add _ a b

/-- The normalized length of `⊤` is `⊤`. -/
@[simp]
theorem normLength_top (O : CoeffRing p) : O.normLength ⊤ = ⊤ :=
  (rfl)

/-- For any uniformizer `ϖ` of `O.val`, the normalized length of `n : ℕ` is
`n * (-Real.logb p ‖ϖ‖)`. -/
theorem normLength_natCast_of_irreducible {O : CoeffRing p} {ϖ : O.val} (hϖ : Irreducible ϖ)
    (n : ℕ) :
    O.normLength n = (((n : ℝ) * (-Real.logb p ‖(ϖ : PadicAlgCl p)‖) : ℝ) : WithTop ℝ) := by
  have hnorm := norm_eq_of_irreducible (exists_irreducible O.val).choose_spec hϖ
  simp [normLength, hnorm]

/-- The normalized length of `addVal O.val x` equals the normalized `p`-adic valuation
`AddValuation.ofNorm (p : ℝ)` of `x` in `PadicAlgCl p`. -/
@[simp]
theorem normLength_addVal (O : CoeffRing p) (x : O.val) :
    O.normLength (addVal O.val x) =
      AddValuation.ofNorm (p : ℝ) TauCeti.one_lt_natCast_p (x : PadicAlgCl p) := by
  set ϖ := (exists_irreducible O.val).choose
  have hϖ : Irreducible ϖ := (exists_irreducible O.val).choose_spec
  have hb : 1 < ‖(ϖ : PadicAlgCl p)‖⁻¹ :=
    (one_lt_inv₀ (norm_pos_of_ne_zero hϖ.ne_zero)).2 (norm_lt_one_of_not_isUnit hϖ.not_isUnit)
  have hval : AddValuation.ofNorm ‖(ϖ : PadicAlgCl p)‖⁻¹ hb (x : PadicAlgCl p) =
      (addVal O.val x).map ((↑) : ℕ → ℝ) :=
    AddValuation.ofNorm_map_eq_addVal O.val.val.toRingHom norm_le_one hb hϖ (inv_inv _).symm x
  have hcoeff : Real.log ‖(ϖ : PadicAlgCl p)‖⁻¹ / Real.log p =
      -Real.logb p ‖(ϖ : PadicAlgCl p)‖ := by
    rw [Real.log_inv, neg_div, Real.logb]
  rw [AddValuation.ofNorm_eq_map_ofNorm hb TauCeti.one_lt_natCast_p (x : PadicAlgCl p), hval]
  cases addVal O.val x with
  | top => rfl
  | coe n =>
    rw [normLength_natCast_of_irreducible hϖ n, ENat.map_natCast, WithTop.map_coe, hcoeff,
      mul_comm]

/-- For any uniformizer `ϖ` of `O.val`, `O.normLength 1` equals `AddValuation.ofNorm (p : ℝ)` of
`ϖ`. -/
theorem normLength_one_of_irreducible {O : CoeffRing p} {ϖ : O.val} (hϖ : Irreducible ϖ) :
    O.normLength 1 = AddValuation.ofNorm (p : ℝ) TauCeti.one_lt_natCast_p (ϖ : PadicAlgCl p) := by
  rw [← addVal_uniformizer hϖ, normLength_addVal]

/-- The normalized length of `addVal O.val (n : O.val)` for a nonzero natural number `n` is the
`p`-adic multiplicity `multiplicity p n`. -/
theorem normLength_addVal_natCast (O : CoeffRing p) {n : ℕ} (hn : n ≠ 0) :
    O.normLength (addVal O.val (n : O.val)) = ((multiplicity p n : ℝ) : WithTop ℝ) := by
  rw [normLength_addVal, AddValuation.ofNorm_eq_coe_iff]
  simp [TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hn), Padic.valuation_natCast]

/-- The normalized length of `addVal O.val (p : O.val)` is `1`. -/
theorem normLength_addVal_p (O : CoeffRing p) :
    O.normLength (addVal O.val (p : O.val)) = ((1 : ℝ) : WithTop ℝ) := by
  rw [normLength_addVal, AddValuation.ofNorm_eq_coe_iff]
  simp [TauCeti.norm_natCast_p, Real.rpow_neg_one]

/-- Multiplying an `ℕ∞`-valued length by a natural number scales its normalized length by `k`. -/
@[simp]
theorem normLength_natCast_mul (O : CoeffRing p) (k : ℕ) (g : ℕ∞) :
    O.normLength (k * g) = k • O.normLength g := by
  rw [← nsmul_eq_mul, map_nsmul]

/-- `O.normLength` is strictly monotone. -/
theorem normLength_strictMono (O : CoeffRing p) : StrictMono O.normLength := by
  have hϖ := (exists_irreducible O.val).choose_spec
  have hc := neg_logb_norm_pos hϖ.ne_zero hϖ.not_isUnit
  exact WithTop.strictMono_map_iff.2 fun _ _ h ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hc

/-- `O.normLength` is monotone. -/
@[gcongr]
theorem normLength_mono (O : CoeffRing p) : Monotone O.normLength :=
  O.normLength_strictMono.monotone

/-- Every normalized length is nonnegative. -/
theorem normLength_nonneg (O : CoeffRing p) (g : ℕ∞) :
    ((0 : ℝ) : WithTop ℝ) ≤ O.normLength g :=
  (map_zero O.normLength).symm.trans_le (O.normLength_mono (zero_le (a := g)))

/-- For coefficient rings `O ≤ O'`, a multivariate polynomial `P` over `O.val`, and a point `x` in
`O'.val`, the normalized length of `addVal O'.val (P(x))` equals the normalized `p`-adic valuation
of the corresponding value in `𝒪[PadicAlgCl p]`. -/
theorem normLength_addVal_eval₂ {O O' : CoeffRing p} (hO : O ≤ O') {σ : Type*}
    (P : MvPolynomial σ O.val) (x : σ → O'.val) :
    O'.normLength (addVal O'.val (P.eval₂ (Subalgebra.inclusion hO).toRingHom x)) =
      AddValuation.ofNorm (p : ℝ) TauCeti.one_lt_natCast_p
        (MvPolynomial.eval (fun j : σ ↦ O'.toInteger (x j)) (P.map O.toInteger) :
          PadicAlgCl p) := by
  rw [normLength_addVal, ← coe_toInteger, MvPolynomial.eval₂_comp_left, toInteger_comp_inclusion,
    MvPolynomial.eval_map, Function.comp_def]

/-! ### Coefficient rings as rings of scalars for the residue field of `PadicAlgCl p` -/

section Algebra

open Polynomial

variable (O : CoeffRing p)

/-- The valuation ring `𝒪[PadicAlgCl p]` is an algebra over each coefficient ring, by
inclusion. -/
instance instAlgebraInteger : Algebra O.val 𝒪[PadicAlgCl p] :=
  O.toInteger.toAlgebra

/-- The structure map of the `O`-algebra `𝒪[PadicAlgCl p]` is the inclusion `O.toInteger`. -/
theorem algebraMap_integer_eq : algebraMap O.val 𝒪[PadicAlgCl p] = O.toInteger :=
  RingHom.algebraMap_toAlgebra _

/-- `O ⊆ 𝒪[PadicAlgCl p] ⊆ PadicAlgCl p` is a tower of algebras. -/
instance instIsScalarTowerInteger : IsScalarTower O.val 𝒪[PadicAlgCl p] (PadicAlgCl p) :=
  .of_algebraMap_eq fun x ↦ by
    rw [algebraMap_integer_eq]
    -- Both structure maps to `PadicAlgCl p` are the subtype coercions.
    exact (coe_toInteger x).symm

/-- The inclusion of a coefficient ring in `𝒪[PadicAlgCl p]` is a local homomorphism: in both
rings the units are the elements of norm `1`. -/
instance instIsLocalHomAlgebraMapInteger : IsLocalHom (algebraMap O.val 𝒪[PadicAlgCl p]) where
  map_nonunit x hx := by
    rw [algebraMap_integer_eq] at hx
    exact isUnit_iff_dvd_one.2 (toInteger_dvd_iff.1 (by simpa using hx.dvd))

/-- The reduction of `x : O` in the residue field of `PadicAlgCl p` is the residue of `x`. -/
theorem algebraMap_residueField_apply (x : O.val) :
    algebraMap O.val 𝓀[PadicAlgCl p] x = residue 𝒪[PadicAlgCl p] (O.toInteger x) := by
  rw [IsScalarTower.algebraMap_apply O.val 𝒪[PadicAlgCl p] 𝓀[PadicAlgCl p],
    algebraMap_integer_eq, ResidueField.algebraMap_eq]

variable {O} in
/-- If a polynomial `r` over a coefficient ring `O` and a polynomial `q` over the valuation ring of
`PadicAlgCl p` agree over `PadicAlgCl p`, then they have the same reduction to the residue field of
`PadicAlgCl p`. -/
theorem map_residueField_eq_map_residue {r : O.val[X]} {q : 𝒪[PadicAlgCl p][X]}
    (h : q.map (algebraMap 𝒪[PadicAlgCl p] (PadicAlgCl p)) =
      r.map (algebraMap O.val (PadicAlgCl p))) :
    r.map (algebraMap O.val 𝓀[PadicAlgCl p]) = q.map (residue 𝒪[PadicAlgCl p]) := by
  have h : q = r.map (algebraMap O.val 𝒪[PadicAlgCl p]) := by
    refine map_injective _ (IsFractionRing.injective 𝒪[PadicAlgCl p] (PadicAlgCl p)) ?_
    rw [h, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  rw [h, Polynomial.map_map, ← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

variable [TopologicalSpace 𝓀[PadicAlgCl p]] [DiscreteTopology 𝓀[PadicAlgCl p]]

/-- The reduction map from a coefficient ring to the residue field of `PadicAlgCl p`, with the
discrete topology, is continuous: its kernel is the open unit ball. -/
theorem continuous_algebraMap_residueField :
    Continuous (algebraMap O.val 𝓀[PadicAlgCl p]) := by
  refine continuous_of_continuousAt_zero (algebraMap O.val 𝓀[PadicAlgCl p]) ?_
  rw [ContinuousAt, map_zero, nhds_discrete 𝓀[PadicAlgCl p], Filter.tendsto_pure]
  have h : ∀ᶠ x : O.val in nhds 0, ‖(x : PadicAlgCl p)‖ < 1 :=
    (continuous_subtypeVal.norm).continuousAt.eventually_lt_const (by simp)
  filter_upwards [h] with x hx
  rw [algebraMap_residueField_apply, Valued.integer.residue_eq_zero_iff_norm_lt_one]
  rwa [coe_toInteger]

/-- The residue field of `PadicAlgCl p`, with the discrete topology, is a topological module over
each coefficient ring. -/
instance instContinuousSMulResidueField : ContinuousSMul O.val 𝓀[PadicAlgCl p] :=
  continuousSMul_of_algebraMap _ _ (continuous_algebraMap_residueField O)

end Algebra

end CoeffRing

end TauCeti.PadicAlgCl
