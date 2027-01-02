/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.Topology.Algebra.Valued.Integer

import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.Analysis.Normed.Field.Approximation
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# `ℂ_p` is separable and densely normed

The field `ℂ_[p]` of `p`-adic complex numbers is the completion of an algebraic closure of
`ℚ_[p]`. It contains the countable set of algebraic numbers, the elements algebraic over `ℚ`, as
a dense subset. Indeed the image of the algebraic closure of `ℚ_[p]` is dense, and each of its
elements is a limit of algebraic numbers: approximate its minimal polynomial over `ℚ_[p]` by one
over `ℚ` and take a nearby root (`IsAlgebraic.mem_closure_setOf_isAlgebraic`).

Separability is what makes `ℂ_p` fail to be spherically complete, so that the closed unit disc
over `ℂ_p` has points of type (4).

Because `PadicAlgCl p` and `ℂ_[p]` are algebraically closed nontrivially normed fields, their
positive norms are dense in `(0, ∞)`, making both fields densely normed. The file also compares the
valuation with the norm, records `‖p‖ = p⁻¹ < 1` (also `‖p‖ < 1` in `PadicAlgCl p`) and the
residue characteristic, provides the integral coefficient inclusion and topological
nilpotence of `ζ - 1` for `p`-th roots of unity, and packages the ring of integers of
`PadicAlgCl p` as a valuation subring.

## Main results

* `PadicComplex.valuation_coe`: the real value of the valuation is the norm.
* `PadicComplexInt.mem_iff_norm_le_one`: `𝓞_ℂ_[p]` is the closed unit ball of the norm.
* `PadicComplexInt.integers_normedFieldValuation`: `𝓞_ℂ_[p]` is the ring of integers of `ℂ_[p]`
  for the norm-induced valuation `NormedField.valuation`.
* `PadicComplexInt.isUnit_iff_norm_coe_eq_one`, `PadicComplexInt.dvd_iff_norm_coe_le`: units and
  divisibility in `𝓞_ℂ_[p]` read off from the norm.
* `PadicComplexInt.integerEquiv`: hence the identity ring isomorphism from `𝓞_ℂ_[p]` to the
  valuation ring `𝒪[ℂ_[p]]` of `NormedField.valuation`.
* `PadicComplexInt.isAdicComplete_span_p`, `PadicComplexInt.instIsIntegrallyClosed`,
  `PadicComplexInt.instIsAbsolutelyIntegrallyClosed`: `𝓞_ℂ_[p]` is `p`-adically complete,
  integrally closed, and absolutely integrally closed.
* `PadicComplex.residueFieldCharP`: the residue field of `𝓞_ℂ_[p]` has characteristic `p`.
* `PadicComplex.instIsLinearTopologyInt`, `PadicComplex.instCompleteSpaceInt`: the integers
  of `ℂ_p` are complete and linearly topologized.
* `PadicComplex.integralCoefficientMap`: the continuous, injective inclusion `ℤ_[p] →+* 𝓞_ℂ_[p]`.
* `PadicComplex.isTopologicallyNilpotent_sub_one`: `ζ - 1` is topologically nilpotent
  if `ζ ^ p = 1`.
* `PadicComplex.norm_p`: `‖p‖ = p⁻¹` in `ℂ_[p]`.
* `PadicComplex.norm_p_lt_one`, `PadicAlgCl.norm_p_lt_one`: `‖p‖ < 1` in `ℂ_[p]` and in
  `PadicAlgCl p`.
* `PadicComplex.mem_range_coe_of_isIntegral`, `PadicComplex.mem_range_coe_algHom`: every element
  of `ℂ_[p]` integral over `ℚ_[p]` (and in particular the image of any element algebraic over
  `ℚ_[p]` under a `ℚ_[p]`-algebra map into `ℂ_[p]`) lies in the image of `PadicAlgCl p`.
* `PadicComplex.existsUnique_algHom_algebraMap_comp_eq`: a ring homomorphism into `ℂ_[p]` from an
  algebraic `ℤ_[p]`-algebra, compatible with `ℤ_[p] → ℂ_[p]`, factors uniquely through
  `PadicAlgCl p`.
* `PadicComplex.dense_setOf_isAlgebraic`: the algebraic numbers are dense in `ℂ_[p]`.
* `PadicComplex.separableSpace`: `ℂ_[p]` is a separable space.
* `PadicComplex.denselyNormedField`: the completed field `ℂ_[p]` is densely normed.
* `PadicAlgCl.integerValuationSubring`: the ring of integers of `PadicAlgCl p` as a valuation
  subring, characterised by `PadicAlgCl.mem_integerValuationSubring` (norm at most `1`) and
  `PadicAlgCl.mem_nonunits_integerValuationSubring` (nonunits: norm less than `1`).
* `AbsoluteValue.valuationSubring_eq_comap_integerValuationSubring`: the valuation subring of an
  absolute value `x ↦ ‖e x‖`, for an embedding `e` in `PadicAlgCl p`, is the preimage of the ring
  of integers.

## References

* A. M. Robert, *A Course in p-adic Analysis*, Graduate Texts in Mathematics 198, Springer, 2000,
  Chapter 3, for the density of the algebraic numbers in `ℂ_p` and the separability of `ℂ_p`.
-/

public section

open scoped Topology

namespace PadicComplex

variable (p : ℕ) [Fact p.Prime]

/-- The real value of the valuation on `ℂ_[p]` is its norm. -/
theorem valuation_coe (x : ℂ_[p]) : ((Valued.v x : NNReal) : ℝ) = ‖x‖ := by
  rw [PadicComplex.norm_eq_norm]
  simp [Valuation.norm_def, RankOne.hom_eq_embedding, Valuation.embedding_restrict]

variable {p} in
/-- An element of `ℂ_[p]` lies in `𝓞_ℂ_[p]` exactly when its norm is at most `1`. -/
@[simp]
theorem _root_.PadicComplexInt.mem_iff_norm_le_one {x : ℂ_[p]} : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, valuation_coe,
    NNReal.coe_one]

/-- `𝓞_ℂ_[p]` is the ring of integers of `ℂ_[p]` for the valuation induced by its norm. -/
theorem _root_.PadicComplexInt.integers_normedFieldValuation :
    (NormedField.valuation (K := ℂ_[p])).Integers 𝓞_ℂ_[p] :=
  have hmem (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ NormedField.valuation x ≤ 1 :=
    PadicComplexInt.mem_iff_norm_le_one.trans
      (Valued.integer.mem_iff.symm.trans (Valuation.mem_integer_iff _ _))
  { hom_inj := Subtype.val_injective
    map_le_one x := (hmem x).1 x.property
    exists_of_le_one {x} hx := ⟨⟨x, (hmem x).2 hx⟩, rfl⟩ }

variable {p} in
/-- An element of `𝓞_ℂ_[p]` is a unit exactly when its norm is `1`. -/
theorem _root_.PadicComplexInt.isUnit_iff_norm_coe_eq_one {x : 𝓞_ℂ_[p]} :
    IsUnit x ↔ ‖(x : ℂ_[p])‖ = 1 := by
  rw [(PadicComplexInt.integers_normedFieldValuation p).isUnit_iff_valuation_eq_one,
    ValuationSubring.algebraMap_apply, NormedField.valuation_apply, ← NNReal.coe_eq_one,
    coe_nnNorm]

variable {p} in
/-- In `𝓞_ℂ_[p]`, `x` divides `y` exactly when `‖y‖ ≤ ‖x‖`. -/
theorem _root_.PadicComplexInt.dvd_iff_norm_coe_le {x y : 𝓞_ℂ_[p]} :
    x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ := by
  rw [(PadicComplexInt.integers_normedFieldValuation p).dvd_iff_le, ← NNReal.coe_le_coe]
  simp only [ValuationSubring.algebraMap_apply, NormedField.valuation_apply, coe_nnNorm]

section NormValuation

-- Below, `𝒪[ℂ_[p]]` is the valuation ring of the norm valuation `NormedField.valuation`, the ring
-- to which statements about general nonarchimedean fields apply; without this it would be
-- `𝓞_ℂ_[p]` itself, the valuation ring of Mathlib's valuation `PadicComplex.valued`.
open scoped NormedField in
attribute [local instance high] NormedField.toValued

open scoped Valued

/-- The identity ring isomorphism from `𝓞_ℂ_[p]` to the valuation ring `𝒪[ℂ_[p]]` of the norm
valuation `NormedField.valuation`; both are the closed unit ball of `ℂ_[p]`. Statements about the
valuation ring of a general nonarchimedean field reach `𝓞_ℂ_[p]` along it. -/
noncomputable def _root_.PadicComplexInt.integerEquiv : 𝓞_ℂ_[p] ≃+* 𝒪[ℂ_[p]] :=
  (PadicComplexInt.integers_normedFieldValuation p).equivInteger

/-- `PadicComplexInt.integerEquiv` is the identity on the underlying elements of `ℂ_[p]`. -/
@[simp]
theorem _root_.PadicComplexInt.coe_integerEquiv (a : 𝓞_ℂ_[p]) :
    ((PadicComplexInt.integerEquiv p a : 𝒪[ℂ_[p]]) : ℂ_[p]) = a :=
  (PadicComplexInt.integers_normedFieldValuation p).coe_equivInteger_apply a

end NormValuation

/-- The norm of `p` in `ℂ_[p]` is `p⁻¹`. -/
@[simp]
theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

/-- `‖p‖ < 1` in `ℂ_[p]`. -/
theorem norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)

-- These instances reuse the valued-integer proofs: the underlying subtypes are definitionally
-- equal, but typeclass search does not unfold `PadicComplexInt` to match their instance heads.
/-- The integers of `ℂ_p` have a linear topology. -/
instance instIsLinearTopologyInt : IsLinearTopology 𝓞_ℂ_[p] 𝓞_ℂ_[p] :=
  inferInstanceAs (IsLinearTopology (Valued.integer ℂ_[p]) (Valued.integer ℂ_[p]))

/-- The integers of `ℂ_p` are complete for the induced uniformity. -/
instance instCompleteSpaceInt : CompleteSpace 𝓞_ℂ_[p] :=
  inferInstanceAs (CompleteSpace (Valued.integer ℂ_[p]))

/-- `𝓞_ℂ_[p]` is `p`-adically complete and separated. -/
instance _root_.PadicComplexInt.isAdicComplete_span_p :
    IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] :=
  (PadicComplexInt.integers_normedFieldValuation p).isAdicComplete_span_singleton
    (norm_p_lt_one p)

/-- `𝓞_ℂ_[p]` is integrally closed. -/
instance _root_.PadicComplexInt.instIsIntegrallyClosed : IsIntegrallyClosed 𝓞_ℂ_[p] :=
  (PadicComplexInt.integers_normedFieldValuation p).isIntegrallyClosed

/-- `𝓞_ℂ_[p]` is absolutely integrally closed. -/
instance _root_.PadicComplexInt.instIsAbsolutelyIntegrallyClosed :
    TauCeti.IsAbsolutelyIntegrallyClosed 𝓞_ℂ_[p] :=
  .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]

/-- The residue field of the integers of `ℂ_p` has characteristic `p`. -/
instance residueFieldCharP : CharP (IsLocalRing.ResidueField 𝓞_ℂ_[p]) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
  rw [← map_natCast (IsLocalRing.residue 𝓞_ℂ_[p]), IsLocalRing.residue_eq_zero_iff]
  apply (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).2
  rw [← NNReal.coe_lt_coe, valuation_coe]
  exact norm_p_lt_one p

/-- The coefficient inclusion from the p-adic integers into the integers of `ℂ_p`. -/
noncomputable def integralCoefficientMap : ℤ_[p] →+* 𝓞_ℂ_[p] :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun x ↦
    PadicComplexInt.mem_iff_norm_le_one.2 (by simpa using x.norm_le_one)

@[simp]
theorem integralCoefficientMap_coe (x : ℤ_[p]) :
    (integralCoefficientMap p x : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) := (rfl)

/-- The integral coefficient inclusion is continuous for the induced p-adic topologies. -/
theorem continuous_integralCoefficientMap : Continuous (integralCoefficientMap p) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p] |>.comp continuous_subtypeVal).subtype_mk _

/-- Extending integral coefficients to `ℂ_p` loses no information. -/
theorem integralCoefficientMap_injective : Function.Injective (integralCoefficientMap p) := by
  intro x y h
  apply Subtype.ext
  exact (algebraMap ℚ_[p] ℂ_[p]).injective (congrArg Subtype.val h)

/-- The translated constant term of a `p`-th root of unity is topologically nilpotent. -/
theorem isTopologicallyNilpotent_sub_one (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) :
    IsTopologicallyNilpotent (ζ - 1) := by
  have hres : IsLocalRing.residue _ (ζ - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p)
    simp only [map_sub, map_one, sub_pow_char, one_pow, ← map_pow, hζ, sub_self]
  have hm := (IsLocalRing.residue_eq_zero_iff (ζ - 1)).1 hres
  have hv := (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).1 hm
  have hn : ‖((ζ - 1 : 𝓞_ℂ_[p]) : ℂ_[p])‖ < 1 := by
    rw [← valuation_coe]
    exact_mod_cast hv
  exact tendsto_subtype_rng.mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn)

variable {p} in
/-- Every element of `ℂ_p` that is integral over `ℚ_p` lies in the image of `PadicAlgCl p`. -/
theorem mem_range_coe_of_isIntegral {x : ℂ_[p]} (hx : IsIntegral ℚ_[p] x) :
    x ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) := by
  obtain ⟨y, hy⟩ := hx.mem_range_algebraMap_of_minpoly_splits (K := PadicAlgCl p)
    (IsAlgClosed.splits _)
  exact ⟨y, by rwa [← PadicComplex.coe_eq] at hy⟩

variable {p} in
/-- The image of an element `r` algebraic over `ℚ_p` under any `ℚ_p`-algebra homomorphism
`γ : R →ₐ[ℚ_p] ℂ_p` lies in `PadicAlgCl p`. -/
theorem mem_range_coe_algHom {R : Type*} [Ring R] [Algebra ℚ_[p] R]
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) {r : R} (hr : IsAlgebraic ℚ_[p] r) :
    γ r ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) :=
  mem_range_coe_of_isIntegral (hr.isIntegral.map γ)

variable {p} in
/-- A ring homomorphism `γ : R →+* ℂ_[p]` from an algebraic `ℤ_[p]`-algebra `R` that extends the
canonical map `ℤ_[p] → ℂ_[p]` factors uniquely through a `ℤ_[p]`-algebra homomorphism
`δ : R →ₐ[ℤ_[p]] PadicAlgCl p`. -/
theorem existsUnique_algHom_algebraMap_comp_eq {R : Type*} [Ring R] [Algebra ℤ_[p] R]
    [Algebra.IsAlgebraic ℤ_[p] R] (γ : R →+* ℂ_[p])
    (hγ : ∀ c : ℤ_[p],
      γ (algebraMap ℤ_[p] R c) = algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] c)) :
    ∃! δ : R →ₐ[ℤ_[p]] PadicAlgCl p,
      (algebraMap (PadicAlgCl p) ℂ_[p]).comp (δ : R →+* PadicAlgCl p) = γ := by
  have : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := ⟨fun c ↦ by
    simpa only [algebraMap_smul] using
      uniformContinuous_const_smul (M := ℚ_[p]) (X := PadicAlgCl p) (algebraMap ℤ_[p] ℚ_[p] c)⟩
  have : IsScalarTower ℤ_[p] (PadicAlgCl p) ℂ_[p] :=
    UniformSpace.Completion.instIsScalarTower ℤ_[p] (PadicAlgCl p) (PadicAlgCl p)
  have : FaithfulSMul ℤ_[p] (PadicAlgCl p) := .trans ℤ_[p] ℚ_[p] (PadicAlgCl p)
  let γ' : R →ₐ[ℤ_[p]] ℂ_[p] := { γ with
    commutes' c := (hγ c).trans <| by
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (PadicAlgCl p) ℂ_[p],
        IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
        ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]] }
  refine (existsUnique_congr fun δ ↦ ?_).mp
    (TauCeti.IsAlgClosed.existsUnique_algHom_comp_eq ℤ_[p] R (PadicAlgCl p) ℂ_[p] γ')
  exact AlgHom.ext_iff.trans RingHom.ext_iff.symm

variable {p} in
/-- Any `k`-th root (`k ≠ 0`) in `ℂ_[p]` of an element of `PadicAlgCl p` already lies in
`PadicAlgCl p`. -/
theorem exists_coe_eq_of_pow_eq_coe {k : ℕ} (hk : k ≠ 0) {a : PadicAlgCl p} {y : ℂ_[p]}
    (hy : y ^ k = ((a : PadicAlgCl p) : ℂ_[p])) :
    ∃ x : PadicAlgCl p, x ^ k = a ∧ ((x : PadicAlgCl p) : ℂ_[p]) = y := by
  obtain ⟨P, hP_mon, hP_root⟩ :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a).map
      (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
  obtain ⟨x, hx⟩ := mem_range_coe_of_isIntegral (p := p) (x := y)
    ⟨P.comp (Polynomial.X ^ k), hP_mon.comp (Polynomial.monic_X_pow k) (by simp [hk]), by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, hy]; exact hP_root⟩
  have hpow_coe : ((x ^ k : PadicAlgCl p) : ℂ_[p]) = ((x : PadicAlgCl p) : ℂ_[p]) ^ k :=
    map_pow (algebraMap (PadicAlgCl p) ℂ_[p]) x k
  exact ⟨x, UniformSpace.Completion.coe_inj.mp (hpow_coe.trans (hx.symm ▸ hy)), hx⟩

/-- **The algebraic numbers are dense in `ℂ_[p]`.** -/
theorem dense_setOf_isAlgebraic : Dense {x : ℂ_[p] | IsAlgebraic ℚ x} := by
  have hℚ : DenseRange (algebraMap ℚ ℚ_[p]) := by
    rw [show ⇑(algebraMap ℚ ℚ_[p]) = Rat.cast from funext (eq_ratCast _)]
    exact Padic.denseRange_ratCast p
  refine dense_closure.mp <|
    Dense.mono ?_ (UniformSpace.Completion.denseRange_coe (X := PadicAlgCl p))
  rintro _ ⟨x, rfl⟩
  rw [coe_eq]
  exact ((Algebra.IsAlgebraic.isAlgebraic x).algebraMap (A := ℂ_[p])).mem_closure_setOf_isAlgebraic
    hℚ

/-- **`ℂ_[p]` is separable**: the countable set of algebraic numbers is dense. -/
instance separableSpace : TopologicalSpace.SeparableSpace ℂ_[p] :=
  ⟨⟨_, Algebraic.countable ℚ ℂ_[p], dense_setOf_isAlgebraic p⟩⟩

/-- **`ℂ_[p]` is densely normed**: as an algebraically closed nontrivially normed field, its
positive norms are dense in `(0, ∞)`. -/
noncomputable instance denselyNormedField : DenselyNormedField ℂ_[p] where
  -- `by` enters a private proof context, keeping `Analysis.Normed.Field.Basic` a private import
  lt_norm_lt _ _ := by exact NormedField.exists_lt_norm_lt_of_isAlgClosed ℂ_[p]

-- Ensure that `DenselyNormedField` induces the existing normed and nontrivially normed field
-- instances on `ℂ_[p]`.
example : (inferInstance : NormedField ℂ_[p]) = PadicComplex.normedField p := by
  with_reducible_and_instances rfl

example :
    (inferInstance : NontriviallyNormedField ℂ_[p]) = PadicComplex.nontriviallyNormedField p := by
  with_reducible_and_instances rfl

end PadicComplex

/-- The elements of `ℂ_[p]` algebraic over any embedded field are dense. -/
theorem TauCeti.PadicComplex.denseRange_algebraicClosure {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Algebra K ℂ_[p]] :
    DenseRange (algebraicClosure K ℂ_[p]).val := by
  let := (algebraMap K ℂ_[p]).charZero
  refine (PadicComplex.dense_setOf_isAlgebraic p).mono fun x hx ↦ ?_
  exact ⟨⟨x, mem_algebraicClosure_iff.mpr ((Set.mem_ofPred.mp hx).tower_top K)⟩, rfl⟩

namespace PadicAlgCl

variable (p : ℕ) [Fact p.Prime]

/-- `‖p‖ < 1` in `PadicAlgCl p`. -/
theorem norm_p_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicComplex.norm_extends, PadicComplex.coe_natCast]
  exact PadicComplex.norm_p_lt_one p

/-- The ring of integers of `PadicAlgCl p`, as a valuation subring: the elements of norm at
most `1` for the `p`-adic valuation. -/
noncomputable def integerValuationSubring : ValuationSubring (PadicAlgCl p) :=
  Valued.v.valuationSubring

variable {p}

/-- An element of `PadicAlgCl p` lies in its ring of integers exactly when its norm is at
most `1`. -/
@[simp]
theorem mem_integerValuationSubring {x : PadicAlgCl p} :
    x ∈ integerValuationSubring p ↔ ‖x‖ ≤ 1 := by
  rw [integerValuationSubring, Valuation.mem_valuationSubring_iff, ← Valuation.mem_integer_iff]
  exact Valued.integer.mem_iff

/-- An element of `PadicAlgCl p` is a nonunit of its ring of integers exactly when its norm
is less than `1`. -/
@[simp]
theorem mem_nonunits_integerValuationSubring {x : PadicAlgCl p} :
    x ∈ (integerValuationSubring p).nonunits ↔ ‖x‖ < 1 := by
  rw [integerValuationSubring, ValuationSubring.mem_nonunits_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one,
    PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]

/-- The ring of integers of `PadicAlgCl p` is the ring of integers of its valued-field
valuation. -/
theorem integers_integerValuationSubring :
    Valuation.Integers (Valued.v : Valuation (PadicAlgCl p) _)
      (integerValuationSubring p).toSubring :=
  Valuation.integer.integers _

/-- The integer valuation subring of `PadicAlgCl p` equals the valuation subring of
`NormedField.valuation`. -/
theorem integerValuationSubring_eq_normedField_valuationSubring :
    integerValuationSubring p =
      (NormedField.valuation (K := PadicAlgCl p)).valuationSubring := by
  ext x
  simp only [mem_integerValuationSubring, Valuation.mem_valuationSubring_iff,
    NormedField.valuation_apply]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

end PadicAlgCl

/-- The valuation subring of a nonarchimedean absolute value `x ↦ ‖e x‖`, for an embedding `e` in
`ℚ_pᵃˡᵍ`, is the preimage under `e` of the ring of integers of `ℚ_pᵃˡᵍ`. -/
theorem AbsoluteValue.valuationSubring_eq_comap_integerValuationSubring {L : Type*} [Field L]
    {p : ℕ} [Fact p.Prime] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {e : L →+* PadicAlgCl p} (he : ∀ x, w x = ‖e x‖) :
    w.valuationSubring hw = (PadicAlgCl.integerValuationSubring p).comap e := by
  ext x
  rw [ValuationSubring.mem_comap, PadicAlgCl.mem_integerValuationSubring,
    AbsoluteValue.mem_valuationSubring_iff, he]
