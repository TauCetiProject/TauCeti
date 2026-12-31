/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Regular
public import TauCeti.Algebra.Cluster.Seed.Starfish

import Mathlib.Algebra.MvPolynomial.Division
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# The polynomial ring in two variables as a cluster algebra

For a field `𝕜`, let `R = 𝕜[x, y]` and `z = xy - 1`. The rank-one seed in `Frac(R)` with
mutable coordinate `x`, frozen coordinate `z` and exchange matrix column `(0, 1)` has exchange
relation `x x' = 1 + z`, so `x' = y`. The pairs `(x, x')` of the Starfish lemma only vanish
together at the origin, a prime of height two, so the cluster algebra and the upper cluster
algebra (with `z` not inverted) both lie in `R`. Since `x` and `y` generate `R`, both are equal
to `R`, in every characteristic.

The chart is faithful because `x` and `xy - 1` are algebraically independent: the map
`𝕜[x, y] → 𝕜[X^{±1}, Z^{±1}]` with `x ↦ X` and `y ↦ X⁻¹(1 + Z)` sends them to `X` and `Z`.

## References

* S. Fomin, L. Williams and A. Zelevinsky, *Introduction to Cluster Algebras*, Chapter 6, §6.4
  (Proposition 6.4.1 and Remark 6.4.4).
-/

namespace TauCeti

open MvPolynomial

variable {𝕜 : Type*} [Field 𝕜]

/-- A prime ideal of `𝕜[x, y]` containing both variables does not have height one. -/
private theorem height_ne_one_of_X_mem {p : Ideal (MvPolynomial (Fin 2) 𝕜)} [p.IsPrime]
    (h0 : X 0 ∈ p) (h1 : X 1 ∈ p) : p.height ≠ 1 := by
  intro hp1
  let q : Ideal (MvPolynomial (Fin 2) 𝕜) := Ideal.span {X 0}
  have : q.IsPrime := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr prime_X
  have hbot_lt_q : (⊥ : Ideal (MvPolynomial (Fin 2) 𝕜)) < q :=
    lt_of_le_of_ne bot_le fun h ↦ X_ne_zero (0 : Fin 2) <| by
      have hx0 : X (0 : Fin 2) ∈ q := Ideal.subset_span (Set.mem_singleton _)
      rw [← h] at hx0
      exact Ideal.mem_bot.mp hx0
  have hq_lt_p : q < p := by
    refine lt_of_le_of_ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h0)) fun h ↦ ?_
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (h ▸ h1)
    simpa using congrArg (eval ![0, (1 : 𝕜)]) hg
  have hq1 : 1 ≤ q.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_q
  have hp2 := Ideal.height_add_one_le_of_lt_of_isPrime hq_lt_p
  rw [hp1] at hp2
  exact absurd ((add_le_add hq1 (le_refl (1 : ℕ∞))).trans hp2) (by decide)

-- In `R = ℚ[X, Y]`, `D(X) ⊔ D(Y)` misses only `(X, Y)`, which has height two, so
-- `R[X⁻¹] ∩ R[Y⁻¹] = R` inside `Frac(R)`.
example :
    ⨅ i : Fin 2, Algebra.adjoin (MvPolynomial (Fin 2) ℚ)
      {(algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (X i))⁻¹} =
      (Algebra.ofId (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))).range := by
  refine TauCeti.iInf_adjoin_inv_eq_range_of_satisfiesSerreS_two
    (TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed
      (TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed
        (MvPolynomial (Fin 2) ℚ)))
    (fun i : Fin 2 ↦ X i) (fun i ↦ X_ne_zero i) fun p hp hp1 ↦ ?_
  by_contra hnot
  push Not at hnot
  exact height_ne_one_of_X_mem (hnot 0) (hnot 1) hp1

/-- The coordinates `x` and `z = xy - 1` of the example, as elements of `𝕜[x, y]`. -/
private noncomputable def starfishCoord : Fin 2 → MvPolynomial (Fin 2) 𝕜 :=
  ![X 0, X 0 * X 1 - 1]

/-- The substitution `x ↦ x`, `y ↦ xy - 1` is injective: substituting `x ↦ X`,
`y ↦ X⁻¹(1 + Z)` into the Laurent ring inverts it. -/
private theorem aeval_starfishCoord_injective :
    Function.Injective (aeval (R := 𝕜) (starfishCoord (𝕜 := 𝕜))) := by
  let ψ : MvPolynomial (Fin 2) 𝕜 →ₐ[𝕜] LaurentRing 𝕜 (Fin 2) :=
    aeval ![LaurentRing.X 0,
      (((LaurentRing.unitX 0)⁻¹ : (LaurentRing 𝕜 (Fin 2))ˣ) : LaurentRing 𝕜 (Fin 2)) *
        (1 + LaurentRing.X 1)]
  have hcomp : ψ.comp (aeval starfishCoord) = toLaurent := by
    refine algHom_ext fun i ↦ ?_
    fin_cases i
    · simp [ψ, starfishCoord, toLaurent_X]
    · simp only [Fin.reduceFinMk, Fin.isValue, AlgHom.coe_comp, Function.comp_apply, aeval_X,
        starfishCoord, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, map_one, ψ,
        toLaurent_X]
      rw [← mul_assoc, LaurentRing.X_mul_inv_unitX, one_mul, add_sub_cancel_left]
  refine Function.Injective.of_comp (f := ψ) ?_
  rw [← AlgHom.coe_comp, hcomp]
  exact toLaurent_injective

private theorem starfishCoord_ne_zero (i : Fin 2) : starfishCoord (𝕜 := 𝕜) i ≠ 0 := by
  have h := (map_ne_zero_iff _ (aeval_starfishCoord_injective (𝕜 := 𝕜))).mpr (X_ne_zero i)
  rwa [aeval_X] at h

local notation "F𝕜" => FractionRing (MvPolynomial (Fin 2) 𝕜)

/-- The coordinate units `x` and `xy - 1` in `Frac(𝕜[x, y])`. -/
private noncomputable def starfishUnit (i : Fin 2) : (F𝕜)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin 2) 𝕜) F𝕜 (starfishCoord i))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (starfishCoord_ne_zero i))

/-- Laurent evaluation at `x` and `xy - 1` is a faithful chart of `Frac(𝕜[x, y])`. -/
private theorem aeval_starfishUnit_injective :
    Function.Injective (LaurentRing.aeval (R := 𝕜) (starfishUnit (𝕜 := 𝕜))) := by
  rw [LaurentRing.aeval_injective_iff]
  have h : aeval (fun i ↦ (starfishUnit (𝕜 := 𝕜) i : F𝕜)) =
      (IsScalarTower.toAlgHom 𝕜 (MvPolynomial (Fin 2) 𝕜) F𝕜).comp (aeval starfishCoord) :=
    algHom_ext fun i ↦ by simp [starfishUnit]
  rw [h, AlgHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp aeval_starfishCoord_injective

/-- The embedding of the single mutable index as `0 : Fin 2`. -/
local notation "row₀" => (Function.Embedding.punit (0 : Fin 2) : Unit ↪ Fin 2)

private theorem punit_zero_apply (k : Unit) : row₀ k = 0 :=
  rfl

/-- The extended exchange matrix with column `(0, 1)`. -/
private def starfishMatrix : ExchangeMatrix row₀ :=
  ⟨fun i _ ↦ if i = 0 then 0 else 1, fun _ ↦ 1,
    ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩⟩

/-- The binary rank-one seed with coordinates `x`, `xy - 1` and exchange column `(0, 1)`. -/
private noncomputable def starfishSeed :
    Seed (CoefficientSystem.trivial 𝕜) row₀ 1 F𝕜 :=
  Seed.ofLaurentChart (ExchangeData.binary starfishMatrix)
    (ExchangeData.isNormalized_trivial _) (LaurentRing.aeval starfishUnit)
    aeval_starfishUnit_injective

private theorem starfishSeed_coordinate (i : Fin 2) :
    ((starfishSeed (𝕜 := 𝕜)).chart.monomial (Finsupp.single i 1) : F𝕜) =
      algebraMap (MvPolynomial (Fin 2) 𝕜) F𝕜 (starfishCoord i) := by
  rw [← Seed.laurentChart_X, starfishSeed, Seed.laurentChart_ofLaurentChart, LaurentRing.aeval_X,
    starfishUnit, Units.val_mk0]

private theorem starfishSeed_monomial (a : Fin 2 →₀ ℤ) :
    ((starfishSeed (𝕜 := 𝕜)).chart.monomial a : F𝕜) =
      (a.prod fun i n ↦ starfishUnit i ^ n : (F𝕜)ˣ) := by
  have h := Seed.laurentChart_single (starfishSeed (𝕜 := 𝕜)) a 1
  rw [one_smul, starfishSeed, Seed.laurentChart_ofLaurentChart, LaurentRing.aeval_single,
    one_smul] at h
  exact h.symm

/-- The exchange element of the example is `x⁻¹ (1 + z) = y`. -/
private theorem starfishSeed_exchangeElement :
    (starfishSeed (𝕜 := 𝕜)).exchangeElement () =
      algebraMap (MvPolynomial (Fin 2) 𝕜) F𝕜 (X 1) := by
  have he0 : (starfishSeed (𝕜 := 𝕜)).state.exchangeExponent () 0 = Finsupp.single 0 (-1) := by
    ext i
    fin_cases i
    · exact (ExchangeData.exchangeExponent_apply_row_self _ () 0).trans (by simp)
    · rw [ExchangeData.exchangeExponent_apply_of_ne _ _ _ (by simp [punit_zero_apply])]
      simp [starfishSeed, starfishMatrix]
  have he1 : (starfishSeed (𝕜 := 𝕜)).state.exchangeExponent () 1 =
      Finsupp.single 0 (-1) + Finsupp.single 1 1 := by
    ext i
    fin_cases i
    · exact (ExchangeData.exchangeExponent_apply_row_self _ () 1).trans (by simp)
    · rw [ExchangeData.exchangeExponent_apply_of_ne _ _ _ (by simp [punit_zero_apply])]
      simp [starfishSeed, starfishMatrix]
  have hx : algebraMap (MvPolynomial (Fin 2) 𝕜) F𝕜 (X 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero 0)
  rw [Seed.exchangeElement_of_binary _ _ (by simp [starfishSeed]), he0, he1,
    starfishSeed_monomial, starfishSeed_monomial, Finsupp.prod_single_index (by simp),
    Finsupp.prod_add_index_of_disjoint (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp)]
  simp only [zpow_neg, zpow_one, Units.val_mul, Units.val_inv_eq_inv_val, starfishUnit,
    Units.val_mk0, starfishCoord, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul,
    map_one]
  field_simp
  ring

/-- **Starfish check for `𝕜[x, y]`.** For every field `𝕜`, there is a binary rank-one seed in
`Frac(𝕜[x, y])` with mutable coordinate `x`, frozen coordinate `xy - 1`, exchange column `(0, 1)`
and exchange element `y`, whose cluster algebra and upper cluster algebra (with the frozen
coordinate not inverted) are both the image of `𝕜[x, y]`. -/
public theorem exists_seed_clusterAlgebra_eq_range_mvPolynomial :
    ∃ s : Seed (CoefficientSystem.trivial 𝕜) row₀ 1 F𝕜,
      s.state.IsBinary ∧
      (∀ i, s.state.exchange.matrix i () = if i = 0 then 0 else 1) ∧
      (s.chart.monomial (Finsupp.single 0 1) : F𝕜) =
        algebraMap (MvPolynomial (Fin 2) 𝕜) F𝕜 (X 0) ∧
      (s.chart.monomial (Finsupp.single 1 1) : F𝕜) =
        algebraMap (MvPolynomial (Fin 2) 𝕜) F𝕜 (X 0 * X 1 - 1) ∧
      s.exchangeElement () = algebraMap (MvPolynomial (Fin 2) 𝕜) F𝕜 (X 1) ∧
      s.clusterAlgebra ∅ = (IsScalarTower.toAlgHom 𝕜 (MvPolynomial (Fin 2) 𝕜) F𝕜).range ∧
      s.upperClusterAlgebra ∅ = (IsScalarTower.toAlgHom 𝕜 (MvPolynomial (Fin 2) 𝕜) F𝕜).range := by
  let s := starfishSeed (𝕜 := 𝕜)
  have hle : s.upperClusterAlgebra ∅ ≤
      (IsScalarTower.toAlgHom 𝕜 (MvPolynomial (Fin 2) 𝕜) F𝕜).range := by
    refine s.upperClusterAlgebra_le_of_starfish_of_isIntegrallyClosed ∅ starfishCoord
      (fun _ ↦ X 1) (fun i ↦ (starfishSeed_coordinate i).symm)
      (fun _ ↦ starfishSeed_exchangeElement.symm) (fun _ h ↦ h.elim)
      fun p _ hp1 ↦ ⟨fun i j hij ↦ (hij rfl).elim, fun _ ↦ ?_⟩
    by_contra h
    push Not at h
    exact height_ne_one_of_X_mem h.1 h.2 hp1
  have hE : IsUnit (s.exchangeElement ()) := by
    rw [starfishSeed_exchangeElement, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero 1)
  obtain ⟨t, ht⟩ := (s.exists_isMutation_iff ()).mpr hE
  have hmem : ∀ r ∈ Set.range (X : Fin 2 → MvPolynomial (Fin 2) 𝕜),
      algebraMap (MvPolynomial (Fin 2) 𝕜) F𝕜 r ∈ s.clusterAlgebra ∅ := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · have h := s.coordinate_mem_clusterAlgebra (.refl s) ∅ 0
      rwa [starfishSeed_coordinate] at h
    · have h := s.mutable_coordinate_mem_clusterAlgebra ht.step.reachable ∅ ()
      rwa [ht.coordinate_eq, starfishSeed_exchangeElement] at h
  have hU := s.upperClusterAlgebra_eq_range_of_adjoin_eq_top ∅ hle adjoin_range_X fun r hr ↦
    s.clusterAlgebra_le_upperClusterAlgebra_of_commRing ∅ (hmem r hr)
  refine ⟨s, by simp [s, starfishSeed], fun _ ↦ by simp [s, starfishSeed, starfishMatrix],
    starfishSeed_coordinate 0, starfishSeed_coordinate 1, starfishSeed_exchangeElement,
    (s.clusterAlgebra_eq_upperClusterAlgebra_of_adjoin_eq_top ∅ hle adjoin_range_X hmem).trans hU,
    hU⟩

end TauCeti
