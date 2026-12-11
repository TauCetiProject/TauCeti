/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.Cluster.Seed.Word
public import TauCeti.Algebra.MvPolynomial.Laurent.Exchange
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial

import TauCeti.Algebra.Cluster.ExchangeData.Regular
import TauCeti.Algebra.MvPolynomial.Laurent.Regular

/-!
# Generating classical seeds and regular mutation

At unit parameter one, a seed chart in an ambient semiring is a Laurent chart, identifying the
Laurent ring with the full-inversion chart algebra (`TauCeti.Seed.laurentChartEquiv`). A
generating chart extends to an identification of the ambient semiring with the total quotient
of the Laurent ring. Such charts can mutate exactly when their formal numerator is regular.
The Laurent exchange involution identifies the new chart with the old total quotient.
Over a commutative ring, admissibility in the zero-column directions therefore suffices for
mutation in every direction.
-/

public section

namespace TauCeti.Seed

open LaurentRing

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I}

local notation "T" => TotalQuotient (LaurentRing R I)

/-- At unit parameter one, a based seed chart evaluates the ordinary Laurent ring. -/
noncomputable def laurentChart (s : Seed c row 1 B) : LaurentRing R I →ₐ[R] B :=
  (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) s.chart).val

/-- The Laurent chart is the untwisting of the based seed chart at unit parameter one. -/
theorem laurentChart_eq_untwistedEquiv (s : Seed c row 1 B) :
    s.laurentChart = (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) s.chart).val :=
  (rfl)

/-- The Laurent chart evaluates a monomial at the corresponding based monomial. -/
@[simp] theorem laurentChart_single (s : Seed c row 1 B) (a : I →₀ ℤ) (r : R) :
    s.laurentChart (AddMonoidAlgebra.single a r) = r • (s.chart.monomial a : B) :=
  BasedChart.untwistedEquiv_apply_single _ _ _ _

/-- The Laurent chart sends each variable to the corresponding seed coordinate. -/
@[simp] theorem laurentChart_X (s : Seed c row 1 B) (i : I) :
    s.laurentChart (X i) = (s.chart.monomial (Finsupp.single i 1) : B) := by
  simp [X_def]

/-- The Laurent chart of a seed is injective. -/
theorem laurentChart_injective (s : Seed c row 1 B) : Function.Injective s.laurentChart :=
  (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) s.chart).property

/-- The range of `s.laurentChart` is the full-inversion chart algebra. -/
theorem laurentChart_range (s : Seed c row 1 B) :
    s.laurentChart.range = s.chartAlgebra Set.univ := by
  rw [chartAlgebra_univ_eq_range, laurentChart_eq_untwistedEquiv, BasedChart.untwistedEquiv_apply]
  ext b
  simp only [AlgHom.mem_range, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    refine ⟨QuantumTorus.untwistedEquiv (1 : Rˣ) s.form (fun _ _ ↦ one_zpow _) q, ?_⟩
    simp only [AlgEquiv.symm_apply_apply]

/-- The `R`-algebra isomorphism between the Laurent ring and the full-inversion chart algebra of
a seed at unit parameter one. -/
noncomputable def laurentChartEquiv (s : Seed c row 1 B) :
    LaurentRing R I ≃ₐ[R] s.chartAlgebra Set.univ :=
  (AlgEquiv.ofInjective s.laurentChart s.laurentChart_injective).trans
    (Subalgebra.equivOfEq _ _ s.laurentChart_range)

@[simp]
theorem coe_laurentChartEquiv_apply (s : Seed c row 1 B) (p : LaurentRing R I) :
    (s.laurentChartEquiv p : B) = s.laurentChart p :=
  (rfl)

@[simp]
theorem laurentChart_laurentChartEquiv_symm (s : Seed c row 1 B)
    (x : s.chartAlgebra Set.univ) :
    s.laurentChart (s.laurentChartEquiv.symm x) = (x : B) := by
  simpa only [← coe_laurentChartEquiv_apply] using
    congrArg Subtype.val (s.laurentChartEquiv.apply_symm_apply x)

/-- Unique characterization of `laurentChartEquiv.symm`: `p` is the preimage of `x` iff
`s.laurentChart p = x`. -/
theorem laurentChartEquiv_symm_eq_iff (s : Seed c row 1 B) {x : s.chartAlgebra Set.univ}
    {p : LaurentRing R I} :
    s.laurentChartEquiv.symm x = p ↔ s.laurentChart p = (x : B) := by
  constructor
  · rintro rfl
    exact s.laurentChart_laurentChartEquiv_symm x
  · intro hp
    apply s.laurentChart_injective
    rw [s.laurentChart_laurentChartEquiv_symm, hp]

/-- A seed chart generates its ambient semiring when it identifies that semiring with the
total quotient of the Laurent ring via the chart embedding. -/
def IsGenerating (s : Seed c row 1 B) : Prop :=
  ∃ e : T ≃ₐ[R] B, ∀ p : LaurentRing R I, e (algebraMap (LaurentRing R I) T p) = s.laurentChart p

/-- A classical seed is generating when an `R`-algebra equivalence from the total quotient
of the Laurent ring extends its Laurent chart. -/
theorem isGenerating_iff (s : Seed c row 1 B) :
    s.IsGenerating ↔ ∃ e : T ≃ₐ[R] B,
      ∀ p : LaurentRing R I, e (algebraMap (LaurentRing R I) T p) = s.laurentChart p :=
  (Iff.rfl)

/-- A generating chart is the restriction of a unique equivalence from the total quotient. -/
theorem isGenerating_iff_existsUnique (s : Seed c row 1 B) :
    s.IsGenerating ↔ ∃! e : T ≃ₐ[R] B,
      ∀ p : LaurentRing R I, e (algebraMap (LaurentRing R I) T p) = s.laurentChart p := by
  constructor
  · intro ⟨e, he⟩
    refine ⟨e, he, fun f hf ↦ ?_⟩
    apply AlgEquiv.coe_toAlgHom_injective
    apply IsLocalization.algHom_ext (regulars (LaurentRing R I))
    apply AlgHom.ext
    intro p
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.algHom,
      IsScalarTower.toAlgHom_apply] using (hf p).trans (he p).symm
  · exact ExistsUnique.exists

/-- The canonical isomorphism from the total quotient of the Laurent ring onto a generating
classical ambient semiring. -/
noncomputable def IsGenerating.equivTotalQuotient {s : Seed c row 1 B} (hs : s.IsGenerating) :
    T ≃ₐ[R] B :=
  hs.choose

/-- Evaluating a Laurent polynomial in the total quotient and applying `equivTotalQuotient`
recovers the seed's Laurent chart. -/
@[simp] theorem IsGenerating.equivTotalQuotient_algebraMap {s : Seed c row 1 B}
    (hs : s.IsGenerating) (p : LaurentRing R I) :
    hs.equivTotalQuotient (algebraMap (LaurentRing R I) T p) = s.laurentChart p :=
  hs.choose_spec p

/-- `equivTotalQuotient` is the unique `R`-algebra equivalence extending the seed's
Laurent chart. -/
theorem IsGenerating.equivTotalQuotient_unique {s : Seed c row 1 B} (hs : s.IsGenerating)
    (e : T ≃ₐ[R] B) (he : ∀ p : LaurentRing R I,
      e (algebraMap (LaurentRing R I) T p) = s.laurentChart p) :
    e = hs.equivTotalQuotient :=
  ((isGenerating_iff_existsUnique s).mp hs).unique he hs.equivTotalQuotient_algebraMap

/-- The canonical isomorphism from the polynomial total quotient onto a generating classical
ambient semiring. -/
noncomputable def IsGenerating.equivPolynomialTotalQuotient {s : Seed c row 1 B}
    (hs : s.IsGenerating) : TotalQuotient (MvPolynomial I R) ≃ₐ[R] B :=
  (totalQuotientEquiv (R := R) (K := I)).symm.trans hs.equivTotalQuotient

/-- The polynomial total-quotient equivalence recovers the seed chart on Laurent polynomials
included via the Laurent total quotient. -/
theorem IsGenerating.equivPolynomialTotalQuotient_laurentChart {s : Seed c row 1 B}
    (hs : s.IsGenerating) (p : LaurentRing R I) :
    hs.equivPolynomialTotalQuotient (aeval (TotalQuotient.polynomialX (R := R)) p) =
      s.laurentChart p := by
  rw [← totalQuotientEquiv_algebraMap, IsGenerating.equivPolynomialTotalQuotient,
    AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hs.equivTotalQuotient_algebraMap]

/-- Evaluating a polynomial in the total quotient and applying `equivPolynomialTotalQuotient`
recovers the seed's Laurent chart on `MvPolynomial.toLaurent`. -/
@[simp] theorem IsGenerating.equivPolynomialTotalQuotient_algebraMap {s : Seed c row 1 B}
    (hs : s.IsGenerating) (p : MvPolynomial I R) :
    hs.equivPolynomialTotalQuotient (algebraMap (MvPolynomial I R) _ p) =
      s.laurentChart (MvPolynomial.toLaurent p) := by
  rw [← hs.equivPolynomialTotalQuotient_laurentChart, ← AlgHom.comp_apply,
    aeval_polynomialX_comp_toLaurent, IsScalarTower.toAlgHom_apply]

/-- The generating polynomial total-quotient equivalence fixes base scalars. -/
theorem IsGenerating.equivPolynomialTotalQuotient_algebraMap_scalar {s : Seed c row 1 B}
    (hs : s.IsGenerating) (r : R) :
    hs.equivPolynomialTotalQuotient (algebraMap R (TotalQuotient (MvPolynomial I R)) r) =
      algebraMap R B r :=
  hs.equivPolynomialTotalQuotient.commutes r

/-- `equivPolynomialTotalQuotient` sends each polynomial coordinate unit to the corresponding
seed coordinate. -/
@[simp] theorem IsGenerating.equivPolynomialTotalQuotient_polynomialX {s : Seed c row 1 B}
    (hs : s.IsGenerating) (i : I) :
    hs.equivPolynomialTotalQuotient
        (TotalQuotient.polynomialX (R := R) i : TotalQuotient (MvPolynomial I R)) =
      (s.chart.monomial (Finsupp.single i 1) : B) := by
  rw [TotalQuotient.val_polynomialX, IsGenerating.equivPolynomialTotalQuotient_algebraMap,
    MvPolynomial.toLaurent_X, laurentChart_X]

/-- Construct the classical seed on an injective Laurent chart, with zero form and weights. -/
noncomputable def ofLaurentChart (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c)
    (f : LaurentRing R I →ₐ[R] B) (hf : Function.Injective f) : Seed c row 1 B where
  state := d
  isNormalized := hd
  form := 0
  isAlt := LinearMap.BilinForm.isAlt_zero
  weights := 0
  compatibility := by simp [Matrix.isColumnCompatible_iff]
  chart := (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _)).symm ⟨f, hf⟩

/-- The seed constructed on a Laurent chart has the given exchange data. -/
@[simp] theorem ofLaurentChart_state (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c)
    (f : LaurentRing R I →ₐ[R] B) (hf : Function.Injective f) :
    (ofLaurentChart d hd f hf).state = d :=
  (rfl)

/-- The classical Laurent chart has zero compatible form. -/
@[simp] theorem ofLaurentChart_form (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c)
    (f : LaurentRing R I →ₐ[R] B) (hf : Function.Injective f) :
    (ofLaurentChart d hd f hf).form = 0 :=
  (rfl)

/-- The classical Laurent chart has zero compatibility weights. -/
@[simp] theorem ofLaurentChart_weights (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c)
    (f : LaurentRing R I →ₐ[R] B) (hf : Function.Injective f) :
    (ofLaurentChart d hd f hf).weights = 0 :=
  (rfl)

/-- Recover the given Laurent chart from its classical seed. -/
@[simp] theorem laurentChart_ofLaurentChart (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c)
    (f : LaurentRing R I →ₐ[R] B) (hf : Function.Injective f) :
    (ofLaurentChart d hd f hf).laurentChart = f := by
  rw [laurentChart, ofLaurentChart]
  exact congrArg Subtype.val
    ((BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _)).apply_symm_apply ⟨f, hf⟩)

/-- The classical seed in the canonical total quotient chart of a normalized state. -/
noncomputable def ofTotalQuotient (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c) :
    Seed c row 1 T :=
  ofLaurentChart d hd (Algebra.algHom R (LaurentRing R I) T)
    (by simpa only [Algebra.algHom, IsScalarTower.coe_toAlgHom'] using
      FaithfulSMul.algebraMap_injective (LaurentRing R I) T)

/-- The canonical total quotient chart realizes the given exchange state. -/
@[simp] theorem ofTotalQuotient_state (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c) :
    (ofTotalQuotient d hd).state = d := by
  rw [ofTotalQuotient, ofLaurentChart_state]

/-- The canonical total quotient chart has zero compatible form. -/
@[simp] theorem ofTotalQuotient_form (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c) :
    (ofTotalQuotient d hd).form = 0 := by
  rw [ofTotalQuotient, ofLaurentChart_form]

/-- The canonical total quotient chart has zero compatibility weights. -/
@[simp] theorem ofTotalQuotient_weights (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c) :
    (ofTotalQuotient d hd).weights = 0 := by
  rw [ofTotalQuotient, ofLaurentChart_weights]

/-- In the canonical seed, the Laurent chart is the total quotient embedding. -/
@[simp] theorem laurentChart_ofTotalQuotient (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c) :
    (ofTotalQuotient d hd).laurentChart = Algebra.algHom R (LaurentRing R I) T := by
  rw [ofTotalQuotient, laurentChart_ofLaurentChart]

/-- The canonical classical seed generates its total quotient ambient. -/
theorem isGenerating_ofTotalQuotient (d : ExchangeData 𝕂 row) (hd : d.IsNormalized c) :
    (ofTotalQuotient d hd).IsGenerating := by
  refine ⟨AlgEquiv.refl, fun p ↦ ?_⟩
  simp only [AlgEquiv.coe_refl, id_eq, laurentChart_ofTotalQuotient, Algebra.algHom,
    IsScalarTower.toAlgHom_apply]

/-- For the canonical seed in the total quotient, `equivTotalQuotient` is the identity. -/
@[simp] theorem equivTotalQuotient_isGenerating_ofTotalQuotient (d : ExchangeData 𝕂 row)
    (hd : d.IsNormalized c) :
    (isGenerating_ofTotalQuotient d hd).equivTotalQuotient = AlgEquiv.refl := by
  symm
  refine (isGenerating_ofTotalQuotient d hd).equivTotalQuotient_unique AlgEquiv.refl fun p ↦ ?_
  simp [Algebra.algHom]

/-- The classical exchange element evaluates the formal numerator times the inverse variable. -/
theorem exchangeElement_eq_laurentChart (s : Seed c row 1 B) (k : K) :
    s.exchangeElement k = s.laurentChart
      (rename Subtype.val (s.state.exchangeNumerator c k) *
        (↑((unitX (row k) : (LaurentRing R I)ˣ)⁻¹))) := by
  rw [ExchangeData.rename_exchangeNumerator_mul_inv_unitX, map_sum, exchangeElement_def]
  simp only [laurentChart_single]

/-- When the exchange polynomial in direction `k` has degree one, the exchange element is
represented in the Laurent chart by the two-term sum of its endpoint monomials. -/
theorem exchangeElement_eq_laurentChart_of_degree_one (s : Seed c row 1 B) {k : K}
    (hdeg : (s.state.polynomial k).degree = 1) :
    s.exchangeElement k = s.laurentChart
      (AddMonoidAlgebra.single (s.state.exchangeExponent k 0)
          (c.toScalar ((s.state.polynomial k).coeff 0)) +
        AddMonoidAlgebra.single (s.state.exchangeExponent k 1)
          (c.toScalar ((s.state.polynomial k).coeff 1))) := by
  rw [s.exchangeElement_def k, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [map_add, laurentChart_single]

/-- In a generating chart, an exchange element is a unit exactly when its formal numerator is
regular. -/
theorem IsGenerating.isUnit_exchangeElement_iff {s : Seed c row 1 B} (hs : s.IsGenerating)
    (k : K) : IsUnit (s.exchangeElement k) ↔ IsRegular (s.state.exchangeNumerator c k) := by
  obtain ⟨e, he⟩ := hs
  rw [exchangeElement_eq_laurentChart, ← he, isUnit_map_iff, TotalQuotient.isUnit_algebraMap_iff,
    isRegular_mul_iff, isRegular_rename_iff Subtype.val_injective]
  exact and_iff_left ((unitX (R := R) (row k))⁻¹).isRegular

/-- A generating seed has a mutation in direction `k` exactly when its formal numerator is
regular. -/
theorem IsGenerating.exists_isMutation_iff {s : Seed c row 1 B} [DecidableEq K]
    (hs : s.IsGenerating) (k : K) :
    (∃ t, s.IsMutation k t) ↔ IsRegular (s.state.exchangeNumerator c k) :=
  (s.exists_isMutation_iff k).trans (hs.isUnit_exchangeElement_iff k)

/-- A generating seed has a unique mutation in direction `k` exactly when its formal numerator
is regular. -/
theorem IsGenerating.existsUnique_isMutation_iff {s : Seed c row 1 B} [DecidableEq K]
    (hs : s.IsGenerating) (k : K) :
    (∃! t, s.IsMutation k t) ↔ IsRegular (s.state.exchangeNumerator c k) :=
  ⟨fun ⟨t, ht, _⟩ ↦ (hs.exists_isMutation_iff k).mp ⟨t, ht⟩,
    fun hE ↦ s.existsUnique_isMutation k ((hs.isUnit_exchangeElement_iff k).mpr hE)⟩

/-- The Laurent chart after mutation is the restriction of the original total quotient
identification composed with the exchange automorphism. -/
theorem IsMutation.laurentChart_eq {s t : Seed c row 1 B} [DecidableEq K] {k : K}
    (h : s.IsMutation k t) (e : T ≃ₐ[R] B)
    (he : ∀ p : LaurentRing R I, e (algebraMap (LaurentRing R I) T p) = s.laurentChart p)
    (hE : IsRegular (s.state.exchangeNumerator c k)) :
    t.laurentChart =
      ((exchangeEquiv (row k) (s.state.exchangeNumerator c k) hE).trans e).toAlgHom.comp
        (Algebra.algHom R (LaurentRing R I) T) := by
  apply LaurentRing.algHom_ext
  intro i
  simp only [laurentChart_X, AlgHom.comp_apply, Algebra.algHom, IsScalarTower.toAlgHom_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply]
  by_cases hi : i = row k
  · subst i
    rw [h.coordinate_eq, exchangeEquiv_X_self, he, exchangeElement_eq_laurentChart]
  · rw [h.coordinate_eq_of_ne i hi, exchangeEquiv_X_of_ne _ _ _ hi, he, laurentChart_X]

/-- A mutation of a generating chart again generates the ambient semiring. -/
theorem IsMutation.isGenerating {s t : Seed c row 1 B} [DecidableEq K] {k : K}
    (h : s.IsMutation k t) (hs : s.IsGenerating) : t.IsGenerating := by
  have hE := (hs.isUnit_exchangeElement_iff k).mp h.isUnit_exchangeElement
  obtain ⟨e, he⟩ := hs
  refine ⟨(exchangeEquiv (row k) (s.state.exchangeNumerator c k) hE).trans e, fun p ↦ ?_⟩
  exact (DFunLike.congr_fun (h.laurentChart_eq e he hE) p).symm

/-- The total quotient isomorphism of a mutated generating seed twists the original isomorphism
by the regular exchange involution. -/
theorem IsMutation.equivTotalQuotient_eq {s t : Seed c row 1 B} [DecidableEq K] {k : K}
    (h : s.IsMutation k t) (hs : s.IsGenerating) :
    (h.isGenerating hs).equivTotalQuotient =
      (exchangeEquiv (row k) (s.state.exchangeNumerator c k)
        ((hs.isUnit_exchangeElement_iff k).mp h.isUnit_exchangeElement)).trans
        hs.equivTotalQuotient := by
  symm
  refine (h.isGenerating hs).equivTotalQuotient_unique _ fun p ↦ ?_
  exact (DFunLike.congr_fun
    (h.laurentChart_eq hs.equivTotalQuotient hs.equivTotalQuotient_algebraMap
      ((hs.isUnit_exchangeElement_iff k).mp h.isUnit_exchangeElement)) p).symm

/-- Every seed reachable from a generating seed again generates the ambient semiring. -/
theorem Reachable.isGenerating [DecidableEq K] {s t : Seed c row 1 B}
    (h : s.Reachable t) (hs : s.IsGenerating) : t.IsGenerating :=
  h.induction_on hs fun _ _ _ _ hab ha ↦ hab.isGenerating ha

/-- Every seed reached by an admitted mutation word from a generating seed again generates
the ambient semiring. -/
theorem IsMutationWord.isGenerating [DecidableEq K] {s t : Seed c row 1 B} {w : List K}
    (h : s.IsMutationWord w t) (hs : s.IsGenerating) : t.IsGenerating :=
  h.reachable.isGenerating hs

/-- For a generating seed, admissibility is equivalent to regularity of the scalar
exchange values on zero columns. -/
theorem IsGenerating.admissible_iff {s : Seed c row 1 B} (hs : s.IsGenerating) :
    s.Admissible ↔ ∀ k, (∀ i, s.state.exchange.matrix i k = 0) →
      IsRegular (s.state.valueAtOne c k) := by
  rw [Seed.admissible_iff]
  refine forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
  rw [← s.isUnit_exchangeElement_iff_of_column_eq_zero hk,
    hs.isUnit_exchangeElement_iff,
    s.state.isRegular_exchangeNumerator_iff_of_column_eq_zero c hk]

section CommRing

variable {C : Type*} [CommRing C] [Algebra C B] {cC : CoefficientSystem 𝕂 C}

/-- Every exchange of an admissible generating seed over a commutative ring can be performed. -/
theorem IsGenerating.isUnit_exchangeElement {s : Seed cC row 1 B} (hs : s.IsGenerating)
    (ha : s.Admissible) (k : K) : IsUnit (s.exchangeElement k) := by
  by_cases hk : ∀ i, s.state.exchange.matrix i k = 0
  · exact (s.isUnit_exchangeElement_iff_of_column_eq_zero hk).mpr (Seed.admissible_iff.mp ha k hk)
  · obtain ⟨i, hi⟩ := not_forall.mp hk
    exact (hs.isUnit_exchangeElement_iff k).mpr
      (s.state.isRegular_exchangeNumerator_of_matrix_ne_zero cC hi)

end CommRing

end TauCeti.Seed
