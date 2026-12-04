/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.GradedDimension
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Laurent-series graded dimension

For a family of finite free modules over a nonzero commutative ring, bounded below in degree,
`TauCeti.gradedDimensionSeries` records the ranks of its pieces as the coefficients of an
integer Laurent series. Unlike Laurent-polynomial graded dimension, this allows infinitely
many nonzero pieces, as occur in polynomial representations of quiver Hecke algebras.

Raising degrees by `s` means replacing the piece at `d` by the old piece at `d - s`;
it multiplies the series by the monomial of exponent `s`. The series is invariant under
pointwise linear equivalences, additive on degreewise short exact sequences, and multiplicative
for the ordinary total-degree tensor product of such families. Over a field with finite degree
support it agrees with `TauCeti.gradedDimension`
under the inclusion of Laurent polynomials into Laurent series.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2, for graded dimensions of polynomial and quiver Hecke modules.
-/

public section

open scoped DirectSum TensorProduct

namespace TauCeti

universe u v w

variable (R : Type u) [CommRing R]
variable (V : ℤ → Type v) [∀ d, AddCommGroup (V d)] [∀ d, Module R (V d)]

/-- A family of finite free modules with all its nonzero pieces bounded below in degree. -/
structure HasLaurentSeriesSupport : Prop where
  /-- Each piece is finitely generated. -/
  finite (d : ℤ) : Module.Finite R (V d)
  /-- Each piece is free over the coefficient ring. -/
  free (d : ℤ) : Module.Free R (V d)
  /-- All pieces below some degree vanish. -/
  boundedBelow : ∃ b : ℤ, ∀ d < b, Subsingleton (V d)

namespace HasLaurentSeriesSupport

variable {R V}
variable {W : ℤ → Type w} [∀ d, AddCommGroup (W d)] [∀ d, Module R (W d)]

/-- A lower bound on nonzero pieces is also a lower bound on the rank support. -/
theorem bddBelow_finrankSupport [Nontrivial R] (h : HasLaurentSeriesSupport R V) :
    BddBelow (Function.support fun d ↦ (Module.finrank R (V d) : ℤ)) := by
  obtain ⟨b, hb⟩ := h.boundedBelow
  refine ⟨b, fun d hd ↦ ?_⟩
  by_contra hdb
  let _ := hb d (lt_of_not_ge hdb)
  exact hd (by simp [Module.finrank_zero_of_subsingleton])

/-- Degreewise linear equivalences preserve finite free pieces and a lower degree bound. -/
theorem of_equiv (h : HasLaurentSeriesSupport R V) (e : ∀ d, V d ≃ₗ[R] W d) :
    HasLaurentSeriesSupport R W := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, ?_⟩
  · let _ := h.finite d
    exact Module.Finite.equiv (e d)
  · let _ := h.free d
    exact Module.Free.of_equiv (e d)
  · obtain ⟨b, hb⟩ := h.boundedBelow
    refine ⟨b, fun d hd ↦ ?_⟩
    let _ := hb d hd
    exact (e d).symm.injective.subsingleton

/-- Raising every degree by `s` preserves Laurent-series support. -/
theorem reindex_sub (h : HasLaurentSeriesSupport R V) (s : ℤ) :
    HasLaurentSeriesSupport R (fun d ↦ V (d - s)) := by
  obtain ⟨b, hb⟩ := h.boundedBelow
  exact ⟨fun d ↦ h.finite (d - s), fun d ↦ h.free (d - s),
    b + s, fun d hd ↦ hb (d - s) (by omega)⟩

/-- Degreewise products preserve Laurent-series support. -/
theorem prod (hV : HasLaurentSeriesSupport R V) (hW : HasLaurentSeriesSupport R W) :
    HasLaurentSeriesSupport R (fun d ↦ V d × W d) := by
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, ?_⟩
  · let _ := hV.finite d
    let _ := hW.finite d
    infer_instance
  · let _ := hV.free d
    let _ := hW.free d
    infer_instance
  · obtain ⟨b, hb⟩ := hV.boundedBelow
    obtain ⟨c, hc⟩ := hW.boundedBelow
    refine ⟨min b c, fun d hd ↦ ?_⟩
    let _ := hb d (lt_of_lt_of_le hd (min_le_left _ _))
    let _ := hc d (lt_of_lt_of_le hd (min_le_right _ _))
    infer_instance

variable {U : ℤ → Type*} [∀ d, AddCommGroup (U d)] [∀ d, Module R (U d)]

private theorem exists_degreewise_equiv_prod (hW : HasLaurentSeriesSupport R W)
    (f : ∀ d, U d →ₗ[R] V d) (g : ∀ d, V d →ₗ[R] W d)
    (hf : ∀ d, Function.Injective (f d)) (hfg : ∀ d, Function.Exact (f d) (g d))
    (hg : ∀ d, Function.Surjective (g d)) : Nonempty (∀ d, V d ≃ₗ[R] U d × W d) := by
  classical
  have he (d : ℤ) : Nonempty (V d ≃ₗ[R] U d × W d) := by
    let _ := hW.free d
    obtain ⟨e, _⟩ := (hfg d).exists_linearEquiv_prod_of_projective (hf d) (hg d)
    exact ⟨e⟩
  exact ⟨fun d ↦ Classical.choice (he d)⟩

/-- Extensions of bounded-below families with finite free pieces have the same properties.
The surjection splits in every degree because its target is free. -/
theorem of_shortExact (hU : HasLaurentSeriesSupport R U)
    (hW : HasLaurentSeriesSupport R W)
    (f : ∀ d, U d →ₗ[R] V d) (g : ∀ d, V d →ₗ[R] W d)
    (hf : ∀ d, Function.Injective (f d)) (hfg : ∀ d, Function.Exact (f d) (g d))
    (hg : ∀ d, Function.Surjective (g d)) : HasLaurentSeriesSupport R V := by
  obtain ⟨e⟩ := exists_degreewise_equiv_prod hW f g hf hfg hg
  exact (hU.prod hW).of_equiv (fun d ↦ (e d).symm)

/-- The total-degree tensor family has finite free pieces and is bounded below.
Only finitely many pairs of degrees contribute to any fixed total degree. -/
theorem tensorProduct (hV : HasLaurentSeriesSupport R V)
    (hW : HasLaurentSeriesSupport R W) :
    HasLaurentSeriesSupport R (fun d ↦ ⨁ p : ℤ, V p ⊗[R] W (d - p)) := by
  let _ : ∀ d, Module.Finite R (V d) := hV.finite
  let _ : ∀ d, Module.Free R (V d) := hV.free
  let _ : ∀ d, Module.Finite R (W d) := hW.finite
  let _ : ∀ d, Module.Free R (W d) := hW.free
  obtain ⟨b, hb⟩ := hV.boundedBelow
  obtain ⟨c, hc⟩ := hW.boundedBelow
  have hz (d p : ℤ) (hp : p ∉ Finset.Icc b (d - c)) :
      Subsingleton (V p ⊗[R] W (d - p)) := by
    by_cases hpb : p < b
    · let _ := hb p hpb
      infer_instance
    · let _ := hc (d - p) (by simp only [Finset.mem_Icc] at hp; omega)
      infer_instance
  refine ⟨fun d ↦ ?_, fun _ ↦ inferInstance, b + c, fun d hd ↦ ?_⟩
  · exact DirectSum.finite_of_subsingleton_notMem _ (Finset.Icc b (d - c)) (hz d)
  · let _ : ∀ p : ℤ, Subsingleton (V p ⊗[R] W (d - p)) :=
      fun p ↦ hz d p (by simp only [Finset.mem_Icc]; omega)
    infer_instance

end HasLaurentSeriesSupport

variable [Nontrivial R]

/-- The integer Laurent series whose coefficient in degree `d` is the rank of `V d`.
Over a nonzero coefficient ring the finite free pieces give actual finite ranks. -/
noncomputable def gradedDimensionSeries (h : HasLaurentSeriesSupport R V) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow (fun d ↦ (Module.finrank R (V d) : ℤ))
    h.bddBelow_finrankSupport

variable {R V}
variable {W : ℤ → Type w} [∀ d, AddCommGroup (W d)] [∀ d, Module R (W d)]

/-- Each coefficient of graded dimension is the corresponding finite rank. -/
@[simp]
theorem coeff_gradedDimensionSeries (h : HasLaurentSeriesSupport R V) (d : ℤ) :
    (gradedDimensionSeries R V h).coeff d = Module.finrank R (V d) := by
  simp only [gradedDimensionSeries, HahnSeries.coeff_ofSuppBddBelow]

/-- Degreewise linear equivalences preserve Laurent-series graded dimension. -/
theorem gradedDimensionSeries_equiv (h : HasLaurentSeriesSupport R V)
    (e : ∀ d, V d ≃ₗ[R] W d) :
    gradedDimensionSeries R V h = gradedDimensionSeries R W (h.of_equiv e) := by
  ext d
  simp only [coeff_gradedDimensionSeries, (e d).finrank_eq]

/-- Raising all degrees by `s` multiplies graded dimension by the Laurent monomial `q^s`. -/
theorem gradedDimensionSeries_reindex_sub (h : HasLaurentSeriesSupport R V) (s : ℤ) :
    gradedDimensionSeries R (fun d ↦ V (d - s)) (h.reindex_sub s) =
      HahnSeries.single s 1 * gradedDimensionSeries R V h := by
  ext d
  simp [HahnSeries.coeff_single_mul]

/-- Graded dimension is additive on degreewise products of bounded-below families. -/
theorem gradedDimensionSeries_prod (hV : HasLaurentSeriesSupport R V)
    (hW : HasLaurentSeriesSupport R W) :
    gradedDimensionSeries R (fun d ↦ V d × W d) (hV.prod hW) =
      gradedDimensionSeries R V hV + gradedDimensionSeries R W hW := by
  ext d
  let _ := hV.finite d
  let _ := hV.free d
  let _ := hW.finite d
  let _ := hW.free d
  simp [Module.finrank_prod]

/-- The series vanishes exactly when every homogeneous piece is zero. -/
@[simp]
theorem gradedDimensionSeries_eq_zero_iff (h : HasLaurentSeriesSupport R V) :
    gradedDimensionSeries R V h = 0 ↔ ∀ d, Subsingleton (V d) := by
  constructor
  · intro hz d
    let _ := h.finite d
    let _ := h.free d
    have hc := congrArg (fun f : LaurentSeries ℤ ↦ f.coeff d) hz
    have : Module.finrank R (V d) = 0 := by simpa using hc
    exact (Module.finrank_eq_zero_iff_of_free R (V d)).mp this
  · intro hz
    ext d
    let _ := hz d
    simp [Module.finrank_zero_of_subsingleton]

variable {U : ℤ → Type*} [∀ d, AddCommGroup (U d)] [∀ d, Module R (U d)]

/-- Laurent-series graded dimension is additive on degreewise short exact sequences of
bounded-below families with finite free pieces. -/
theorem gradedDimensionSeries_shortExact (hU : HasLaurentSeriesSupport R U)
    (hW : HasLaurentSeriesSupport R W)
    (f : ∀ d, U d →ₗ[R] V d) (g : ∀ d, V d →ₗ[R] W d)
    (hf : ∀ d, Function.Injective (f d)) (hfg : ∀ d, Function.Exact (f d) (g d))
    (hg : ∀ d, Function.Surjective (g d)) :
    gradedDimensionSeries R V (HasLaurentSeriesSupport.of_shortExact hU hW f g hf hfg hg) =
      gradedDimensionSeries R U hU + gradedDimensionSeries R W hW := by
  obtain ⟨e⟩ := HasLaurentSeriesSupport.exists_degreewise_equiv_prod hW f g hf hfg hg
  exact (gradedDimensionSeries_equiv _ e).trans (gradedDimensionSeries_prod hU hW)

/-- The graded dimension of the ordinary total-degree tensor product is the product of
the graded dimensions. Its degree-`d` piece is `⨁ p, V p ⊗ W (d - p)`. -/
theorem gradedDimensionSeries_tensorProduct (hV : HasLaurentSeriesSupport R V)
    (hW : HasLaurentSeriesSupport R W) :
    gradedDimensionSeries R (fun d ↦ ⨁ p : ℤ, V p ⊗[R] W (d - p)) (hV.tensorProduct hW) =
      gradedDimensionSeries R V hV * gradedDimensionSeries R W hW := by
  classical
  let _ : ∀ d, Module.Finite R (V d) := hV.finite
  let _ : ∀ d, Module.Free R (V d) := hV.free
  let _ : ∀ d, Module.Finite R (W d) := hW.finite
  let _ : ∀ d, Module.Free R (W d) := hW.free
  ext d
  let a := gradedDimensionSeries R V hV
  let b := gradedDimensionSeries R W hW
  let s := Finset.antidiagonal a.isPWO_support b.isPWO_support d
  have hs (p : ℤ) (hp : p ∉ s.image Prod.fst) :
      Subsingleton (V p ⊗[R] W (d - p)) := by
    by_cases hv : Module.finrank R (V p) = 0
    · let _ := (Module.finrank_eq_zero_iff_of_free R (V p)).mp hv
      infer_instance
    · have hw : Module.finrank R (W (d - p)) = 0 := by
        by_contra hw
        apply hp
        exact Finset.mem_image.mpr ⟨(p, d - p), by
          simp [s, a, b, HahnSeries.mem_support, hv, hw], rfl⟩
      let _ := (Module.finrank_eq_zero_iff_of_free R (W (d - p))).mp hw
      infer_instance
  rw [coeff_gradedDimensionSeries, finrank_directSum_eq_sum _ (s.image Prod.fst) hs,
    Nat.cast_sum, Finset.sum_image]
  · rw [HahnSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro pq hpq
    have hpq' := (Finset.mem_antidiagonal.mp hpq).2.2
    simp only [Module.finrank_tensorProduct, Nat.cast_mul, coeff_gradedDimensionSeries]
    have he : d - pq.1 = pq.2 := by omega
    rw [he]
  · intro pq hpq rs hrs he
    have hpq' := (Finset.mem_antidiagonal.mp hpq).2.2
    have hrs' := (Finset.mem_antidiagonal.mp hrs).2.2
    exact Prod.ext he (by omega)

section Field

variable {K : Type*} [Field K]
variable {M : ℤ → Type*} [∀ d, AddCommGroup (M d)] [∀ d, Module K (M d)]

/-- Finite Laurent support is a special case of Laurent-series support. -/
theorem HasFiniteLaurentSupport.hasLaurentSeriesSupport (h : HasFiniteLaurentSupport K M) :
    HasLaurentSeriesSupport K M := by
  refine ⟨h.finiteDimensional, fun _ ↦ inferInstance, ?_⟩
  obtain ⟨b, hb⟩ := h.finite_finrankSupport.bddBelow
  refine ⟨b, fun d hd ↦ ?_⟩
  let _ := h.finiteDimensional d
  apply (Module.finrank_zero_iff (R := K)).mp
  by_contra hne
  exact (not_le.mpr hd) (hb hne)

/-- For finite degree support, the Laurent-series and Laurent-polynomial dimensions agree. -/
theorem toLaurentSeries_gradedDimension (h : HasFiniteLaurentSupport K M) :
    LaurentPolynomial.toLaurentSeries (gradedDimension K M h) =
      gradedDimensionSeries K M h.hasLaurentSeriesSupport := by
  ext d
  simp

end Field

end TauCeti
