/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.LatticeCount
public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.Graded
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.LinearAlgebra.Basis.CoordinateSubspace
import TauCeti.Analysis.SpecificLimits.IteratedDifference
import TauCeti.RingTheory.Regular.Finrank

/-!
# Quotients of the Newton graded ring by regular sequences of forms of degree one

Let `φ` be a Laurent polynomial in `n` variables over a field `k`, with Newton polytope
`Δ = Δ(φ)`, and let `gr` be the associated graded ring of the Newton filtration of the cone
algebra (`TauCeti.LaurentRing.NewtonGraded`). This file proves that if `F_1, …, F_n` are
homogeneous elements of `gr` of Newton degree one forming a weakly regular sequence, then the
quotient `gr / (F_1, …, F_n)` is finite dimensional, of dimension `n! · vol(Δ)`, the volume being
normalized so that `ℤ^n` has covolume one
(`TauCeti.LaurentRing.NewtonGraded.finrank_quotient_ofList_of_isWeaklyRegular`). In particular,
such a sequence can only exist when `Δ` is full dimensional
(`TauCeti.LaurentRing.NewtonGraded.affineSpan_newtonPolytope_eq_top_of_isWeaklyRegular`).

This is the dimension count in Kouchnirenko's computation of the twisted de Rham cohomology of a
nondegenerate Laurent polynomial. The leading forms of the Euler derivatives
`x_1 ∂φ/∂x_1, …, x_n ∂φ/∂x_n` have Newton degree one, the quotient of `gr` by them is the top
cohomology of the graded Koszul complex, and Kouchnirenko's theorem (not proved here) says that
they form a regular sequence on `gr` when `Δ` is full dimensional and `φ` is Newton-nondegenerate.

## Proof

Write `gr_{≤t}` for the span of the basis monomials of Newton height at most `t`, and
`g_j(t)` for the dimension of the image of `gr_{≤t}` in `gr / (F_1, …, F_j)`. Because the `F_i`
are homogeneous, truncating in degree `≤ t` commutes with multiplication by `F_i` up to a shift
by one, so an element of `gr_{≤t}` lying in `(F_1, …, F_{j+1})` is congruent modulo
`(F_1, …, F_j)` to `F_{j+1} y` with `y ∈ gr_{≤t-1}`. Since `F_{j+1}` is a nonzerodivisor modulo
`(F_1, …, F_j)`, this gives `g_j(t) = g_{j+1}(t) + g_j(t - 1)`
(`IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map`). As `g_n` is monotone and
`g_0(t) / tⁿ` tends to `vol(Δ)` (`TauCeti.LaurentRing.tendsto_finrank_newtonFiltration_div_pow`),
`g_n` is eventually equal to `n! · vol(Δ)`
(`TauCeti.eventually_natCast_eq_factorial_mul_of_tendsto_div_pow`). Finally the images of the
`gr_{≤t}` exhaust the quotient, so the quotient has dimension `n! · vol(Δ)`.

## References

* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §2.
* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997), §2.
-/

public section

open Filter MeasureTheory Module Topology

namespace TauCeti.LaurentRing

/-! ### Truncation by Newton height -/

variable {k K : Type*} [Field k] {φ : LaurentRing k K}

namespace NewtonGraded

variable (φ) in
/-- The span `gr_{≤t}` of the basis monomials of Newton height at most `t`. -/
private noncomputable def degLE (t : ℝ) : Submodule k (NewtonGraded φ) :=
  Submodule.span k (basis φ '' {m | gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t})

private theorem mem_degLE_iff {t : ℝ} {x : NewtonGraded φ} :
    x ∈ degLE φ t ↔
      ∀ m, (basis φ).repr x m ≠ 0 → gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t := by
  rw [degLE, Module.Basis.mem_span_image]
  exact ⟨fun h m hm ↦ h (Finsupp.mem_support_iff.2 hm),
    fun h m hm ↦ h m (Finsupp.mem_support_iff.1 hm)⟩

private theorem degLE_mono : Monotone (degLE φ) := fun _ _ hst ↦
  Submodule.span_mono (Set.image_mono fun _ hm ↦ le_trans hm hst)

private theorem degLE_eq_bot {t : ℝ} (ht : t < 0) : degLE φ t = ⊥ := by
  rw [degLE, Submodule.span_eq_bot]
  rintro _ ⟨m, hm, -⟩
  exact absurd ((gauge_nonneg _).trans hm) (not_le.2 ht)

private theorem exists_mem_degLE (x : NewtonGraded φ) : ∃ t, x ∈ degLE φ t := by
  refine ⟨∑ m ∈ ((basis φ).repr x).support,
    gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)), mem_degLE_iff.2 fun m hm ↦ ?_⟩
  exact Finset.single_le_sum (f := fun m : newtonConeMonoid φ ↦
    gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ))) (fun _ _ ↦ gauge_nonneg _)
    (Finsupp.mem_support_iff.2 hm)

private theorem finite_setOf_le [Finite K] (t : ℝ) :
    {m : newtonConeMonoid φ | gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t}.Finite :=
  ((finite_setOf_mem_hull_newtonPolytope_and_gauge_le φ t).preimage
    Subtype.val_injective.injOn).subset fun m hm ↦ ⟨mem_newtonConeMonoid.1 m.property, hm⟩

private instance [Finite K] (t : ℝ) : FiniteDimensional k (degLE φ t) :=
  FiniteDimensional.span_of_finite k ((finite_setOf_le t).image _)

/-- `gr_{≤t}` has the same dimension as the step `F_t` of the Newton filtration. -/
private theorem finrank_degLE [Finite K] (t : ℝ) :
    finrank k (degLE φ t) = finrank k (newtonFiltration φ t) := by
  have := (finite_setOf_le (φ := φ) t).fintype
  rw [degLE, Set.image_eq_range, finrank_span_eq_card (b := fun m : {m : newtonConeMonoid φ |
      gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t} ↦ basis φ m)
    ((basis φ).linearIndependent.comp _ Subtype.val_injective), finrank_newtonFiltration,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ newtonConeMonoid φ)
    fun m ↦ gauge (newtonPolytope φ) (latticePoint m) ≤ t).trans
    (Equiv.subtypeEquivRight fun m ↦ by rw [mem_newtonConeMonoid]))

open scoped Classical in
variable (φ) in
/-- The truncation `gr → gr_{≤t}`, keeping the basis monomials of Newton height at most `t`: the
projection `Module.Basis.restrictProj` onto the coordinate subspace `gr_{≤t}`. -/
private noncomputable abbrev trunc (t : ℝ) : NewtonGraded φ →ₗ[k] NewtonGraded φ :=
  (basis φ).restrictProj fun m ↦ gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t

private theorem trunc_mem_degLE (t : ℝ) (x : NewtonGraded φ) : trunc φ t x ∈ degLE φ t := by
  rw [degLE]
  exact Module.Basis.restrictProj_mem _ _

private theorem trunc_eq_self_of_mem_degLE {t : ℝ} {x : NewtonGraded φ} (hx : x ∈ degLE φ t) :
    trunc φ t x = x := by
  rw [degLE] at hx
  exact Module.Basis.restrictProj_eq_self_of_mem hx

private theorem basis_mem_degLE {t : ℝ} {m : newtonConeMonoid φ}
    (hm : gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t) : basis φ m ∈ degLE φ t :=
  Submodule.subset_span ⟨m, hm, rfl⟩

/-- On a homogeneous element of degree `a`, truncation in degree `≤ t` is the identity if
`a ≤ t` and zero otherwise. -/
private theorem trunc_of_mem_newtonGradedPiece {a t : ℝ} {x : NewtonGraded φ}
    (hx : x ∈ newtonGradedPiece φ a) : trunc φ t x = if a ≤ t then x else 0 := by
  have hx' : x ∈ Submodule.span k
      (basis φ '' {m | gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a}) :=
    (basis φ).mem_span_image.2 fun m hm ↦
      mem_newtonGradedPiece_iff.1 hx m (Finsupp.mem_support_iff.1 hm)
  split_ifs with hat
  · exact Module.Basis.restrictProj_eq_self_of_mem
      (Submodule.span_mono (Set.image_mono fun _ hm ↦ (Set.mem_ofPred.1 hm).le.trans hat) hx')
  · refine Module.Basis.restrictProj_eq_zero_of_mem (e := basis φ)
      (p := fun m ↦ gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t)
      (q := fun m ↦ gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) = a) ?_ hx'
    intro m hm h
    exact hat (hm ▸ h)

/-- Truncation commutes with multiplication by a homogeneous element of degree `d`, up to a shift
by `d`. -/
private theorem trunc_mul {d : ℝ} {r : NewtonGraded φ} (hr : r ∈ newtonGradedPiece φ d) (t : ℝ)
    (x : NewtonGraded φ) : trunc φ t (r * x) = r * trunc φ (t - d) x := by
  have h := (basis φ).ext (f₁ := trunc φ t ∘ₗ LinearMap.mulLeft k r)
    (f₂ := LinearMap.mulLeft k r ∘ₗ trunc φ (t - d)) fun m ↦ by
      have hiff : d + gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t ↔
          gauge (newtonPolytope φ) (latticePoint (m : K →₀ ℤ)) ≤ t - d := by
        constructor <;> intro <;> linarith
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
        trunc_of_mem_newtonGradedPiece (SetLike.mul_mem_graded hr
          (basis_mem_newtonGradedPiece m)),
        Module.Basis.restrictProj_basis, hiff]
      split_ifs <;> simp
  exact LinearMap.congr_fun h x

/-- Truncation in degree `≤ t` of a combination of homogeneous elements of degree one. -/
private theorem trunc_sum_smul {n : ℕ} (f : Fin n → NewtonGraded φ)
    {r : Fin n → NewtonGraded φ} (hr : ∀ i, r i ∈ newtonGradedPiece φ 1) (t : ℝ) :
    trunc φ t (∑ i, f i • r i) = ∑ i, r i * trunc φ (t - 1) (f i) := by
  simp only [map_sum, smul_eq_mul, mul_comm (f _), trunc_mul (hr _)]

/-- An ideal generated by homogeneous elements of degree one is stable under truncation. -/
private theorem trunc_mem_span {S : Set (NewtonGraded φ)} (hS : ∀ r ∈ S, r ∈ newtonGradedPiece φ 1)
    {x : NewtonGraded φ} (hx : x ∈ Ideal.span S) (t : ℝ) : trunc φ t x ∈ Ideal.span S := by
  obtain ⟨n, f, r, rfl⟩ := Submodule.mem_span_set'.1 hx
  rw [trunc_sum_smul f (fun i ↦ hS _ (r i).property)]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span (r i).property)

/-- The truncation in degree `≤ 0` of an element of an ideal generated by homogeneous elements of
degree one vanishes. -/
private theorem trunc_zero_eq_zero_of_mem_span {S : Set (NewtonGraded φ)}
    (hS : ∀ r ∈ S, r ∈ newtonGradedPiece φ 1) {x : NewtonGraded φ} (hx : x ∈ Ideal.span S) :
    trunc φ 0 x = 0 := by
  obtain ⟨n, f, r, rfl⟩ := Submodule.mem_span_set'.1 hx
  rw [trunc_sum_smul f (fun i ↦ hS _ (r i).property)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := trunc_mem_degLE (0 - 1) (f i)
  rw [degLE_eq_bot (by norm_num), Submodule.mem_bot] at h
  rw [h, mul_zero]

/-! ### The images of `gr_{≤t}` in the successive quotients -/

variable (φ) in
/-- The image of `gr_{≤t}` in a quotient of `gr`. It is an `abbrev` so that it can be used
interchangeably with the image `F.map (Ideal.Quotient.mkₐ k I).toLinearMap` appearing in
`IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map`, and inherit its instances. -/
private noncomputable abbrev quotLE (I : Ideal (NewtonGraded φ)) (t : ℝ) :
    Submodule k (NewtonGraded φ ⧸ I) :=
  (degLE φ t).map (Ideal.Quotient.mkₐ k I).toLinearMap

private instance [Finite K] (I : Ideal (NewtonGraded φ)) (t : ℝ) :
    FiniteDimensional k (quotLE φ I t) :=
  inferInstance

private theorem quotLE_mono (I : Ideal (NewtonGraded φ)) : Monotone (quotLE φ I) :=
  fun _ _ hst ↦ Submodule.map_mono (degLE_mono hst)

private theorem quotLE_eq_bot (I : Ideal (NewtonGraded φ)) {t : ℝ} (ht : t < 0) :
    quotLE φ I t = ⊥ := by
  rw [quotLE, degLE_eq_bot ht, Submodule.map_bot]

/-- Modulo the zero ideal, the image of `gr_{≤t}` has the dimension of the step `F_t` of the
Newton filtration. -/
private theorem finrank_quotLE_bot [Finite K] (t : ℝ) :
    finrank k (quotLE φ ⊥ t) = finrank k (newtonFiltration φ t) := by
  have hinj : Function.Injective
      (Ideal.Quotient.mkₐ k (⊥ : Ideal (NewtonGraded φ))).toLinearMap := fun x y h ↦ by
    rwa [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq, Submodule.mem_bot, sub_eq_zero] at h
  exact (Submodule.equivMapOfInjective _ hinj (degLE φ t)).finrank_eq.symm.trans
    (finrank_degLE t)

/-- Multiplication by a homogeneous element of degree one maps `gr_{≤t-1}` into `gr_{≤t}`. -/
private theorem mul_mem_degLE {F : NewtonGraded φ} (hF : F ∈ newtonGradedPiece φ 1) {t : ℝ}
    {y : NewtonGraded φ} (hy : y ∈ degLE φ (t - 1)) : F * y ∈ degLE φ t := by
  rw [← trunc_eq_self_of_mem_degLE hy, ← trunc_mul hF]
  exact trunc_mem_degLE t _

/-- **Strictness for forms of degree one.** If `x ∈ gr_{≤t}` lies in `I + (F)`, with `I` and `F`
generated by homogeneous elements of degree one, then `x` is congruent modulo `I` to `F y` for some
`y ∈ gr_{≤t-1}`. -/
private theorem exists_sub_mul_mem_of_mem_sup {L : List (NewtonGraded φ)}
    (hL : ∀ r ∈ L, r ∈ newtonGradedPiece φ 1) {F : NewtonGraded φ}
    (hF : F ∈ newtonGradedPiece φ 1) {t : ℝ} {x : NewtonGraded φ} (hx : x ∈ degLE φ t)
    (hxF : x ∈ Ideal.ofList L ⊔ Ideal.span {F}) :
    ∃ y ∈ degLE φ (t - 1), x - F * y ∈ Ideal.ofList L := by
  obtain ⟨u, hu, _, hv, rfl⟩ := Submodule.mem_sup.1 hxF
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  refine ⟨trunc φ (t - 1) w, trunc_mem_degLE _ _, ?_⟩
  rw [← trunc_eq_self_of_mem_degLE hx, map_add, mul_comm w F, trunc_mul hF,
    add_sub_cancel_right]
  exact trunc_mem_span hL hu t

/-- The ideal generated by homogeneous elements of degree one is proper. -/
private theorem ofList_ne_top {rs : List (NewtonGraded φ)}
    (hrs : ∀ r ∈ rs, r ∈ newtonGradedPiece φ 1) : Ideal.ofList rs ≠ ⊤ := by
  intro htop
  have h1 : trunc φ 0 1 = 0 :=
    trunc_zero_eq_zero_of_mem_span (S := {r | r ∈ rs}) hrs
      (show (1 : NewtonGraded φ) ∈ Ideal.ofList rs from htop ▸ Submodule.mem_top)
  have h1' : (1 : NewtonGraded φ) ∈ degLE φ 0 := basis_zero (φ := φ) ▸ basis_mem_degLE (by simp)
  rw [trunc_eq_self_of_mem_degLE h1', ← basis_zero] at h1
  exact (basis φ).ne_zero 0 h1

/-! ### The dimension of the quotient -/

variable [Fintype K]

/-- Modulo a weakly regular sequence of `n` forms of degree one, the image of `gr_{≤s}` is the
whole quotient for `s` large, and has dimension `n! · vol(Δ)`. -/
private theorem exists_quotLE_eq_top_and_finrank {rs : List (NewtonGraded φ)}
    (hrs : ∀ r ∈ rs, r ∈ newtonGradedPiece φ 1)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (NewtonGraded φ) rs)
    (hlen : rs.length = Fintype.card K) :
    ∃ s, quotLE φ (Ideal.ofList rs) s = ⊤ ∧ (finrank k (quotLE φ (Ideal.ofList rs) s) : ℝ) =
      (Fintype.card K).factorial * volume.real (newtonPolytope φ) := by
  set g : ℕ → ℝ → ℕ := fun j t ↦ finrank k (quotLE φ (Ideal.ofList (rs.take j)) t) with hg
  have h0 : ∀ j, ∀ t < 0, g j t = 0 := fun j t ht ↦ by
    simp only [hg]
    rw [quotLE_eq_bot _ ht, finrank_bot]
  have hdiff : ∀ j < Fintype.card K, ∀ t, g j t = g (j + 1) t + g j (t - 1) := by
    intro j hj t
    have hj' : j < rs.length := hlen ▸ hj
    have hL : ∀ r ∈ rs.take j, r ∈ newtonGradedPiece φ 1 := fun r hr ↦
      hrs r (List.mem_of_mem_take hr)
    have hF := hrs _ (List.getElem_mem hj')
    -- `rs[j]` is a nonzerodivisor modulo the ideal generated by `rs.take j`
    have hreg' := hreg.regular_mod_prev j hj'
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at hreg'
    simp only [hg]
    rw [List.take_succ_eq_append_getElem hj', Ideal.ofList_append, Ideal.ofList_singleton]
    exact (IsSMulRegular.finrank_map_sup_span_singleton_add_finrank_map hreg'
      (fun y hy ↦ mul_mem_degLE hF hy) fun x hx ↦ exists_sub_mul_mem_of_mem_sup hL hF hx).symm
  have hmono : Monotone (g (Fintype.card K)) := fun _ _ hst ↦
    Submodule.finrank_mono (quotLE_mono _ hst)
  have hlim : Tendsto (fun t ↦ (g 0 t : ℝ) / t ^ Fintype.card K) atTop
      (𝓝 (volume.real (newtonPolytope φ))) := by
    refine (tendsto_finrank_newtonFiltration_div_pow φ).congr fun t ↦ ?_
    simp only [hg]
    rw [List.take_zero, Ideal.ofList_nil, finrank_quotLE_bot]
  obtain ⟨s, hs⟩ := eventually_atTop.1
    (eventually_natCast_eq_factorial_mul_of_tendsto_div_pow h0 hdiff hmono hlim)
  have htake : rs.take (Fintype.card K) = rs := List.take_of_length_le hlen.le
  simp only [hg] at hs
  rw [htake] at hs
  refine ⟨s, eq_top_iff.2 fun y _ ↦ ?_, hs s le_rfl⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t, ht⟩ := exists_mem_degLE x
  have hle := quotLE_mono (Ideal.ofList rs) (le_max_right t s)
  have heq := (hs s le_rfl).trans (hs _ (le_max_right t s)).symm
  rw [Submodule.eq_of_le_of_finrank_eq hle (by exact_mod_cast heq)]
  exact ⟨x, degLE_mono (le_max_left t s) ht, rfl⟩

/-- **Finiteness of the quotient by a regular sequence of forms of degree one.** If `F_1, …, F_n`
are homogeneous elements of Newton degree one of the associated graded ring `gr` of the Newton
filtration, `n` being the number of variables, and form a weakly regular sequence on `gr`, then
`gr / (F_1, …, F_n)` is finite dimensional. -/
theorem finiteDimensional_quotient_ofList_of_isWeaklyRegular {rs : List (NewtonGraded φ)}
    (hrs : ∀ r ∈ rs, r ∈ newtonGradedPiece φ 1)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (NewtonGraded φ) rs)
    (hlen : rs.length = Fintype.card K) :
    FiniteDimensional k (NewtonGraded φ ⧸ Ideal.ofList rs) := by
  obtain ⟨s, htop, -⟩ := exists_quotLE_eq_top_and_finrank hrs hreg hlen
  have : FiniteDimensional k (⊤ : Submodule k (NewtonGraded φ ⧸ Ideal.ofList rs)) :=
    htop ▸ inferInstance
  exact Submodule.topEquiv.finiteDimensional

/-- **The dimension of the quotient by a regular sequence of forms of degree one**
(Kouchnirenko). If `F_1, …, F_n` are homogeneous elements of Newton degree one of the associated
graded ring `gr` of the Newton filtration of a Laurent polynomial `φ` in `n` variables, and form a
weakly regular sequence on `gr`, then `gr / (F_1, …, F_n)` has dimension `n! · vol(Δ(φ))`, the
volume being normalized so that `ℤ^n` has covolume one. -/
theorem finrank_quotient_ofList_of_isWeaklyRegular {rs : List (NewtonGraded φ)}
    (hrs : ∀ r ∈ rs, r ∈ newtonGradedPiece φ 1)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (NewtonGraded φ) rs)
    (hlen : rs.length = Fintype.card K) :
    (finrank k (NewtonGraded φ ⧸ Ideal.ofList rs) : ℝ) =
      (Fintype.card K).factorial * volume.real (newtonPolytope φ) := by
  obtain ⟨s, htop, h⟩ := exists_quotLE_eq_top_and_finrank hrs hreg hlen
  rw [← finrank_top k, ← htop, h]

/-- If the associated graded ring of the Newton filtration of a Laurent polynomial in `n`
variables has a weakly regular sequence of `n` homogeneous elements of degree one, then the Newton
polytope is full dimensional. -/
theorem affineSpan_newtonPolytope_eq_top_of_isWeaklyRegular {rs : List (NewtonGraded φ)}
    (hrs : ∀ r ∈ rs, r ∈ newtonGradedPiece φ 1)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (NewtonGraded φ) rs)
    (hlen : rs.length = Fintype.card K) :
    affineSpan ℝ (newtonPolytope φ) = ⊤ := by
  have := finiteDimensional_quotient_ofList_of_isWeaklyRegular hrs hreg hlen
  have := Ideal.Quotient.nontrivial_iff.2 (ofList_ne_top hrs)
  have hpos : (0 : ℝ) < finrank k (NewtonGraded φ ⧸ Ideal.ofList rs) := by
    exact_mod_cast Module.finrank_pos
  rw [finrank_quotient_ofList_of_isWeaklyRegular hrs hreg hlen] at hpos
  exact measureReal_newtonPolytope_pos_iff.1
    (pos_of_mul_pos_right hpos (by positivity))

end NewtonGraded

end TauCeti.LaurentRing
