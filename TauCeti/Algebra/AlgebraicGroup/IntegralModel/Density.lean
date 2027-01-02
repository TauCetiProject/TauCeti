/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Density
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.SmoothSection

/-!
# Density of the integral points of a smooth group

Let `R` be a henselian local domain with fraction field `K`, for instance the ring of integers of a
nonarchimedean local field, and let `G` be a smooth affine group over `R` with connected generic
fibre. If `R` is not a field, the group `G(R)` is Zariski dense in the generic fibre `G_K`. No
completeness or separatedness of `R` is needed, and the residue field is arbitrary.

## Main results

* `TauCeti.IntegralModel.vanishingIdeal_integralPoints_eq_bot`: a function on `G_K` that vanishes on
  `G(R)` is zero.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §18, for the density of rational points.
* The Stacks Project, Tag 07M7, for the lifting of sections of smooth algebras along henselian
  pairs (R. Elkik, *Solutions d'équations à coefficients dans un anneau hensélien*, Ann. Sci. ENS 6
  (1973)).
-/

public section

open IsLocalRing TauCeti WithConv
open scoped nonZeroDivisors TensorProduct

namespace TauCeti.IntegralModel

section Lifting

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]

/-- Let `G = Spec H` be a smooth affine group over a henselian local ring `R`, let `c` lie in the
maximal ideal and let `D : H → R` be a derivation at the identity of `G`. Then `G` has a point over
`R` which agrees modulo `c²` with the first-order deformation `1 + c D` of the identity. -/
private theorem exists_point_sub_mem_of_derivation [HenselianLocalRing R] [Algebra.Smooth R H]
    {c : R} (hc : c ∈ maximalIdeal R) (D : H →ₗ[R] R)
    (hD : ∀ a b, D (a * b) = Coalgebra.counit a * D b + Coalgebra.counit b * D a) :
    ∃ x : H →ₐ[R] R, ∀ a, x a - (Coalgebra.counit a + c * D a) ∈ Ideal.span {c ^ 2} := by
  have : HenselianRing R (Ideal.span {c ^ 2}) :=
    Ideal.henselianRing_of_le (I := maximalIdeal R) <|
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_of_mem _ hc 2 two_pos)
  have hD1 : D 1 = 0 := by simpa using hD 1 1
  let f : H →ₐ[R] R ⧸ Ideal.span {c ^ 2} := AlgHom.ofLinearMap
    ((Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ (Coalgebra.counit + c • D)) (by simp [hD1])
    fun a b ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, Bialgebra.counit_mul, hD, ← map_mul]
      refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr ⟨-(D a * D b), ?_⟩)
      ring
  obtain ⟨x, hx⟩ := HenselianRing.comp_surjective (Ideal.span {c ^ 2}) f
  exact ⟨x, fun a ↦ Ideal.Quotient.eq.mp (by simpa [f] using DFunLike.congr_fun hx a)⟩

end Lifting

variable {R K H : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing H]

/-- A derivation at the identity of the generic fibre of `G = Spec H` has bounded denominators on
`H`: a nonzero multiple `b d` is the extension of a derivation `D : H → R` at the identity. -/
private theorem exists_linearMap_algebraMap_eq_smul_derivation [Bialgebra R H]
    [Algebra.FiniteType R H]
    (d : Derivation K (K ⊗[R] H) (Bialgebra.CounitAlgebra K (K ⊗[R] H) K)) :
    ∃ b : R, b ≠ 0 ∧ ∃ D : H →ₗ[R] R,
      (∀ h, algebraMap R K (D h) =
        b • Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K (d (1 ⊗ₜ h))) ∧
      ∀ u v, D (u * v) = Coalgebra.counit u * D v + Coalgebra.counit v * D u := by
  have := (IsFractionRing.injective R K).isDomain (algebraMap R K)
  let δ : H →ₗ[R] K := (((Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K).toLinearMap ∘ₗ
    d.toLinearMap).restrictScalars R) ∘ₗ TensorProduct.mk R K H 1
  have hδ (h : H) :
      δ h = Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[R] H) K (d (1 ⊗ₜ h)) := rfl
  have hmul (u v : H) : δ (u * v) = algebraMap R K (Coalgebra.counit u) * δ v +
      algebraMap R K (Coalgebra.counit v) * δ u := by
    have : (1 : K) ⊗ₜ[R] (u * v) = (1 ⊗ₜ u) * (1 ⊗ₜ v) := by simp
    simp only [hδ, this, d.leibniz, map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul]
    simp [Algebra.smul_def]
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType R H›
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples R⁰ s δ
  have hK := IsFractionRing.injective R K
  have key (h : H) : (b : R) • δ h ∈ LinearMap.range (Algebra.linearMap R K) := by
    have hh : h ∈ Algebra.adjoin R (s : Set H) := hs ▸ Algebra.mem_top
    induction hh using Algebra.adjoin_induction with
    | mem x hx => exact hb _ hx
    | algebraMap r =>
      have h1 : δ 1 = 0 := by simpa using hmul 1 1
      simp [Algebra.algebraMap_eq_smul_one, h1]
    | add x y _ _ hx hy =>
      rw [map_add, smul_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [hmul, smul_add, ← mul_smul_comm, ← mul_smul_comm, ← Algebra.smul_def, ← Algebra.smul_def]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  let D : H →ₗ[R] R := (LinearEquiv.ofInjective (Algebra.linearMap R K) hK).symm.toLinearMap ∘ₗ
    ((b : R) • δ).codRestrict _ key
  have hD (h : H) : algebraMap R K (D h) = (b : R) • δ h :=
    congrArg Subtype.val ((LinearEquiv.ofInjective (Algebra.linearMap R K) hK).apply_symm_apply
      (((b : R) • δ).codRestrict _ key h))
  refine ⟨b, nonZeroDivisors.ne_zero b.property, D, fun h ↦ (hD h).trans (by rw [hδ]),
    fun u v ↦ hK ?_⟩
  simp only [map_add, map_mul, hD, hmul, smul_add, mul_smul_comm]

/-- **The integral points are Zariski dense in the generic fibre.** Let `R` be a henselian local
domain which is not a field, with fraction field `K`, and let `G` be a smooth affine group over `R`
with connected generic fibre. A function on the generic fibre `G_K` that vanishes at the points of
`G(R)` is zero.

The closure of `G(R)` is a closed subgroup of `G_K`. Its Lie algebra contains every tangent vector
`d` at the identity: after scaling, `1 + c d` lifts modulo `c²` to a point of `G(R)`, for every `c`
in the maximal ideal. So the closure is all of `G_K`. The hypothesis that `R` is not a field cannot
be omitted, since the rational points of a group over a finite field are finite in number. -/
theorem vanishingIdeal_integralPoints_eq_bot [HopfAlgebra R H] [HenselianLocalRing R]
    (hR : ¬ IsField R) [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))] :
    HopfIdeal.vanishingIdeal (integralPoints R K H) = ⊥ := by
  refine HopfIdeal.eq_bot_of_lieSubalgebra_eq_top (H := _root_.CommHopfAlgCat.of K (K ⊗[R] H))
    (.of_connectedSpace K _) _ (eq_top_iff.mpr fun d _ ↦ ?_)
  refine (HopfIdeal.mem_lieSubalgebra_iff _ d).mpr fun x hx ↦ ?_
  replace hx := (HopfIdeal.mem_vanishingIdeal _ x).mp hx
  have hK := IsFractionRing.injective R K
  have := hK.isDomain (algebraMap R K)
  -- Clear denominators in `x` and in `d`.
  obtain ⟨⟨h, a⟩, ha⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K H 1) x
  replace ha : algebraMap R K a • x = 1 ⊗ₜ h := by simpa [Submonoid.smul_def] using ha
  obtain ⟨b, hb, D, hD, hmul⟩ := exists_linearMap_algebraMap_eq_smul_derivation (R := R) (H := H) d
  have hpt (y : WithConv (H →ₐ[R] R)) : y.ofConv h = 0 := hK <| by
    have := hx ⟨_, pointsBaseChange_mem_integralPoints (K := K) y⟩
    have h2 := congrArg (AlgHom.pointsBaseChange (k := R) (A := H) K y).ofConv ha
    rw [map_smul, this, smul_zero] at h2
    simpa using h2.symm
  have hDh : D h = 0 := by
    by_contra hne
    obtain ⟨ϖ, hϖ, hϖ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt IsLocalRing.isField_iff_maximalIdeal_eq.mpr hR)
    obtain ⟨y, hy⟩ := exists_point_sub_mem_of_derivation (c := ϖ * D h)
      (Ideal.mul_mem_right _ _ hϖ) D hmul
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hy h)
    have h0 : Coalgebra.counit (R := R) h = 0 := by simpa using hpt 1
    have h1 : y h = 0 := hpt (toConv y)
    rw [h0, h1] at hr
    refine (mem_maximalIdeal _).mp hϖ (.of_mul_eq_one (-r) ?_)
    have : ϖ * (D h) ^ 2 ≠ 0 := mul_ne_zero hϖ0 (pow_ne_zero 2 hne)
    exact mul_left_cancel₀ this (by linear_combination -hr)
  have h3 := hD h
  rw [hDh, map_zero, ← ha, Algebra.smul_def] at h3
  have h4 := (mul_eq_zero.mp h3.symm).resolve_left (by simpa using hb)
  have ha0 : algebraMap R K a ≠ 0 := by simp
  rw [d.map_smul, map_smul] at h4
  exact (Bialgebra.CounitAlgebra.algEquivSelf K _ K).injective <|
    ((smul_eq_zero.mp h4).resolve_left ha0).trans (map_zero _).symm

end TauCeti.IntegralModel
