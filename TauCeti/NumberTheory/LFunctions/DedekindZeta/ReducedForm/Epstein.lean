/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.ModulusOne
import Mathlib.RingTheory.FractionalIdeal.Norm
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.QuadraticOrder.Maximal

/-!
# Form ideals and Epstein zeta sums for imaginary quadratic fields

For a negative fundamental discriminant `-d` and a primitive positive definite integral binary
quadratic form `f = a x² + b x y + c y²` of discriminant `-d`, this module attaches the invertible
fractional ideal `I_f = a ℤ + ((-b + √(-d))/2) ℤ` and integral ideal `formIdeal` of
`𝓞 (ℚ(√(-d)))`, proves `N(I_f) = |a|` and `N(m a - n ((-b + √(-d))/2)) / N(I_f) = f(m, n)`, and
identifies the partial zeta function of `[I_f]⁻¹` on `Re s > 1` with the normalized Epstein sum

`ζ(s, [I_f]⁻¹) = w(d)⁻¹ ∑_{(m, n) ≠ (0, 0)} f(m, n) ^ (-s)`.

This supplies the ideal-class Epstein identity used by
`TauCeti.NumberTheory.LFunctions.DedekindZeta.ReducedForm`.
-/

public section

open Complex Filter Finset Module NumberField
open scoped nonZeroDivisors NumberField Topology

namespace TauCeti.LFunctions

open GlobalNumberFields

section Helpers

/-- Every nonzero integral ideal is prime to the trivial modulus `Modulus.one K`. -/
private theorem mem_integralIdealsPrimeTo_one {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) : (J : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo (Modulus.one K) := by
  rw [← integralIdealsPrimeToOneEquiv_symm_apply_coe (K := K) J]
  exact (integralIdealsPrimeToOneEquiv.symm J).property

/-- Helper: `spanSingleton α * I⁻¹ ≤ 1` whenever `α ∈ I`. -/
private theorem spanSingleton_mul_inv_le_one {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {α : K} (hα : α ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ α * ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ α ≤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr hα
  calc FractionalIdeal.spanSingleton (𝓞 K)⁰ α * ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : _)
      ≤ (I : _) * ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : _) := by
        rw [FractionalIdeal.mul_le]
        intro x hx y hy
        exact FractionalIdeal.mul_mem_mul (hspan hx) hy
    _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Helper: a fractional ideal `J ≤ 1` pulled back to `𝓞 K` coerces back to `J`. -/
private theorem coeIdeal_comap_eq {K : Type*} [Field K]
    {J : FractionalIdeal (𝓞 K)⁰ K} (hJ1 : J ≤ 1) :
    (((FractionalIdeal.coeToSubmodule J).comap (Algebra.linearMap (𝓞 K) K) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) = J := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    exact hy
  · intro hx
    obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).mp (hJ1 hx)
    refine (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, ?_, hy⟩
    change algebraMap (𝓞 K) K y ∈ J
    rwa [hy]

/-- Helper: any integral ideal `J` in class `[I]⁻¹` satisfies `(α) = J I` for some `α ∈ I \ {0}`. -/
private theorem exists_gen_of_idealClass_eq_inv {K : Type*} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (J : (Ideal (𝓞 K))⁰)
    (hJ : idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ =
      oneEquivClassGroup.symm (ClassGroup.mk K I)⁻¹) :
    ∃ αu : Kˣ, FractionalIdeal.spanSingleton (𝓞 K)⁰ (αu : K) =
      (J.val : FractionalIdeal (𝓞 K)⁰ K) * (I : _) ∧ (αu : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  have hJ0 : (J.val : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    (FractionalIdeal.coeIdeal_ne_zero).mpr (mem_nonZeroDivisors_iff_ne_zero.mp J.property)
  have hmk : ClassGroup.mk K (Units.mk0 (J.val : FractionalIdeal (𝓞 K)⁰ K) hJ0) =
      (ClassGroup.mk K I)⁻¹ := by
    have h := congrArg oneEquivClassGroup hJ
    rw [MulEquiv.apply_symm_apply, oneEquivClassGroup_idealClass, ← ClassGroup.mk_mk0 K] at h
    exact (congrArg (ClassGroup.mk K) (Units.ext (by
      rw [Units.val_mk0, FractionalIdeal.coe_mk0,
        integralIdealsPrimeToOneEquiv_apply_coe]))).trans h
  obtain ⟨αu, hαu⟩ := ClassGroup.mk_eq_one_iff_exists.mp
    (show ClassGroup.mk K (Units.mk0 (J.val : FractionalIdeal (𝓞 K)⁰ K) hJ0 * I) = 1 by
      rw [map_mul, hmk, inv_mul_cancel])
  have hα_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (αu : K) =
      (J.val : FractionalIdeal (𝓞 K)⁰ K) * (I : _) := by
    rw [← coe_toPrincipalIdeal, hαu, Units.val_mul]; rfl
  exact ⟨αu, hα_eq, (mul_le_of_le_one_left' FractionalIdeal.coeIdeal_le_one :
    (J.val : FractionalIdeal (𝓞 K)⁰ K) * (I : _) ≤ (I : _))
    (hα_eq ▸ FractionalIdeal.mem_spanSingleton_self _ _)⟩

/-- The indicator of the trivial-modulus class `c` equals `1` at every ideal of class `c`. -/
private theorem rayClassCoeff_one_eq_one_of_idealClass {K : Type*} [Field K] [NumberField K]
    {c : RayClassGroup (Modulus.one K)}
    (J : {J : (Ideal (𝓞 K))⁰ //
      idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c}) :
    rayClassCoeff (Modulus.one K) c J.val = 1 := by
  have h := rayClassCoeff_idealClass (⟨J.val, mem_integralIdealsPrimeTo_one J.val⟩ :
    integralIdealsPrimeTo (Modulus.one K)) J.val.property
  rwa [J.property] at h

end Helpers

section Epstein

variable (d : ℕ) [NeZero d]

private local instance : Fact (¬ IsSquare (-d : ℤ)) :=
  ⟨fun h ↦ by
    obtain ⟨r, hr⟩ := h
    have : 0 < (d : ℤ) := by exact_mod_cast NeZero.pos d
    nlinarith⟩

private local instance : IsTotallyComplex (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.mpr (by simpa using NeZero.pos d)

/-- **Normalized form evaluation for the conjugate ideal `a ℤ + ((b + √(-d))/2) ℤ`.** -/
theorem norm_conjFormIdeal_gen_div_absNorm (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (ha : 0 < f.a) (m n : ℤ) :
    QuadraticAlgebra.norm (m • (f.a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) +
        n • (⟨(f.b : ℚ) / 2, 1 / 2⟩ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) / (f.a : ℚ) =
      (f.eval m n : ℚ) := by
  have hd : (f.b : ℚ) ^ 2 - 4 * (f.a : ℚ) * (f.c : ℚ) = -(d : ℚ) := by
    exact_mod_cast hf
  have hnorm : QuadraticAlgebra.norm (m • (f.a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) +
      n • (⟨(f.b : ℚ) / 2, 1 / 2⟩ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) =
      (f.a : ℚ) * (f.eval m n : ℚ) := by
    simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, add_zero, zero_mul, BinaryQuadraticForm.eval_def,
      Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast]
    linear_combination (n : ℚ) ^ 2 / 4 * hd
  have haQ : (f.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hnorm]
  field_simp

/-- The element `m a - n ((-b + √(-d))/2)` of `ℚ(√(-d))`. -/
private def formVec (f : BinaryQuadraticForm ℤ) (v : ℤ × ℤ) :
    QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0 :=
  v.1 • (f.a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) + (-v.2) • f.idealGenerator (-d : ℤ)

private theorem formVec_ne_zero_iff (f : BinaryQuadraticForm ℤ) (ha : f.a ≠ 0) (v : ℤ × ℤ) :
    formVec d f v ≠ 0 ↔ v ≠ 0 := by
  have hli := BinaryQuadraticForm.linearIndependent_idealGenerators f (-d : ℤ) ha
  constructor
  · intro hv h0; apply hv
    simp only [formVec, h0, Prod.fst_zero, Prod.snd_zero, neg_zero, zero_smul, add_zero]
  · intro hv h0
    apply hv
    have hpair := (LinearIndependent.pair_iff.mp hli) v.1 (-v.2) h0
    exact Prod.ext hpair.1 (neg_eq_zero.mp hpair.2)

private theorem formVec_injective (f : BinaryQuadraticForm ℤ) (ha : f.a ≠ 0) :
    Function.Injective (formVec d f) := by
  intro v w h
  have h0 : formVec d f (v - w) = 0 := by
    change (v.1 - w.1) • (f.a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) +
      (-(v.2 - w.2)) • f.idealGenerator (-d : ℤ) = 0
    have heq : formVec d f v - formVec d f w = 0 := sub_eq_zero.mpr h
    rw [formVec, formVec] at heq
    rw [show (-(v.2 - w.2)) = (-v.2) - (-w.2) by ring, sub_smul, sub_smul]
    linear_combination heq
  have hvw : v - w = 0 :=
    not_not.mp ((formVec_ne_zero_iff d f ha (v - w)).not.mp (not_not.mpr h0))
  exact sub_eq_zero.mp hvw

section WithFundamental

variable (hfund : Int.IsFundamentalDiscr (-d : ℤ))
include hfund

/-- The invertible fractional ideal of `𝓞 (ℚ(√(-d)))` attached to a primitive form `f` of
negative fundamental discriminant `-d`: `I_f = a ℤ + ((-b + √(-d))/2) ℤ`. -/
noncomputable def formIdealUnits (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) :
    (FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
      (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))ˣ :=
  QuadraticOrder.fractionalIdealUnitsEquivOfIsFundamentalDiscr
    (hD := hfund.emod_four_eq_zero_or_one)
    hfund (f.invertibleFractionalIdeal (-d : ℤ) hf hp)

/-- Membership in `formIdealUnits` agrees with membership in `f.fractionalIdeal`. -/
@[simp]
theorem mem_formIdealUnits_iff (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (x : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) :
    x ∈ (formIdealUnits d hfund f hf hp :
        FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
          (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) ↔
      x ∈ f.fractionalIdeal (-d : ℤ) hf := by
  simp only [formIdealUnits,
    QuadraticOrder.mem_fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund,
    BinaryQuadraticForm.coe_invertibleFractionalIdeal]

/-- The fractional form ideal is integral (`≤ 1`). -/
theorem formIdealUnits_le_one (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) :
    (formIdealUnits d hfund f hf hp :
      FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
        (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) ≤ 1 := by
  intro x hx
  rw [mem_formIdealUnits_iff] at hx
  obtain ⟨⟨r, hr⟩, rfl⟩ :=
    (FractionalIdeal.mem_one_iff _).mp (f.fractionalIdeal_le_one (-d : ℤ) hf hx)
  have hO := (QuadraticOrder.numberFieldOrder_eq_maximal_iff (-d : ℤ)
    hfund.emod_four_eq_zero_or_one).mpr hfund
  have hr_max :
      r ∈ (maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)).toSubalgebra := by
    have := congrArg (fun M : NumberFieldOrder (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) ↦
      r ∈ M.toSubalgebra) hO
    exact this.mp hr
  refine (FractionalIdeal.mem_one_iff _).mpr
    ⟨maximalOrderRingEquiv (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) ⟨r, hr_max⟩, ?_⟩
  exact algebraMap_maximalOrderRingEquiv ⟨r, hr_max⟩

/-- The nonzero integral ideal `I_f = a ℤ + ((-b + √(-d))/2) ℤ` of `𝓞 (ℚ(√(-d)))` attached to a
primitive form `f` of negative fundamental discriminant `-d`. -/
noncomputable def formIdeal (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) :
    (Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)))⁰ :=
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  let I := (formIdealUnits d hfund f hf hp : FractionalIdeal (𝓞 K)⁰ K)
  ⟨(FractionalIdeal.coeToSubmodule I).comap (Algebra.linearMap (𝓞 K) K), by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hbot
    have h0 : I = 0 := by
      dsimp only [I]
      rw [← coeIdeal_comap_eq (formIdealUnits_le_one d hfund f hf hp), hbot,
        show (0 : Ideal (𝓞 K)) = ⊥ from rfl, FractionalIdeal.coeIdeal_bot]
    exact Units.ne_zero (formIdealUnits d hfund f hf hp) h0⟩

/-- Membership of an algebraic integer in `formIdeal`. -/
@[simp]
theorem mem_formIdeal_iff (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (x : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) :
    x ∈ (formIdeal d hfund f hf hp : Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))) ↔
      (x : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) ∈ f.fractionalIdeal (-d : ℤ) hf :=
  mem_formIdealUnits_iff d hfund f hf hp (x : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)

/-- The integral form ideal embeds back as `formIdealUnits`. -/
@[simp]
theorem coeIdeal_formIdeal (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) :
    ((formIdeal d hfund f hf hp : Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))) :
      FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
        (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) =
      (formIdealUnits d hfund f hf hp :
        FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
          (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) :=
  coeIdeal_comap_eq (formIdealUnits_le_one d hfund f hf hp)

/-- **The absolute norm of the form ideal is `|a|`.** -/
theorem absNorm_formIdeal (f : BinaryQuadraticForm ℤ) (hf : f.discrim = -d) (hp : f.IsPrimitive) :
    Ideal.absNorm (formIdeal d hfund f hf hp : Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))) =
      f.a.natAbs := by
  have hO := (QuadraticOrder.numberFieldOrder_eq_maximal_iff (-d : ℤ)
    hfund.emod_four_eq_zero_or_one).mpr hfund
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  let I := (formIdeal d hfund f hf hp : Ideal (𝓞 K))
  let O : Subalgebra ℤ K :=
    (QuadraticOrder.numberFieldOrder (-d : ℤ) hfund.emod_four_eq_zero_or_one).toSubalgebra
  let J : Submodule O K := f.fractionalIdeal (-d : ℤ) hf
  let e_ring : O ≃+* 𝓞 K :=
    (Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra hO)).toRingEquiv.trans
      (maximalOrderRingEquiv K)
  let e : 𝓞 K ≃+ O := e_ring.symm.toAddEquiv
  have he_coe (x : 𝓞 K) : ((e x : O) : K) = (x : K) := by
    set y : (maximalNumberFieldOrder K).toSubalgebra :=
      Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra hO) (e x)
    have h1 : maximalOrderRingEquiv K y = x := e_ring.apply_symm_apply x
    have h2 := algebraMap_maximalOrderRingEquiv y
    rw [h1] at h2; exact h2.symm
  have hsub : (J.restrictScalars ℤ).toAddSubgroup.addSubgroupOf O.toSubmodule.toAddSubgroup =
      I.toAddSubgroup.map e.toAddMonoidHom := by
    ext y; refine ⟨fun hy ↦ ⟨e.symm y, (mem_formIdeal_iff d hfund f hf hp (e.symm y)).mpr ?_,
      e.apply_symm_apply y⟩, fun ⟨x, hx, hx_eq⟩ ↦ ?_⟩
    · exact (by simpa [e.apply_symm_apply] using (he_coe (e.symm y)).symm :
        ((e.symm y : 𝓞 K) : K) = (y : K)) ▸ hy
    · subst hx_eq; change ((e x : O) : K) ∈ J
      rw [he_coe x]; exact (mem_formIdeal_iff d hfund f hf hp x).mp hx
  have hcomap : (I.toAddSubgroup.map e.toAddMonoidHom).comap e.toAddMonoidHom =
      I.toAddSubgroup := by
    ext x; exact ⟨fun ⟨y, hy, heq⟩ ↦ e.injective heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [Ideal.absNorm_eq_natCard, show Nat.card (𝓞 K ⧸ I) =
      (J.restrictScalars ℤ).toAddSubgroup.relIndex O.toSubmodule.toAddSubgroup by
    rw [AddSubgroup.relIndex, hsub,
      ← AddSubgroup.index_comap_of_surjective (f := e.toAddMonoidHom) _ e.surjective,
      hcomap, AddSubgroup.index]; rfl]
  exact BinaryQuadraticForm.relIndex_fractionalIdeal f (-d : ℤ) hf

/-- **Normalized form evaluation.** For a primitive form `f = (a, b, c)` of negative fundamental
discriminant `-d` with `a > 0`, the element `m a - n ((-b + √(-d))/2)` of `I_f` satisfies
`N(m a - n ((-b + √(-d))/2)) / N(I_f) = f(m, n)`. -/
theorem norm_formIdeal_gen_div_absNorm (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) (m n : ℤ) :
    QuadraticAlgebra.norm (m • (f.a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) -
        n • f.idealGenerator (-d : ℤ)) /
        (Ideal.absNorm (formIdeal d hfund f hf hp :
          Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))) : ℚ) =
      (f.eval m n : ℚ) := by
  have hnat : (f.a.natAbs : ℚ) = (f.a : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha.le]
  rw [absNorm_formIdeal, hnat, sub_eq_add_neg, ← neg_smul,
    BinaryQuadraticForm.norm_idealGenerators f (-d : ℤ) hf m (-n), neg_neg]
  have haQ : (f.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

private theorem formVec_mem_formIdealUnits (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (v : ℤ × ℤ) :
    formVec d f v ∈ (formIdealUnits d hfund f hf hp :
      FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
        (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) := by
  rw [mem_formIdealUnits_iff, BinaryQuadraticForm.mem_fractionalIdeal_iff]
  exact ⟨v.1, -v.2, rfl⟩

private theorem exists_formVec_eq (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) {x : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0}
    (hx : x ∈ (formIdealUnits d hfund f hf hp :
      FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
        (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))) :
    ∃ v : ℤ × ℤ, formVec d f v = x := by
  rw [mem_formIdealUnits_iff, BinaryQuadraticForm.mem_fractionalIdeal_iff] at hx
  obtain ⟨m, n, hmn⟩ := hx
  exact ⟨(m, -n), by simpa [formVec] using hmn⟩

/-- The integral ideal `(α) I_f⁻¹` associated to a nonzero vector `v = (m, n)` via `I_f`. -/
private noncomputable def epsteinIdeal (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a)
    (v : {v : ℤ × ℤ // v ≠ 0}) : (Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)))⁰ :=
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  let I := formIdealUnits d hfund f hf hp
  let α := formVec d f v.val
  let J : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.spanSingleton (𝓞 K)⁰ α * ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : _)
  ⟨(FractionalIdeal.coeToSubmodule J).comap (Algebra.linearMap (𝓞 K) K), by
    have hα : α ≠ 0 := (formVec_ne_zero_iff d f ha.ne' v.val).mpr v.property
    have hJ0 : J ≠ 0 := mul_ne_zero
      (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hα)
      (Units.ne_zero I⁻¹)
    have hJ1 : J ≤ 1 := spanSingleton_mul_inv_le_one I
      (formVec_mem_formIdealUnits d hfund f hf hp v.val)
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hbot
    apply hJ0
    rw [← coeIdeal_comap_eq hJ1, hbot,
      show (0 : Ideal (𝓞 K)) = ⊥ from rfl, FractionalIdeal.coeIdeal_bot]⟩

private theorem coeIdeal_epsteinIdeal (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a)
    (v : {v : ℤ × ℤ // v ≠ 0}) :
    ((epsteinIdeal d hfund f hf hp ha v :
        Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))) :
      FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
        (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) =
      FractionalIdeal.spanSingleton (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
        (formVec d f v.val) *
        (((formIdealUnits d hfund f hf hp)⁻¹ : (FractionalIdeal
          (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))⁰
          (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))ˣ) : _) :=
  coeIdeal_comap_eq (spanSingleton_mul_inv_le_one _
    (formVec_mem_formIdealUnits d hfund f hf hp v.val))

private theorem absNorm_epsteinIdeal (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a)
    (v : {v : ℤ × ℤ // v ≠ 0}) :
    (Ideal.absNorm (epsteinIdeal d hfund f hf hp ha v :
      Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))) : ℤ) = f.eval v.val.1 v.val.2 := by
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  let I := formIdealUnits d hfund f hf hp
  have hmul : ((epsteinIdeal d hfund f hf hp ha v : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
      ((formIdeal d hfund f hf hp : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (formVec d f v.val) := by
    rw [coeIdeal_epsteinIdeal, coeIdeal_formIdeal, mul_assoc]
    have hinv : ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) * (I : _) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hinv, mul_one]
  have hnorm_eq : (Ideal.absNorm (epsteinIdeal d hfund f hf hp ha v : Ideal (𝓞 K)) : ℚ) *
      (Ideal.absNorm (formIdeal d hfund f hf hp : Ideal (𝓞 K)) : ℚ) =
      |Algebra.norm ℚ (formVec d f v.val)| := by
    have h := congrArg FractionalIdeal.absNorm hmul
    rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.absNorm_span_singleton] at h
    exact h
  have hpos : 0 ≤ QuadraticAlgebra.norm (formVec d f v.val) := by
    rw [QuadraticAlgebra.norm_def]
    have : (0 : ℚ) < (d : ℚ) := by exact_mod_cast NeZero.pos d
    have hcast : ((-d : ℤ) : ℚ) = -(d : ℚ) := by push_cast; rfl
    nlinarith [sq_nonneg (formVec d f v.val).re, sq_nonneg (formVec d f v.val).im, hcast]
  rw [Algebra.norm_quadraticAlgebra_apply, abs_of_nonneg hpos] at hnorm_eq
  have hIpos : (0 : ℚ) < (Ideal.absNorm (formIdeal d hfund f hf hp : Ideal (𝓞 K)) : ℚ) := by
    rw [absNorm_formIdeal, ← Int.cast_natCast, Int.natAbs_of_nonneg ha.le]
    exact_mod_cast ha
  have hform : QuadraticAlgebra.norm (formVec d f v.val) /
      (Ideal.absNorm (formIdeal d hfund f hf hp : Ideal (𝓞 K)) : ℚ) =
      (f.eval v.val.1 v.val.2 : ℚ) := by
    have heq : formVec d f v.val =
        v.val.1 • (f.a : K) - v.val.2 • f.idealGenerator (-d : ℤ) := by
      rw [formVec, sub_eq_add_neg, neg_smul]
    rw [heq]
    exact norm_formIdeal_gen_div_absNorm d hfund f hf hp ha v.val.1 v.val.2
  have hdiv : (Ideal.absNorm (epsteinIdeal d hfund f hf hp ha v : Ideal (𝓞 K)) : ℚ) =
      (f.eval v.val.1 v.val.2 : ℚ) := by
    rw [← hform, eq_div_iff hIpos.ne']
    exact hnorm_eq
  exact_mod_cast hdiv

private theorem idealClass_epsteinIdeal (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a)
    (v : {v : ℤ × ℤ // v ≠ 0}) :
    idealClass (Modulus.one (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))
      ⟨epsteinIdeal d hfund f hf hp ha v,
        mem_integralIdealsPrimeTo_one (epsteinIdeal d hfund f hf hp ha v)⟩ =
      oneEquivClassGroup.symm (ClassGroup.mk (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)
        (formIdealUnits d hfund f hf hp))⁻¹ := by
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  let I := formIdealUnits d hfund f hf hp
  let J := epsteinIdeal d hfund f hf hp ha v
  have hα : formVec d f v.val ≠ 0 := (formVec_ne_zero_iff d f ha.ne' v.val).mpr v.property
  apply oneEquivClassGroup.injective
  rw [MulEquiv.apply_symm_apply, oneEquivClassGroup_idealClass, ← ClassGroup.mk_mk0 K]
  have heq : FractionalIdeal.mk0 K
      (integralIdealsPrimeToOneEquiv ⟨(J : Ideal (𝓞 K)), mem_integralIdealsPrimeTo_one J⟩) =
      toPrincipalIdeal (𝓞 K) K (Units.mk0 (formVec d f v.val) hα) * I⁻¹ := by
    apply Units.ext
    rw [FractionalIdeal.coe_mk0, integralIdealsPrimeToOneEquiv_apply_coe,
      Units.val_mul, coe_toPrincipalIdeal, coeIdeal_epsteinIdeal]
    rfl
  rw [heq, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul, map_inv]

/-- Every fibre of `epsteinIdeal` over the class `[I_f]⁻¹` is in bijection with `(𝓞 K)ˣ`. -/
private theorem nonempty_equiv_units_fiber_epsteinIdeal (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a)
    (J : (Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)))⁰)
    (hJ : idealClass (Modulus.one (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))
      ⟨J, mem_integralIdealsPrimeTo_one J⟩ =
      oneEquivClassGroup.symm (ClassGroup.mk (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)
        (formIdealUnits d hfund f hf hp))⁻¹) :
    Nonempty ((𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))ˣ ≃
      {v : {v : ℤ × ℤ // v ≠ 0} // epsteinIdeal d hfund f hf hp ha v = J}) := by
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  let I := formIdealUnits d hfund f hf hp
  obtain ⟨αu, hα_eq, hα_mem⟩ := exists_gen_of_idealClass_eq_inv I J hJ
  have hu_mem (u : (𝓞 K)ˣ) : ((u : 𝓞 K) : K) * (αu : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
    have h := FractionalIdeal.mul_mem_mul
      ((FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨(u : 𝓞 K), rfl⟩) hα_mem
    rwa [one_mul] at h
  let toVec (u : (𝓞 K)ˣ) : {v : ℤ × ℤ // v ≠ 0} :=
    ⟨(exists_formVec_eq d hfund f hf hp (hu_mem u)).choose, by
      rw [← formVec_ne_zero_iff d f ha.ne',
        (exists_formVec_eq d hfund f hf hp (hu_mem u)).choose_spec]
      exact mul_ne_zero (by exact_mod_cast Units.ne_zero u) αu.ne_zero⟩
  have htoVec_spec (u : (𝓞 K)ˣ) : formVec d f (toVec u).val = ((u : 𝓞 K) : K) * (αu : K) :=
    (exists_formVec_eq d hfund f hf hp (hu_mem u)).choose_spec
  have htoVec_mem (u : (𝓞 K)ˣ) : epsteinIdeal d hfund f hf hp ha (toVec u) = J := by
    apply Subtype.ext
    have hsp_u : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u : 𝓞 K) : K) = 1 := by
      rw [← map_one (FractionalIdeal.spanSingleton (𝓞 K)⁰ (P := K))]
      exact (FractionalIdeal.spanSingleton_eq_spanSingleton.mpr
        ⟨u, by simp [Units.smul_def, Algebra.smul_def]⟩).symm
    rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 K) (K := K), coeIdeal_epsteinIdeal, htoVec_spec,
      map_mul, hsp_u, one_mul, hα_eq, mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  refine ⟨Equiv.ofBijective (fun u ↦ ⟨toVec u, htoVec_mem u⟩)
    ⟨fun u₁ u₂ heq ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩⟩
  · have h := congrArg (fun x ↦ formVec d f x.val.val) heq
    simp only [htoVec_spec] at h
    exact Units.ext (RingOfIntegers.coe_injective (mul_right_cancel₀ αu.ne_zero h))
  · have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ (formVec d f v.val) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (αu : K) := by
      have h2 := congrArg (· * (I : FractionalIdeal (𝓞 K)⁰ K))
        (show FractionalIdeal.spanSingleton (𝓞 K)⁰ (formVec d f v.val) *
          ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : _) = (J.val : _) by
          rw [← hv, coeIdeal_epsteinIdeal])
      rwa [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, ← hα_eq] at h2
    obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp
    refine ⟨u⁻¹, Subtype.ext (Subtype.ext (formVec_injective d f ha.ne' ?_))⟩
    have hsm : ((u : 𝓞 K) : K) * formVec d f v.val = (αu : K) := by
      have h := hu; rw [Units.smul_def] at h; exact h
    rw [htoVec_spec, ← hsm, ← mul_assoc, show ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : 𝓞 K) : K) = 1 by simp,
      one_mul]

/-- Global equivalence `(𝓞 K)ˣ × {J ∈ [I_f]⁻¹} ≃ (ℤ × ℤ \ {0})` preserving ideal norms. -/
private theorem exists_units_prod_class_equiv (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) :
    let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
    let c := oneEquivClassGroup.symm (ClassGroup.mk K (formIdealUnits d hfund f hf hp))⁻¹
    ∃ e : (𝓞 K)ˣ ×
        {J : (Ideal (𝓞 K))⁰ //
          idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c} ≃
        {v : ℤ × ℤ // v ≠ 0},
      ∀ p, (Ideal.absNorm (p.2.val : Ideal (𝓞 K)) : ℤ) = f.eval (e p).val.1 (e p).val.2 := by
  intro K c
  let φ := epsteinIdeal d hfund f hf hp ha
  have hfib (J : {J : (Ideal (𝓞 K))⁰ //
      idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c}) :=
    nonempty_equiv_units_fiber_epsteinIdeal d hfund f hf hp ha J.val J.property
  let e : (𝓞 K)ˣ ×
      {J : (Ideal (𝓞 K))⁰ // idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c} ≃
      {v : ℤ × ℤ // v ≠ 0} :=
    { toFun := fun ⟨u, J⟩ ↦ ((hfib J).some u).val
      invFun := fun v ↦
        let J : {J : (Ideal (𝓞 K))⁰ //
            idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c} :=
          ⟨φ v, idealClass_epsteinIdeal d hfund f hf hp ha v⟩
        ((hfib J).some.symm ⟨v, rfl⟩, J)
      left_inv := fun ⟨u, J⟩ ↦ by
        have hsub : (⟨φ ((hfib J).some u).val,
            idealClass_epsteinIdeal d hfund f hf hp ha _⟩ :
            {J : (Ideal (𝓞 K))⁰ //
              idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c}) = J :=
          Subtype.ext ((hfib J).some u).property
        refine Prod.ext ?_ hsub
        dsimp only
        have : ∀ (J' : {J : (Ideal (𝓞 K))⁰ //
              idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c})
            (_ : J' = J) (w : {v : {v : ℤ × ℤ // v ≠ 0} // φ v = J'.val}),
            w.val = ((hfib J).some u).val → (hfib J').some.symm w = u := by
          rintro J' rfl ⟨w, hw⟩ hweq
          rw [show (⟨w, hw⟩ : {v : {v : ℤ × ℤ // v ≠ 0} // φ v = J'.val}) = (hfib J').some u
            from Subtype.ext hweq, Equiv.symm_apply_apply]
        exact this _ hsub _ rfl
      right_inv := fun v ↦
        congrArg Subtype.val
          ((hfib ⟨φ v, idealClass_epsteinIdeal d hfund f hf hp ha v⟩).some.apply_symm_apply
            ⟨v, rfl⟩) }
  refine ⟨e, fun ⟨u, J⟩ ↦ ?_⟩
  rw [← absNorm_epsteinIdeal d hfund f hf hp ha (e (u, J))]
  exact congrArg (fun X : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm X.val : ℤ))
    ((hfib J).some u).property.symm

/-- For a primitive positive definite form `f` of negative fundamental discriminant `-d` and
`Re s > 1`, the Epstein series `∑_{(m,n)≠(0,0)} f(m,n)^(-s)` converges absolutely. -/
theorem summable_norm_eval_cpow_neg (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : {v : ℤ × ℤ // v ≠ 0} ↦ ‖(f.eval v.val.1 v.val.2 : ℂ) ^ (-s)‖ := by
  let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  let c := oneEquivClassGroup.symm (ClassGroup.mk K (formIdealUnits d hfund f hf hp))⁻¹
  obtain ⟨e, he⟩ := exists_units_prod_class_equiv d hfund f hf hp ha
  have hsumK : Summable fun J : (Ideal (𝓞 K))⁰ ↦
      ‖idealTerm K (rayClassCoeff (Modulus.one K) c) s J‖ :=
    (summable_idealTerm_of_bounded_of_one_lt_re (norm_rayClassCoeff_le_one _ _) hs).norm
  have hsumJ : Summable fun J : {J : (Ideal (𝓞 K))⁰ //
      idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c} ↦
      ‖(Ideal.absNorm J.val.val : ℂ) ^ (-s)‖ := by
    refine (hsumK.comp_injective Subtype.val_injective).congr fun J ↦ ?_
    have h1 : rayClassCoeff (Modulus.one K) c J.val = 1 := by
      have h := rayClassCoeff_idealClass (⟨J.val, mem_integralIdealsPrimeTo_one J.val⟩ :
        integralIdealsPrimeTo (Modulus.one K)) J.val.property
      rwa [J.property] at h
    simp only [Function.comp_apply, idealTerm_def, h1, Complex.cpow_neg, div_eq_mul_inv, one_mul]
  have : Finite (𝓞 K)ˣ :=
    TauCeti.NumberField.Units.finite_units_of_isTotallyComplex (QuadraticAlgebra.finrank_eq_two _ _)
  cases nonempty_fintype (𝓞 K)ˣ
  have hprod : Summable fun p : (𝓞 K)ˣ ×
      {J : (Ideal (𝓞 K))⁰ //
        idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c} ↦
      ‖(f.eval (e p).val.1 (e p).val.2 : ℂ) ^ (-s)‖ := by
    have hconst : Summable fun (_ : (𝓞 K)ˣ) ↦ (1 : ℝ) := (hasSum_fintype _).summable
    refine (summable_mul_of_summable_norm hconst.norm hsumJ.norm).congr fun ⟨u, J⟩ ↦ ?_
    rw [one_mul, ← he (u, J), Int.cast_natCast]
  exact e.summable_iff.mp hprod

/-- **Partial zeta function as a normalized Epstein sum.** For a negative fundamental discriminant
`-d`, a primitive positive definite form `f` of discriminant `-d`, and `Re s > 1`, the Dirichlet
series of the ideal class `[I_f]⁻¹` is `w(d)⁻¹ ∑_{(m, n) ≠ (0, 0)} f(m, n)^(-s)`. -/
theorem LSeries_rayClassCoeff_eq_inv_card_units_mul_tsum_eval (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) {s : ℂ} (hs : 1 < s.re) :
    let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
    let c := oneEquivClassGroup.symm (ClassGroup.mk K (formIdealUnits d hfund f hf hp))⁻¹
    LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s =
      (Nat.card (𝓞 K)ˣ : ℂ)⁻¹ *
        ∑' v : {v : ℤ × ℤ // v ≠ 0}, (f.eval v.val.1 v.val.2 : ℂ) ^ (-s) := by
  intro K c
  obtain ⟨e, he⟩ := exists_units_prod_class_equiv d hfund f hf hp ha
  have hsumK : Summable (idealTerm K (rayClassCoeff (Modulus.one K) c) s) :=
    summable_idealTerm_of_bounded_of_one_lt_re (norm_rayClassCoeff_le_one _ _) hs
  have : Finite (𝓞 K)ˣ :=
    TauCeti.NumberField.Units.finite_units_of_isTotallyComplex (QuadraticAlgebra.finrank_eq_two _ _)
  cases nonempty_fintype (𝓞 K)ˣ
  have htsum_class : ∑' J : (Ideal (𝓞 K))⁰, idealTerm K (rayClassCoeff (Modulus.one K) c) s J =
      ∑' J : {J : (Ideal (𝓞 K))⁰ //
        idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c},
        (Ideal.absNorm J.val.val : ℂ) ^ (-s) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {J : (Ideal (𝓞 K))⁰ |
        idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c})]
    · exact tsum_congr fun J ↦ by
        simp only [idealTerm_def, rayClassCoeff_one_eq_one_of_idealClass J, Complex.cpow_neg,
          div_eq_mul_inv, one_mul]
    · intro J hJ; by_contra hne; exact hJ (by
        simp only [idealTerm_def,
          rayClassCoeff_apply_of_idealClass_ne (mem_integralIdealsPrimeTo_one J) hne, zero_div])
  have hJ_norm : Summable fun J : {J : (Ideal (𝓞 K))⁰ //
      idealClass (Modulus.one K) ⟨J, mem_integralIdealsPrimeTo_one J⟩ = c} ↦
      ‖(Ideal.absNorm J.val.val : ℂ) ^ (-s)‖ :=
    (hsumK.norm.comp_injective Subtype.val_injective).congr fun J ↦ by
      simp only [Function.comp_apply, idealTerm_def, rayClassCoeff_one_eq_one_of_idealClass J,
        Complex.cpow_neg, div_eq_mul_inv, one_mul]
  rw [LSeries_normCoeff K hsumK, htsum_class, ← e.tsum_eq,
    show (fun p ↦ (f.eval (e p).val.1 (e p).val.2 : ℂ) ^ (-s)) =
      fun p ↦ (1 : ℂ) * (Ideal.absNorm p.2.val.val : ℂ) ^ (-s) from
        funext fun ⟨u, J⟩ ↦ by rw [one_mul, ← he (u, J), Int.cast_natCast],
    ← tsum_mul_tsum_of_summable_norm (hasSum_fintype fun _ : (𝓞 K)ˣ ↦ ‖(1 : ℂ)‖).summable hJ_norm]
  simp [Nat.card_eq_fintype_card]

/-- **Partial zeta function as a normalized Epstein sum.** On `Re s > 1`, the partial zeta
function of the inverse ideal class `[I_f]⁻¹` equals `w(d)⁻¹ ∑_{(m, n) ≠ (0, 0)} f(m, n)^(-s)`. -/
theorem partialZeta_eq_inv_card_units_mul_tsum_eval (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) {s : ℂ} (hs : 1 < s.re) :
    let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
    let c := oneEquivClassGroup.symm (ClassGroup.mk K (formIdealUnits d hfund f hf hp))⁻¹
    partialZeta (Modulus.one K) c s =
      (Nat.card (𝓞 K)ˣ : ℂ)⁻¹ *
        ∑' v : {v : ℤ × ℤ // v ≠ 0}, (f.eval v.val.1 v.val.2 : ℂ) ^ (-s) := by
  intro K c
  rw [partialZeta_eq_LSeries_of_modulus_one c hs]
  exact LSeries_rayClassCoeff_eq_inv_card_units_mul_tsum_eval d hfund f hf hp ha hs

end WithFundamental

end Epstein

end TauCeti.LFunctions
