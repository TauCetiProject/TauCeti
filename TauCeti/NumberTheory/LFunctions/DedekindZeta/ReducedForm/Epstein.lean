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
import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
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

/-- Helper: a fractional ideal `J ≤ 1` pulled back to `𝓞 K` coerces back to `J`. -/
private theorem coeIdeal_comap_eq {K : Type*} [Field K]
    {J : FractionalIdeal (𝓞 K)⁰ K} (hJ1 : J ≤ 1) :
    (((FractionalIdeal.coeToSubmodule J).comap (Algebra.linearMap (𝓞 K) K) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) = J := by
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule,
    Submodule.map_comap_eq_of_le]
  intro x hx
  exact (FractionalIdeal.mem_one_iff _).mp (hJ1 hx)

end Helpers

section Epstein

variable (d : ℕ) [NeZero d]

private local instance : IsTotallyComplex (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.mpr (by simpa using NeZero.pos d)

/-- **Normalized form evaluation for the conjugate ideal `a ℤ + ((b + √(-d))/2) ℤ`.** -/
theorem norm_conjFormIdeal_gen_div_absNorm (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (ha : 0 < f.a) (m n : ℤ) :
    QuadraticAlgebra.norm (m • (f.a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) +
        n • (⟨(f.b : ℚ) / 2, 1 / 2⟩ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) / (f.a : ℚ) =
      (f.eval m n : ℚ) := by
  have hgen : (⟨(f.b : ℚ) / 2, 1 / 2⟩ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) =
      f.reflected.idealGenerator (-d : ℤ) := by
    ext <;> simp [BinaryQuadraticForm.idealGenerator_re, BinaryQuadraticForm.idealGenerator_im]
  have hnorm : QuadraticAlgebra.norm (m • (f.a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) +
      n • f.reflected.idealGenerator (-d : ℤ)) = (f.a : ℚ) * (f.eval m n : ℚ) := by
    simpa [BinaryQuadraticForm.reflected_a, BinaryQuadraticForm.eval_reflected] using
      BinaryQuadraticForm.norm_idealGenerators f.reflected (-d : ℤ)
        (f.discrim_reflected.trans hf) m n
  have haQ : (f.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hgen, hnorm, mul_div_cancel_left₀ _ haQ]

/-- The element `m a - n ((-b + √(-d))/2)` of `ℚ(√(-d))`. -/
private def formVec (f : BinaryQuadraticForm ℤ) (v : ℤ × ℤ) :
    QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0 :=
  v.1 • (f.a : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) + (-v.2) • f.idealGenerator (-d : ℤ)

private theorem formVec_injective (f : BinaryQuadraticForm ℤ) (ha : f.a ≠ 0) :
    Function.Injective (formVec d f) := by
  intro v w h
  have hpair := (BinaryQuadraticForm.linearIndependent_idealGenerators f (-d : ℤ) ha).eq_of_pair h
  exact Prod.ext hpair.1 (neg_injective hpair.2)

private theorem norm_formVec_nonneg (f : BinaryQuadraticForm ℤ) (v : ℤ × ℤ) :
    0 ≤ QuadraticAlgebra.norm (formVec d f v) := by
  rw [QuadraticAlgebra.norm_def]
  have _hd : (0 : ℚ) < (d : ℚ) := by exact_mod_cast NeZero.pos d
  have hcast : ((-d : ℤ) : ℚ) = -(d : ℚ) := by push_cast; rfl
  nlinarith [sq_nonneg (formVec d f v).re, sq_nonneg (formVec d f v).im, hcast]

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
  exact (FractionalIdeal.mem_one_iff _).mpr
    ⟨⟨r, (QuadraticOrder.numberFieldOrder (-d : ℤ)
      hfund.emod_four_eq_zero_or_one).le_ringOfIntegers hr⟩, rfl⟩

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
  rw [Ideal.absNorm_eq_natCard, show Nat.card (𝓞 K ⧸ I) =
      (J.restrictScalars ℤ).toAddSubgroup.relIndex O.toSubmodule.toAddSubgroup by
    rw [AddSubgroup.relIndex, hsub]
    have hidx : (I.toAddSubgroup.map e.toAddMonoidHom).index = I.toAddSubgroup.index :=
      AddSubgroup.index_map_equiv (H := I.toAddSubgroup) e
    rw [hidx, AddSubgroup.index]; rfl]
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

/-- Identification of `ℤ × ℤ` with the mixed-space lattice of `I_f` via `formVec`. -/
private noncomputable def formVecEquivIdealLattice (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) :
    (ℤ × ℤ) ≃ mixedEmbedding.idealLattice (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)
      (formIdealUnits d hfund f hf hp) :=
  let g : (ℤ × ℤ) → (formIdealUnits d hfund f hf hp :
      Submodule (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))
        (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) := fun v ↦
    ⟨formVec d f v, FractionalIdeal.mem_coeToSubmodule.mpr
      (formVec_mem_formIdealUnits d hfund f hf hp v)⟩
  have hg : Function.Bijective g :=
    ⟨fun _ _ h ↦ formVec_injective d f ha.ne' (congrArg Subtype.val h),
     fun ⟨_, hx⟩ ↦
       let ⟨v, hv⟩ := exists_formVec_eq d hfund f hf hp (FractionalIdeal.mem_coeToSubmodule.mp hx)
       ⟨v, Subtype.ext hv⟩⟩
  (Equiv.ofBijective g hg).trans
    (mixedEmbedding.idealLatticeEquiv (formIdealUnits d hfund f hf hp))

private theorem mixedEmbedding_norm_formVecEquivIdealLattice (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) (v : ℤ × ℤ) :
    mixedEmbedding.norm (formVecEquivIdealLattice d hfund f hf hp ha v :
      mixedEmbedding.mixedSpace (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) =
      (f.a : ℝ) * (f.eval v.1 v.2 : ℝ) := by
  have hnorm : QuadraticAlgebra.norm (formVec d f v) = (f.a : ℚ) * (f.eval v.1 v.2 : ℚ) := by
    simpa [formVec] using BinaryQuadraticForm.norm_idealGenerators f (-d : ℤ) hf v.1 (-v.2)
  change mixedEmbedding.norm
      (mixedEmbedding.idealLatticeEquiv (formIdealUnits d hfund f hf hp)
        ⟨formVec d f v, FractionalIdeal.mem_coeToSubmodule.mpr
          (formVec_mem_formIdealUnits d hfund f hf hp v)⟩ :
        mixedEmbedding.mixedSpace (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) =
      (f.a : ℝ) * (f.eval v.1 v.2 : ℝ)
  rw [mixedEmbedding.coe_idealLatticeEquiv, mixedEmbedding.norm_eq_norm,
    Algebra.norm_quadraticAlgebra_apply]
  dsimp only
  rw [abs_of_nonneg (norm_formVec_nonneg d f v), hnorm]
  push_cast; rfl

/-- Fundamental-cone lattice sum reindexed along `formVecEquivIdealLattice`. -/
private theorem hasSum_eval_cpow_neg (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) {s : ℂ} (hs : 1 < s.re) :
    let K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
    let I := formIdealUnits d hfund f hf hp
    HasSum (fun v : {v : ℤ × ℤ // v ≠ 0} ↦ (f.eval v.val.1 v.val.2 : ℂ) ^ (-s))
      ((Nat.card (𝓞 K)ˣ : ℂ) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹},
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  intro K I
  let Φ := formVecEquivIdealLattice d hfund f hf hp ha
  have hΦ0 : Φ 0 = 0 := Subtype.ext (by
    simp only [Φ, formVecEquivIdealLattice, Equiv.trans_apply, Equiv.ofBijective_apply,
      mixedEmbedding.coe_idealLatticeEquiv, formVec, Prod.fst_zero, Prod.snd_zero, neg_zero,
      zero_smul, add_zero, map_zero, Submodule.coe_zero])
  have hcone (v : ℤ × ℤ) :
      v ∈ ({0}ᶜ : Set (ℤ × ℤ)) ↔
        (Φ v : mixedEmbedding.mixedSpace K) ∈ mixedEmbedding.fundamentalCone K := by
    rw [mixedEmbedding.fundamentalCone.mem_iff_norm_ne_zero_of_rank_eq_zero
        (Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two K
          (QuadraticAlgebra.finrank_eq_two _ _)),
      Ne, mixedEmbedding.norm_coe_idealLattice_eq_zero_iff, Set.mem_compl_singleton_iff,
      ← hΦ0, Φ.injective.eq_iff]
  have hN : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) = (f.a : ℚ) := by
    rw [← coeIdeal_formIdeal d hfund f hf hp, FractionalIdeal.coeIdeal_absNorm,
      absNorm_formIdeal, ← Int.cast_natCast, Int.natAbs_of_nonneg ha.le]
  have hw : NumberField.Units.torsionOrder K = Nat.card (𝓞 K)ˣ := by
    rw [NumberField.Units.torsionOrder,
      TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex
        (QuadraticAlgebra.finrank_eq_two _ _),
      Subgroup.card_top]
  have h0 := (Equiv.subtypeEquiv Φ hcone).hasSum_iff.mpr
    ((hasSum_norm_cpow_idealLattice_fundamentalCone I hs).mul_left ((f.a : ℂ) ^ s))
  have ha0 : (f.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have has0 : (f.a : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, ha0]
  have hval : (f.a : ℂ) ^ s * ((NumberField.Units.torsionOrder K : ℂ) *
      ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ (-s) *
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹},
        (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      (Nat.card (𝓞 K)ˣ : ℂ) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K I)⁻¹},
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    rw [hw, hN, Rat.cast_intCast, Complex.cpow_neg]
    field_simp
  rw [hval] at h0
  refine h0.congr_fun fun v ↦ ?_
  simp only [Function.comp_apply, Equiv.subtypeEquiv_apply]
  rw [mixedEmbedding_norm_formVecEquivIdealLattice d hfund f hf hp ha v.val,
    Complex.ofReal_mul, Complex.ofReal_mul_cpow (by exact_mod_cast ha.le),
    Complex.ofReal_intCast, Complex.ofReal_intCast,
    ← mul_assoc, ← Complex.cpow_add _ _ ha0, add_neg_cancel, Complex.cpow_zero, one_mul]

/-- For a primitive positive definite form `f` of negative fundamental discriminant `-d` and
`Re s > 1`, the Epstein series `∑_{(m,n)≠(0,0)} f(m,n)^(-s)` converges absolutely. -/
theorem summable_norm_eval_cpow_neg (f : BinaryQuadraticForm ℤ)
    (hf : f.discrim = -d) (hp : f.IsPrimitive) (ha : 0 < f.a) {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : {v : ℤ × ℤ // v ≠ 0} ↦ ‖(f.eval v.val.1 v.val.2 : ℂ) ^ (-s)‖ := by
  have hre : Summable fun v : {v : ℤ × ℤ // v ≠ 0} ↦
      ((f.eval v.val.1 v.val.2 : ℂ) ^ (-(s.re : ℂ))).re :=
    Complex.reCLM.summable
      (hasSum_eval_cpow_neg d hfund f hf hp ha (s := (s.re : ℂ)) (by simpa using hs)).summable
  refine hre.congr fun v ↦ ?_
  have hpos_norm : 0 < QuadraticAlgebra.norm (formVec d f v.val) := by
    refine lt_of_le_of_ne (norm_formVec_nonneg d f v.val) (Ne.symm ?_)
    have hv0 : formVec d f v.val ≠ 0 := by
      intro h0
      exact v.property (formVec_injective d f ha.ne'
        (by rw [h0, formVec, Prod.fst_zero, Prod.snd_zero, neg_zero, zero_smul, zero_smul,
              add_zero]))
    exact mt (fun h ↦ by
      rw [← Algebra.norm_quadraticAlgebra_apply, Algebra.norm_eq_zero_iff] at h; exact h) hv0
  have hev_pos : (0 : ℝ) < (f.eval v.val.1 v.val.2 : ℝ) := by
    have hnorm : QuadraticAlgebra.norm (formVec d f v.val) = (f.a : ℚ) * (f.eval v.val.1 v.val.2 : ℚ) := by
      simpa [formVec] using BinaryQuadraticForm.norm_idealGenerators f (-d : ℤ) hf v.val.1 (-v.val.2)
    have hq : 0 < (f.eval v.val.1 v.val.2 : ℚ) :=
      pos_of_mul_pos_right (hnorm ▸ hpos_norm) (by exact_mod_cast ha.le)
    exact_mod_cast hq
  rw [show (f.eval v.val.1 v.val.2 : ℂ) = ((f.eval v.val.1 v.val.2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hev_pos, Complex.neg_re,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow hev_pos.le, Complex.ofReal_re]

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
  have : Finite (𝓞 K)ˣ :=
    TauCeti.NumberField.Units.finite_units_of_isTotallyComplex (QuadraticAlgebra.finrank_eq_two _ _)
  have hw0 : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [LSeries_rayClassCoeff_one_eq_tsum_oneEquivClassGroup c hs, MulEquiv.apply_symm_apply,
    (hasSum_eval_cpow_neg d hfund f hf hp ha hs).tsum_eq, inv_mul_cancel_left₀ hw0]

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
