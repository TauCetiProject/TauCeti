/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.CharZero
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Diamond
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.DirectSum
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.AuxiliaryLevel
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.HeckeSum
import TauCeti.Analysis.Complex.FieldEmbedding
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Cusps
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.DefinedOver
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Hecke.Basic

/-!
# Hecke operators on arithmetic modular forms in characteristic zero

Let `K` be a field of characteristic zero and `N ≥ 1`. For every `n ≥ 1` this file defines the Hecke
operator `T_n` on the arithmetic modular forms of weight `k` on `Γ₁(N)` over `K`
(`TauCeti.arithmeticHecke`), and computes the canonical Tate expansion of `T_n f`:

`a_m(T_n f) = ∑ d ∣ gcd(m,n), d^{k-1} a_{mn/d²}(⟨d⟩ f)`,

the sum over the `d` prime to `N`. There is no condition relating `n` to `N`. If a prime `p` divides
`N`, then `T_p` is the operator usually written `U_p`.

For a prime `p` the operator `T_p` has the moduli-theoretic values

`(T_p f)(E, P) = p⁻¹ ∑ f(E / Φ, π(P))`

at the elliptic curves `E` over every separably closed field `L ⊇ K`, with a point `P` of exact
order `N` (`TauCeti.arithmeticHecke_apply_ofPoint`). Here `Φ` runs over the subgroups of `E(L)` of
order `p` which meet the multiples of `P` trivially, `E / Φ` is in Vélu's normalization
(`TauCeti.PointedWeierstrassCurve.heckeSum`), and a primitive `N`-th root of unity in `L` turns
points into markings `μ_N ↪ E[N]`. These values characterize `T_p f`
(`TauCeti.eq_arithmeticHecke_iff`).

The relations between the operators `T_n` and the diamond operators are in
`TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Hecke.Relations`.

## The construction

Over `ℂ` the arithmetic modular forms are the modular forms on `Γ₁(N)`, on which the Hecke ring of
`Γ₀(N)` acts (`HeckeRing.GL2.heckeRingHomModularForm`), and `T_n` is the action of its element
`HeckeRing.GL2.heckeTCompositeGamma0 N n`. By the formula for the coefficients of `T_n f` it
preserves the forms with rational expansions, which are the forms over `ℚ`. This gives `T_n` over
`ℚ`, and over every `K` by extension of scalars.

For the values of `T_p f`, by linearity `f` may be taken over `ℚ`, and `L` algebraically closed. The
pair `(E, P)` is defined over a countable algebraically closed subfield of `L`. This subfield embeds
into `ℂ`, where the values are known, and the Hecke sums commute with homomorphisms of fields.

## Main definitions

* `TauCeti.arithmeticHecke`: the Hecke operator `T_n` on arithmetic modular forms over `K`.

## Main results

* `TauCeti.arithmeticForms.extendScalars_arithmeticHecke`: `T_n` commutes with extension of the base field.
* `TauCeti.arithmeticFormsEquivModularForm_arithmeticHecke`,
  `TauCeti.analyticAvatar_arithmeticHecke`, `TauCeti.analyticAvatar_arithmeticHecke_cuspForm`: over
  `ℂ`, the operator `T_n` is the classical one.
* `TauCeti.coeff_canonicalTateExpansion_arithmeticHecke`,
  `TauCeti.coeff_canonicalTateExpansion_arithmeticHecke_prime`: the coefficients of the canonical
  Tate expansion of `T_n f`, and the special case of `T_p f`.
* `TauCeti.arithmeticHecke_mem_arithmeticCuspForms`: `T_n` preserves the cusp forms.
* `TauCeti.arithmeticHecke_apply_ofPoint_of_natCard_torsionBy`,
  `TauCeti.arithmeticHecke_apply_ofPoint`: the values of `T_p f` are the Hecke sums of `f`.
* `TauCeti.eq_arithmeticHecke_iff`: `T_p f` is the only arithmetic modular form with these values
  over a given algebraically closed field.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.11.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §2.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.2.
-/

public section

open UpperHalfPlane WeierstrassCurve CongruenceSubgroup ModularForm HeckeRing.GL2
open CategoryTheory AlgebraicGeometry TauCeti.GroupScheme TauCeti.MuMarkedWeierstrassCurve
open TauCeti.PointedWeierstrassCurve TauCeti.UpperHalfPlane TauCeti.weakArithmeticForms
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm MonoidalCategory TensorProduct LaurentSeries

namespace TauCeti

variable {K : Type} [Field K] [CharZero K] {N : ℕ} [NeZero N] {k : ℤ} {p : ℕ}

/-! ### The operator over `ℂ` and its rationality -/

/-- The classical operator `T_n`, transported to the arithmetic modular forms over `ℂ`. It is an
auxiliary construction, equal to `arithmeticHecke ℂ N k n`. -/
private noncomputable def complexHecke (n : ℕ) : Module.End ℂ (arithmeticForms ℂ N k) :=
  (arithmeticFormsEquivModularForm N k).symm.conj
    (heckeRingHomModularForm k (heckeTCompositeGamma0 N n))

private theorem arithmeticFormsEquivModularForm_complexHecke (n : ℕ) (f : arithmeticForms ℂ N k) :
    arithmeticFormsEquivModularForm N k (complexHecke n f) =
      heckeRingHomModularForm k (heckeTCompositeGamma0 N n)
        (arithmeticFormsEquivModularForm N k f) := by
  rw [complexHecke, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_symm]

/-- The coefficient of `X ^ m` in the canonical Tate expansion of `T_n f`, in terms of the
expansions of the forms `⟨d⟩ f`. -/
private noncomputable def heckeCoeff (n : ℕ) (m : ℤ) (f : arithmeticForms K N k) : K :=
  ∑ d ∈ (m.gcd n).divisors, if h : d.Coprime N then (d : K) ^ (k - 1) *
    (canonicalTateExpansion K N k (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
      (arithmeticDiamond K N k (ZMod.unitOfCoprime d h) f))).coeff (m * n / d ^ 2) else 0

/-- The canonical Tate expansion over `ℂ` in terms of the attached modular form. -/
private theorem coeff_canonicalTateExpansion_complex (f : arithmeticForms ℂ N k) (m : ℤ) :
    (canonicalTateExpansion ℂ N k
      (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f)).coeff m =
        if m < 0 then 0 else
          (qExpansion 1 (arithmeticFormsEquivModularForm N k f)).coeff m.natAbs := by
  rw [canonicalTateExpansion_complex_eq_qExpansion (f := Submodule.inclusion _ f)
    (coe_arithmeticFormsEquivModularForm_apply f).symm, PowerSeries.coeff_coe]

/-- The coefficients of `T_n f` over `ℂ`. -/
private theorem coeff_complexHecke {n : ℕ} (hn : n ≠ 0) (f : arithmeticForms ℂ N k) (m : ℤ) :
    (canonicalTateExpansion ℂ N k (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
      (complexHecke n f))).coeff m = heckeCoeff n m f := by
  simp only [heckeCoeff, coeff_canonicalTateExpansion_complex,
    arithmeticFormsEquivModularForm_complexHecke, arithmeticFormsEquivModularForm_arithmeticDiamond]
  obtain hm | hm := lt_or_ge m 0
  · rw [ite_eq_left hm]
    refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
    have hneg : m * n / d ^ 2 < 0 := Int.ediv_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hm (mod_cast Nat.pos_of_ne_zero hn))
      (mod_cast pow_pos (Nat.pos_of_mem_divisors hd) 2)
    simp [hneg]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [ite_eq_right hm.not_gt, Int.natAbs_natCast,
    qExpansion_coeff_heckeRingHomModularForm_heckeTCompositeGamma0 hn, Int.gcd_natCast_natCast]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hnonneg : ¬ (m * n / d ^ 2 : ℤ) < 0 := not_lt.mpr (by positivity)
  simp only [hnonneg, ↓reduceIte]
  split_ifs with h
  · rw [diamondOpNat_of_coprime k h]
    norm_cast
  · rw [diamondOpNat_of_not_coprime k h]
    simp [qExpansion_zero]

private theorem heckeCoeff_extendScalars (K' : Type) [Field K'] [CharZero K'] [Algebra K K']
    (n : ℕ) (m : ℤ) (f : arithmeticForms K N k) :
    heckeCoeff n m (arithmeticForms.extendScalars K' k f) =
      algebraMap K K' (heckeCoeff n m f) := by
  simp only [heckeCoeff, ← arithmeticForms.extendScalars_arithmeticDiamond,
    arithmeticForms.inclusion_extendScalars, canonicalTateExpansion_extendScalars,
    HahnSeries.coeff_mapRingHom, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp

private theorem heckeCoeff_add (n : ℕ) (m : ℤ) (f g : arithmeticForms K N k) :
    heckeCoeff n m (f + g) = heckeCoeff n m f + heckeCoeff n m g := by
  simp only [heckeCoeff, map_add, HahnSeries.coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

private theorem heckeCoeff_smul (n : ℕ) (m : ℤ) (a : K) (f : arithmeticForms K N k) :
    heckeCoeff n m (a • f) = a * heckeCoeff n m f := by
  simp only [heckeCoeff, map_smul, HahnSeries.coeff_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

/-- `T_n` over `ℂ` preserves the forms defined over `ℚ`, because their expansions are rational. -/
private theorem exists_extendScalars_eq_complexHecke (n : ℕ) (f : arithmeticForms ℚ N k) :
    ∃ g : arithmeticForms ℚ N k, arithmeticForms.extendScalars ℂ k g =
      complexHecke n (arithmeticForms.extendScalars ℂ k f) := by
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨f, (arithmeticFormsEquivModularForm N k).injective <| by
      rw [arithmeticFormsEquivModularForm_complexHecke, heckeTCompositeGamma0_zero, map_one,
        one_apply_eq_self]⟩
  exact (arithmeticForms.mem_range_extendScalars_iff_coeff
    (canonicalTateExpansion_injective ℚ) _).mpr fun m ↦
      ⟨heckeCoeff n m f, by
        rw [← heckeCoeff_extendScalars]
        exact (coeff_complexHecke hn _ m).symm⟩

/-- `T_n` on the arithmetic modular forms over `ℚ`. It is an auxiliary construction, equal to
`arithmeticHecke ℚ N k n`. -/
private noncomputable def ratHecke (n : ℕ) : Module.End ℚ (arithmeticForms ℚ N k) where
  toFun f := (exists_extendScalars_eq_complexHecke n f).choose
  map_add' f g := arithmeticForms.extendScalars_injective ℂ <|
    (exists_extendScalars_eq_complexHecke n (f + g)).choose_spec.trans <| by
      simp only [map_add, (exists_extendScalars_eq_complexHecke n _).choose_spec]
  map_smul' a f := arithmeticForms.extendScalars_injective ℂ <|
    (exists_extendScalars_eq_complexHecke n (a • f)).choose_spec.trans <| by
      simp only [LinearMap.map_smulₛₗ, RingHom.id_apply,
        (exists_extendScalars_eq_complexHecke n _).choose_spec]

private theorem extendScalars_ratHecke (n : ℕ) (f : arithmeticForms ℚ N k) :
    arithmeticForms.extendScalars ℂ k (ratHecke n f) =
      complexHecke n (arithmeticForms.extendScalars ℂ k f) :=
  (exists_extendScalars_eq_complexHecke n f).choose_spec

/-! ### The operator -/

variable (K N k) in
/-- **The Hecke operator `T_n` on arithmetic modular forms over a field `K` of characteristic
zero**: the extension of scalars to `K` of the operator over `ℚ` which becomes the classical `T_n`
over `ℂ`, the action of the Hecke-ring element `HeckeRing.GL2.heckeTCompositeGamma0 N n`. For
`n = 0` it is the identity, a junk value. For a prime `p` the form `T_p f` is the one with values
`p⁻¹ ∑ f(E / Φ, π(P))` over algebraically closed fields, see `TauCeti.arithmeticHecke_apply_ofPoint`
and `TauCeti.eq_arithmeticHecke_iff`. -/
noncomputable def arithmeticHecke (n : ℕ) : Module.End K (arithmeticForms K N k) :=
  (arithmeticForms.baseChangeEquiv K k).conj ((ratHecke n).baseChange K)

private theorem arithmeticHecke_extendScalars_rat (n : ℕ) (f : arithmeticForms ℚ N k) :
    arithmeticHecke K N k n (arithmeticForms.extendScalars K k f) =
      arithmeticForms.extendScalars K k (ratHecke n f) := by
  simp [arithmeticHecke, LinearEquiv.conj_apply]

/-- **The Hecke operators commute with extension of the base field.** -/
@[simp]
theorem arithmeticForms.extendScalars_arithmeticHecke (K' : Type) [Field K'] [CharZero K']
    [Algebra K K'] (n : ℕ) (f : arithmeticForms K N k) :
    extendScalars K' k (arithmeticHecke K N k n f) =
      arithmeticHecke K' N k n (extendScalars K' k f) := by
  induction f using arithmeticForms.extendScalars_induction (K' := K) (N := N) ℚ with
  | extendScalars f =>
    rw [arithmeticHecke_extendScalars_rat, extendScalars_extendScalars,
      extendScalars_extendScalars, arithmeticHecke_extendScalars_rat]
  | add f g hf hg => simp only [map_add, hf, hg]
  | smul a f hf => simp only [LinearMap.map_smulₛₗ, RingHom.id_apply, hf]

private theorem arithmeticHecke_complex (n : ℕ) (f : arithmeticForms ℂ N k) :
    arithmeticHecke ℂ N k n f = complexHecke n f := by
  induction f using arithmeticForms.extendScalars_induction (K' := ℂ) (N := N) ℚ with
  | extendScalars f => rw [arithmeticHecke_extendScalars_rat, extendScalars_ratHecke]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | smul a f hf => rw [map_smul, map_smul, hf]

/-- **Over `ℂ` the operators are the classical ones**: the identification of arithmetic modular
forms with modular forms commutes with the Hecke operators. -/
@[simp]
theorem arithmeticFormsEquivModularForm_arithmeticHecke (n : ℕ) (f : arithmeticForms ℂ N k) :
    arithmeticFormsEquivModularForm N k (arithmeticHecke ℂ N k n f) =
      heckeRingHomModularForm k (heckeTCompositeGamma0 N n)
        (arithmeticFormsEquivModularForm N k f) := by
  rw [arithmeticHecke_complex, arithmeticFormsEquivModularForm_complexHecke]

/-- Over `ℂ`, at a prime `p`, the operator `T_p` is the one of the double coset of `diag(1, p)`. -/
theorem arithmeticFormsEquivModularForm_arithmeticHecke_prime (hp : p.Prime)
    (f : arithmeticForms ℂ N k) :
    arithmeticFormsEquivModularForm N k (arithmeticHecke ℂ N k p f) =
      heckeTNat k p (_hn := ⟨hp.ne_zero⟩) (arithmeticFormsEquivModularForm N k f) := by
  rw [arithmeticFormsEquivModularForm_arithmeticHecke,
    heckeRingHomModularForm_heckeTCompositeGamma0_prime k hp]

/-- If the avatar of `f` is the modular form `F`, the avatar of `T_n f` is `T_n F`. -/
theorem analyticAvatar_arithmeticHecke (n : ℕ) (f : arithmeticForms ℂ N k)
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f.val = F) :
    analyticAvatar k (arithmeticHecke ℂ N k n f).val =
      heckeRingHomModularForm k (heckeTCompositeGamma0 N n) F := by
  rw [← coe_arithmeticFormsEquivModularForm_apply] at hF ⊢
  rw [arithmeticFormsEquivModularForm_arithmeticHecke, DFunLike.coe_injective hF]

/-- If the avatar of `f` is the cusp form `F`, the avatar of `T_n f` is `T_n F`. -/
theorem analyticAvatar_arithmeticHecke_cuspForm (n : ℕ) (f : arithmeticForms ℂ N k)
    {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f.val = F) :
    analyticAvatar k (arithmeticHecke ℂ N k n f).val =
      heckeRingHomCuspForm k (heckeTCompositeGamma0 N n) F := by
  have h := analyticAvatar_arithmeticHecke n f
    (F := (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) (by
      rw [ModularFormClass.coe_modularForm, hF])
  rwa [heckeRingHomModularForm_coe_cuspForm, ModularFormClass.coe_modularForm] at h

/-! ### Expansions and cusp forms -/

/-- **The canonical Tate expansion of `T_n f`** for `n ≠ 0`:
`a_m(T_n f) = ∑ d ∣ gcd(m,n), d^{k-1} a_{mn/d²}(⟨d⟩ f)`, the sum over the `d` prime to `N`. -/
theorem coeff_canonicalTateExpansion_arithmeticHecke {n : ℕ} (hn : n ≠ 0)
    (f : arithmeticForms K N k) (m : ℤ) :
    (canonicalTateExpansion K N k (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
      (arithmeticHecke K N k n f))).coeff m =
      ∑ d ∈ (m.gcd n).divisors, if h : d.Coprime N then (d : K) ^ (k - 1) *
        (canonicalTateExpansion K N k (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
          (arithmeticDiamond K N k (ZMod.unitOfCoprime d h) f))).coeff (m * n / d ^ 2) else 0 := by
  rw [← heckeCoeff]
  induction f using arithmeticForms.extendScalars_induction (K' := K) (N := N) ℚ with
  | extendScalars f =>
    rw [arithmeticHecke_extendScalars_rat, arithmeticForms.inclusion_extendScalars,
      heckeCoeff_extendScalars, canonicalTateExpansion_extendScalars, HahnSeries.coeff_mapRingHom]
    -- the identity over `ℚ` may be checked over `ℂ`
    refine congrArg _ ((algebraMap ℚ ℂ).injective ?_)
    rw [← heckeCoeff_extendScalars, ← coeff_complexHecke hn, ← extendScalars_ratHecke,
      arithmeticForms.inclusion_extendScalars, canonicalTateExpansion_extendScalars,
      HahnSeries.coeff_mapRingHom]
  | add f g hf hg => simp only [map_add, HahnSeries.coeff_add, heckeCoeff_add, hf, hg]
  | smul a f hf => simp only [map_smul, HahnSeries.coeff_smul, heckeCoeff_smul, smul_eq_mul, hf]

/-- **The canonical Tate expansion of `T_p f`** for a prime `p`:
`a_m(T_p f) = a_{mp}(f) + p^{k-1} a_{m/p}(⟨p⟩ f)`. The second term is present only if `p` divides
`m` and does not divide `N`. -/
theorem coeff_canonicalTateExpansion_arithmeticHecke_prime (hp : p.Prime)
    (f : arithmeticForms K N k) (m : ℤ) :
    (canonicalTateExpansion K N k (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
      (arithmeticHecke K N k p f))).coeff m =
      (canonicalTateExpansion K N k
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f)).coeff (m * p) +
      if h : p.Coprime N ∧ (p : ℤ) ∣ m then (p : K) ^ (k - 1) *
        (canonicalTateExpansion K N k (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
          (arithmeticDiamond K N k (ZMod.unitOfCoprime p h.1) f))).coeff (m / p)
      else 0 := by
  have h1 : ZMod.unitOfCoprime 1 (Nat.coprime_one_left N) = 1 := Units.ext (by simp)
  rw [coeff_canonicalTateExpansion_arithmeticHecke hp.ne_zero]
  by_cases hpm : (p : ℤ) ∣ m
  · have hdiv : m * p / p ^ 2 = m / p := by
      rw [pow_two, Int.mul_ediv_mul_of_pos_left _ _ (mod_cast hp.pos)]
    rw [Int.gcd_eq_natAbs_right hpm, Int.natAbs_natCast, hp.sum_divisors, add_comm]
    simp [h1, hdiv, hpm]
  · have hgcd : m.gcd p = 1 := (Int.gcd_comm _ _).trans <|
      Int.isCoprime_iff_gcd_eq_one.mp ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpm)
    simp [hgcd, h1, hpm]

private theorem arithmeticHecke_complex_mem_arithmeticCuspForms (n : ℕ)
    {f : arithmeticForms ℂ N k} (hf : f.val ∈ arithmeticCuspForms ℂ N k) :
    (arithmeticHecke ℂ N k n f).val ∈ arithmeticCuspForms ℂ N k := by
  have hf' := mem_arithmeticCuspForms.mp hf
  have hg := (mem_arithmeticForms.mp (arithmeticHecke ℂ N k n f).property).toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mp hf'
  exact mem_arithmeticCuspForms.mpr (hg.isArithmeticCuspForm_iff_exists_cuspForm.mpr
    ⟨_, (analyticAvatar_arithmeticHecke_cuspForm n f hF.symm).symm⟩)

/-- **The Hecke operators `T_n` preserve the arithmetic cusp forms.** -/
theorem arithmeticHecke_mem_arithmeticCuspForms (n : ℕ) {f : arithmeticForms K N k}
    (hf : f.val ∈ arithmeticCuspForms K N k) :
    (arithmeticHecke K N k n f).val ∈ arithmeticCuspForms K N k := by
  obtain ⟨f, rfl⟩ : f ∈ Set.range (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms) :=
    ⟨⟨f.val, hf⟩, Subtype.ext (by simp)⟩
  clear hf
  induction f using arithmeticCuspForms.extendScalars_induction (K' := K) (N := N) ℚ with
  | add f g hf hg => simpa only [map_add, Submodule.coe_add] using add_mem hf hg
  | smul a f hf => simpa only [map_smul, Submodule.coe_smul] using Submodule.smul_mem _ a hf
  | extendScalars f =>
    rw [arithmeticCuspForms.inclusion_extendScalars,
      ← arithmeticForms.extendScalars_arithmeticHecke]
    -- the condition at the cusps may be checked over `ℚ`, and then over `ℂ`
    have hg := (mem_arithmeticForms.mp (arithmeticHecke ℚ N k n (Submodule.inclusion
      arithmeticCuspForms_le_arithmeticForms f)).property).toIsWeakArithmeticForm
    rw [arithmeticForms.coe_extendScalars, mem_arithmeticCuspForms,
      hg.isArithmeticCuspForm_extendScalarsRule_iff,
      ← hg.isArithmeticCuspForm_extendScalarsRule_iff (K' := ℂ), ← mem_arithmeticCuspForms,
      ← arithmeticForms.coe_extendScalars, arithmeticForms.extendScalars_arithmeticHecke]
    refine arithmeticHecke_complex_mem_arithmeticCuspForms n ?_
    rw [arithmeticForms.coe_extendScalars, mem_arithmeticCuspForms]
    exact (mem_arithmeticCuspForms.mp f.property).extendScalars ℂ

/-! ### The values of the operator -/

/-- The Hecke sums over an algebraically closed field `L`, for a form over `ℚ`. -/
private theorem arithmeticHecke_rat_apply_ofPoint (hp : p.Prime) (f : arithmeticForms ℚ N k)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L]
    {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X} (hζ : IsPrimitiveSection ζ)
    (X : exactOrder L N) :
    (arithmeticHecke ℚ N k p f).val (.of ℚ L) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of ℚ L) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm
  have hg := (mem_arithmeticForms.mp (arithmeticHecke ℚ N k p f).property).toIsWeakArithmeticForm
  -- transfer between a countable algebraically closed field `E` and its extensions
  have transfer {E M : Type} [Field E] [DecidableEq E] [IsAlgClosed E] [CharZero E] [Field M]
      [CharZero M] [DecidableEq M] (φ : E →ₐ[ℚ] M)
      {ξ : 𝟙_ (Over (Spec (.of E))) ⟶ (mu (Spec (.of E)) N).X} (hξ : IsPrimitiveSection ξ)
      (Y : exactOrder E N) :
      (arithmeticHecke ℚ N k p f).val (.of ℚ M) (ofPoint (hξ.pullback (Spec.map
        (CommRingCat.ofHom (φ : E →+* M)))) (mapExactOrder (φ : E →+* M) Y)) =
          heckeSum p (fun Z ↦ f.val (.of ℚ M) (ofPoint (hξ.pullback (Spec.map
            (CommRingCat.ofHom (φ : E →+* M)))) Z)) (mapExactOrder (φ : E →+* M) Y) ↔
      (arithmeticHecke ℚ N k p f).val (.of ℚ E) (ofPoint hξ Y) =
        heckeSum p (fun Z ↦ f.val (.of ℚ E) (ofPoint hξ Z)) Y := by
    have hY := Y.val.curve.natCard_torsionBy (n := p) (mod_cast hp.ne_zero)
    rw [hg.apply_ofPoint_mapExactOrder hξ φ, hf.heckeSum_ofPoint_mapExactOrder hξ p φ Y
      (by simpa using hY)]
    exact φ.injective.eq_iff
  obtain ⟨E, _, _, X₀, rfl⟩ := exists_countable_isAlgClosed_mapExactOrder_eq X
  obtain ⟨ξ₀, hξ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E N
  have hξ := hξ₀.isPrimitiveSection
  let i : E →ₐ[ℚ] L := E.subtype.toRatAlgHom
  obtain ⟨d, hd⟩ := exists_ofPoint_eq_ofPoint_units_smul
    (hξ.pullback (Spec.map (CommRingCat.ofHom (i : E →+* L)))) hζ
  obtain ⟨j, -⟩ : ∃ j : E →ₐ[ℚ] ℂ, Function.Injective j :=
    Complex.exists_algHom_injective (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
  simp only [hd]
  rw [← heckeSum_units_smul p (fun Y ↦ f.val (.of ℚ L) (ofPoint _ Y)) d, ← mapExactOrder_units_smul]
  refine (transfer i hξ (d • X₀)).mpr ((transfer j hξ (d • X₀)).mp ?_)
  have h := (arithmeticFormsEquivModularForm_eq_heckeTNat_iff (.inl hp)).mp
    (arithmeticFormsEquivModularForm_arithmeticHecke_prime hp (arithmeticForms.extendScalars ℂ k f))
    (hξ.pullback (Spec.map (CommRingCat.ofHom (j : E →+* ℂ))))
    (mapExactOrder (j : E →+* ℂ) (d • X₀))
  simpa only [← arithmeticForms.extendScalars_arithmeticHecke, arithmeticForms.coe_extendScalars,
    hf.extendScalarsRule_of, hg.extendScalarsRule_of] using h

/-- The Hecke sums over an algebraically closed field `L`. -/
private theorem arithmeticHecke_apply_ofPoint_of_isAlgClosed (hp : p.Prime)
    (f : arithmeticForms K N k) {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
    {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X} (hζ : IsPrimitiveSection ζ)
    (X : exactOrder L N) :
    (arithmeticHecke K N k p f).val (.of K L) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of K L) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  induction f using arithmeticForms.extendScalars_induction (K' := K) (N := N) ℚ with
  | extendScalars f =>
    have hf := (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm
    have hg := (mem_arithmeticForms.mp (arithmeticHecke ℚ N k p f).property).toIsWeakArithmeticForm
    simp only [← arithmeticForms.extendScalars_arithmeticHecke, arithmeticForms.coe_extendScalars,
      hf.extendScalarsRule_of, hg.extendScalarsRule_of]
    exact arithmeticHecke_rat_apply_ofPoint hp f hζ X
  | add f g hf hg =>
    rw [map_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply, hf, hg, ← Pi.add_apply, ← map_add]
    -- the values of `f + g` are the sums of the values, by definition
    rfl
  | smul a f hf =>
    rw [map_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hf]
    -- `a` acts on `L` through its image, and the Hecke sum is linear over `L`
    refine (Algebra.smul_def a _).trans ?_
    rw [← smul_eq_mul, ← Pi.smul_apply, ← map_smul]
    exact congrArg (heckeSum p · X) (funext fun Y ↦ (Algebra.smul_def a _).symm)

/-- **The values of `T_p f` are the Hecke sums** `p⁻¹ ∑ f(E / Φ, π(P))` over every field `L ⊇ K`
over which all `p²` points of `E` of order dividing `p` are defined, for every primitive root of
unity used to turn points into markings. -/
theorem arithmeticHecke_apply_ofPoint_of_natCard_torsionBy (hp : p.Prime)
    (f : arithmeticForms K N k) {L : Type} [Field L] [Algebra K L] [DecidableEq L]
    {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X} (hζ : IsPrimitiveSection ζ)
    (X : exactOrder L N)
    (hX : Nat.card (AddSubgroup.torsionBy X.val.curve.toAffine.Point (p : ℤ)) = p ^ 2) :
    (arithmeticHecke K N k p f).val (.of K L) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of K L) (ofPoint hζ Y)) X := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm
  have hg := (mem_arithmeticForms.mp (arithmeticHecke K N k p f).property).toIsWeakArithmeticForm
  let i : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L _
  exact i.injective <| (hg.apply_ofPoint_mapExactOrder hζ i X).symm.trans <|
    (arithmeticHecke_apply_ofPoint_of_isAlgClosed hp f _ _).trans
      (hf.heckeSum_ofPoint_mapExactOrder hζ p i X hX)

/-- **The values of `T_p f` over a separably closed field** `L ⊇ K` are the Hecke sums
`p⁻¹ ∑ f(E / Φ, π(P))`, for every primitive root of unity used to turn points into markings. -/
@[simp]
theorem arithmeticHecke_apply_ofPoint (hp : p.Prime) (f : arithmeticForms K N k) {L : Type}
    [Field L] [Algebra K L] [IsSepClosed L] [DecidableEq L]
    {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X} (hζ : IsPrimitiveSection ζ)
    (X : exactOrder L N) :
    (arithmeticHecke K N k p f).val (.of K L) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of K L) (ofPoint hζ Y)) X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact arithmeticHecke_apply_ofPoint_of_natCard_torsionBy hp f hζ X
    (by simpa using X.val.curve.natCard_torsionBy (n := p) (mod_cast hp.ne_zero))

/-- **Characterization of `T_p f` by its values**: let `L ⊇ K` be algebraically closed, with a
primitive root of unity used to turn points into markings. An arithmetic modular form `g` over `K`
is `T_p f` exactly when its values over `L` are the Hecke sums `p⁻¹ ∑ f(E / Φ, π(P))`. -/
theorem eq_arithmeticHecke_iff (hp : p.Prime) {f g : arithmeticForms K N k} {L : Type} [Field L]
    [Algebra K L] [IsAlgClosed L] [DecidableEq L]
    {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X} (hζ : IsPrimitiveSection ζ) :
    g = arithmeticHecke K N k p f ↔
      ∀ X : exactOrder L N, g.val (.of K L) (ofPoint hζ X) =
        heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of K L) (ofPoint hζ Y)) X := by
  refine ⟨fun h X ↦ h ▸ arithmeticHecke_apply_ofPoint hp f hζ X, fun h ↦ Subtype.ext ?_⟩
  exact (mem_arithmeticForms.mp g.property).toIsWeakArithmeticForm.eq_of_forall_ofPoint_eq hζ
    (mem_arithmeticForms.mp (arithmeticHecke K N k p f).property).toIsWeakArithmeticForm
      fun X ↦ (h X).trans (arithmeticHecke_apply_ofPoint hp f hζ X).symm

end TauCeti

end
