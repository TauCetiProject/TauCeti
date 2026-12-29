/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.CharZero
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Diamond
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.HeckeSum
import TauCeti.Analysis.Complex.FieldEmbedding
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Cusps
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Hecke.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Diamond
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-!
# Hecke operators on arithmetic modular forms in characteristic zero

Let `K` be a field of characteristic zero and `N ≥ 1`. For a prime `p` this file defines the Hecke
operator `T_p` on the arithmetic modular forms of weight `k` on `Γ₁(N)` over `K`
(`TauCeti.arithmeticHecke`), and shows that it has the moduli-theoretic values

`(T_p f)(E, P) = p⁻¹ ∑ f(E / Φ, π(P))`

at the elliptic curves `E` over every separably closed field `L ⊇ K`, with a point `P` of exact
order `N` (`TauCeti.arithmeticHecke_apply_ofPoint`). Here `Φ` runs over the subgroups of `E(L)` of
order `p` which meet the multiples of `P` trivially, `E / Φ` is in Vélu's normalization
(`TauCeti.PointedWeierstrassCurve.heckeSum`), and a primitive `N`-th root of unity in `L` turns
points into markings `μ_N ↪ E[N]`. These values characterize `T_p f`
(`TauCeti.eq_arithmeticHecke_iff`). The prime `p` may divide `N`; then `T_p` is the operator usually
written `U_p`.

## The construction

Over `ℂ` the arithmetic modular forms are the modular forms on `Γ₁(N)`, and `T_p` is the classical
operator. By the formula for the coefficients of `T_p f` it preserves the forms with rational
expansions, which are the forms over `ℚ`. This gives `T_p` over `ℚ`, and over every `K` by extension
of scalars.

For the values, by linearity `f` may be taken over `ℚ`, and `L` algebraically closed. The pair
`(E, P)` is defined over a countable algebraically closed subfield of `L`. This subfield embeds into
`ℂ`, where the values are known, and the Hecke sums commute with homomorphisms of fields.

## Main definitions

* `TauCeti.arithmeticHecke`: the Hecke operator `T_p` on arithmetic modular forms over `K`.

## Main results

* `TauCeti.arithmeticHecke_extendScalars`: `T_p` commutes with extension of the base field.
* `TauCeti.arithmeticFormsEquivModularForm_arithmeticHecke`,
  `TauCeti.analyticAvatar_arithmeticHecke`, `TauCeti.analyticAvatar_arithmeticHecke_cuspForm`: over
  `ℂ`, the operator `T_p` is the classical one.
* `TauCeti.coeff_canonicalTateExpansion_arithmeticHecke`: the coefficients of the canonical Tate
  expansion of `T_p f`.
* `TauCeti.arithmeticHecke_mem_arithmeticCuspForms`: `T_p` preserves the cusp forms.
* `TauCeti.arithmeticHecke_apply_ofPoint_of_natCard_torsionBy`,
  `TauCeti.arithmeticHecke_apply_ofPoint`: the values of `T_p f` are the Hecke sums of `f`.
* `TauCeti.eq_arithmeticHecke_iff`, `TauCeti.eq_arithmeticHecke_complex_iff`: `T_p f` is the only
  arithmetic modular form with these values.
* `TauCeti.inclusion_arithmeticHecke_eq_weakArithmeticDiamond`: `T_p` commutes with the diamond
  operators.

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

/-- The classical operator `T_p`, transported to the arithmetic modular forms over `ℂ`. It is an
auxiliary construction, equal to `arithmeticHecke ℂ N k hp`. -/
private noncomputable def complexHecke (hp : p.Prime) : Module.End ℂ (arithmeticForms ℂ N k) :=
  (arithmeticFormsEquivModularForm N k).symm.conj (heckeTNat k p (_hn := ⟨hp.ne_zero⟩))

private theorem arithmeticFormsEquivModularForm_complexHecke (hp : p.Prime)
    (f : arithmeticForms ℂ N k) :
    arithmeticFormsEquivModularForm N k (complexHecke hp f) =
      heckeTNat k p (_hn := ⟨hp.ne_zero⟩) (arithmeticFormsEquivModularForm N k f) := by
  rw [complexHecke, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_symm]

/-- The coefficients of the canonical Tate expansion of a weak form over `ℂ` with avatar `F` are the
coefficients of the `q`-expansion of `F`. -/
private theorem coeff_canonicalTateExpansion_complex {f : weakArithmeticForms ℂ N k}
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f.val = F) (n : ℤ) :
    (canonicalTateExpansion ℂ N k f).coeff n =
      if n < 0 then 0 else (qExpansion 1 F).coeff n.natAbs := by
  rw [canonicalTateExpansion_complex, hF, laurentQExpansion_of_analyticAt
    (ModularFormClass.analyticAt_cuspFunction_zero F one_pos (one_mem_strictPeriods_Gamma1_map N)),
    PowerSeries.coeff_coe]

/-- The coefficient of `X ^ n` in the canonical Tate expansion of `T_p f`, in terms of the
expansions of `f` and `⟨p⟩ f`. -/
private noncomputable def heckeCoeff (p : ℕ) (n : ℤ) (f : weakArithmeticForms K N k) : K :=
  (canonicalTateExpansion K N k f).coeff (p * n) +
    if h : p.Coprime N ∧ (p : ℤ) ∣ n then (p : K) ^ (k - 1) *
      (canonicalTateExpansion K N k
        (weakArithmeticDiamond K N k (ZMod.unitOfCoprime p h.1) f)).coeff (n / p) else 0

/-- The coefficients of `T_p f` over `ℂ`. -/
private theorem coeff_complexHecke (hp : p.Prime) (f : arithmeticForms ℂ N k) (n : ℤ) :
    (canonicalTateExpansion ℂ N k (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
      (complexHecke hp f))).coeff n =
        heckeCoeff p n (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (0 : ℤ) < p := mod_cast hp.pos
  have hf := (coe_arithmeticFormsEquivModularForm_apply f).symm
  have hT := (coe_arithmeticFormsEquivModularForm_apply (complexHecke hp f)).symm
  rw [arithmeticFormsEquivModularForm_complexHecke] at hT
  rw [heckeCoeff, coeff_canonicalTateExpansion_complex (f := Submodule.inclusion _ f) hf,
    coeff_canonicalTateExpansion_complex (f := Submodule.inclusion _ (complexHecke hp f)) hT]
  have hd (h : p.Coprime N) (l : ℤ) :
      (canonicalTateExpansion ℂ N k (weakArithmeticDiamond ℂ N k (ZMod.unitOfCoprime p h)
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f))).coeff l =
          if l < 0 then 0 else (qExpansion 1 (diamondOpNat k p
            (arithmeticFormsEquivModularForm N k f))).coeff l.natAbs := by
    rw [diamondOpNat_of_coprime k h]
    exact coeff_canonicalTateExpansion_complex (analyticAvatar_weakArithmeticDiamond _ _ hf) l
  simp only [hd]
  obtain hn | hn := lt_or_ge n 0
  · rw [ite_eq_left hn, ite_eq_left (mul_neg_of_pos_of_neg hp0 hn), zero_add]
    split_ifs with h h' <;> try rfl
    · rw [mul_zero]
    · exact absurd (Int.ediv_lt_of_lt_mul hp0 (by simpa using hn)) h'
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [ite_eq_right hn.not_gt, ite_eq_right (mul_nonneg hp0.le hn).not_gt, heckeTNat_def,
    Int.natAbs_natCast,
    qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime k hp]
  congr 1
  by_cases hpN : p.Coprime N
  · by_cases hm : p ∣ m
    · rw [ite_eq_left hm, dite_eq_left ⟨hpN, mod_cast hm⟩,
        ite_eq_right (Int.ediv_nonneg hn hp0.le).not_gt]
      norm_cast
    · rw [ite_eq_right hm, dite_eq_right fun h ↦ hm (Int.natCast_dvd_natCast.mp h.2)]
  · rw [diamondOpNat_of_not_coprime k hpN, dite_eq_right fun h ↦ hpN h.1]
    simp [qExpansion_zero]

omit [CharZero K] in
/-- Extension of scalars commutes with the diamond operators on weak forms. -/
private theorem extendScalars_weakArithmeticDiamond (K' : Type) [Field K'] [Algebra K K']
    (d : (ZMod N)ˣ) (f : weakArithmeticForms K N k) :
    weakArithmeticForms.extendScalars K' k (weakArithmeticDiamond K N k d f) =
      weakArithmeticDiamond K' N k d (weakArithmeticForms.extendScalars K' k f) := by
  ext A X
  simp

/-- The two maps of extension of scalars agree on arithmetic modular forms. -/
private theorem inclusion_extendScalars (K' : Type) [Field K'] [CharZero K'] [Algebra K K']
    (f : arithmeticForms K N k) :
    Submodule.inclusion arithmeticForms_le_weakArithmeticForms
        (arithmeticForms.extendScalars K' k f) =
      weakArithmeticForms.extendScalars K' k
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f) :=
  Subtype.ext (by simp)

private theorem heckeCoeff_extendScalars (K' : Type) [Field K'] [CharZero K'] [Algebra K K']
    (n : ℤ) (f : weakArithmeticForms K N k) :
    heckeCoeff p n (weakArithmeticForms.extendScalars K' k f) =
      algebraMap K K' (heckeCoeff p n f) := by
  simp only [heckeCoeff, ← extendScalars_weakArithmeticDiamond,
    canonicalTateExpansion_extendScalars, HahnSeries.coeff_mapRingHom]
  split_ifs <;> simp

private theorem heckeCoeff_add (n : ℤ) (f g : weakArithmeticForms K N k) :
    heckeCoeff p n (f + g) = heckeCoeff p n f + heckeCoeff p n g := by
  simp only [heckeCoeff, map_add, HahnSeries.coeff_add]
  split_ifs <;> ring

private theorem heckeCoeff_smul (n : ℤ) (a : K) (f : weakArithmeticForms K N k) :
    heckeCoeff p n (a • f) = a * heckeCoeff p n f := by
  simp only [heckeCoeff, map_smul, HahnSeries.coeff_smul, smul_eq_mul]
  split_ifs <;> ring

/-- `T_p` over `ℂ` preserves the forms defined over `ℚ`, because their expansions are rational. -/
private theorem exists_extendScalars_eq_complexHecke (hp : p.Prime) (f : arithmeticForms ℚ N k) :
    ∃ g : arithmeticForms ℚ N k, arithmeticForms.extendScalars ℂ k g =
      complexHecke hp (arithmeticForms.extendScalars ℂ k f) :=
  (arithmeticForms.mem_range_extendScalars_iff_coeff
    (canonicalTateExpansion_injective ℚ) _).mpr fun n ↦
      ⟨heckeCoeff p n (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f), by
        rw [← heckeCoeff_extendScalars, ← inclusion_extendScalars]
        exact (coeff_complexHecke hp _ n).symm⟩

/-- `T_p` on the arithmetic modular forms over `ℚ`. It is an auxiliary construction, equal to
`arithmeticHecke ℚ N k hp`. -/
private noncomputable def ratHecke (hp : p.Prime) : Module.End ℚ (arithmeticForms ℚ N k) where
  toFun f := (exists_extendScalars_eq_complexHecke hp f).choose
  map_add' f g := arithmeticForms.extendScalars_injective ℂ <|
    (exists_extendScalars_eq_complexHecke hp (f + g)).choose_spec.trans <| by
      simp only [map_add, (exists_extendScalars_eq_complexHecke hp _).choose_spec]
  map_smul' a f := arithmeticForms.extendScalars_injective ℂ <|
    (exists_extendScalars_eq_complexHecke hp (a • f)).choose_spec.trans <| by
      simp only [LinearMap.map_smulₛₗ, RingHom.id_apply,
        (exists_extendScalars_eq_complexHecke hp _).choose_spec]

private theorem extendScalars_ratHecke (hp : p.Prime) (f : arithmeticForms ℚ N k) :
    arithmeticForms.extendScalars ℂ k (ratHecke hp f) =
      complexHecke hp (arithmeticForms.extendScalars ℂ k f) :=
  (exists_extendScalars_eq_complexHecke hp f).choose_spec

/-! ### The operator -/

variable (K N k) in
/-- **The Hecke operator `T_p` on arithmetic modular forms over a field `K` of characteristic
zero**, for a prime `p`: the extension of scalars to `K` of the operator over `ℚ` which becomes the
classical operator `HeckeRing.GL2.heckeTNat` over `ℂ`. The form `T_p f` is the one with values
`p⁻¹ ∑ f(E / Φ, π(P))` over algebraically closed fields, see `TauCeti.arithmeticHecke_apply_ofPoint`
and `TauCeti.eq_arithmeticHecke_iff`. -/
noncomputable def arithmeticHecke (hp : p.Prime) : Module.End K (arithmeticForms K N k) :=
  (arithmeticForms.baseChangeEquiv K k).conj ((ratHecke hp).baseChange K)

private theorem arithmeticHecke_extendScalars_rat (hp : p.Prime) (f : arithmeticForms ℚ N k) :
    arithmeticHecke K N k hp (arithmeticForms.extendScalars K k f) =
      arithmeticForms.extendScalars K k (ratHecke hp f) := by
  simp [arithmeticHecke, LinearEquiv.conj_apply]

/-- To prove a statement about the forms over `K` which is compatible with linear combinations, it
suffices to consider the forms which come from `ℚ`. -/
private theorem arithmeticForms_induction {P : arithmeticForms K N k → Prop}
    (h : ∀ f : arithmeticForms ℚ N k, P (arithmeticForms.extendScalars K k f))
    (hadd : ∀ f g, P f → P g → P (f + g)) (hsmul : ∀ (a : K) f, P f → P (a • f))
    (f : arithmeticForms K N k) : P f := by
  obtain ⟨t, rfl⟩ := (arithmeticForms.baseChangeEquiv (K := ℚ) K k).surjective f
  induction t with
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | tmul a f => rw [arithmeticForms.baseChangeEquiv_tmul]; exact hsmul _ _ (h f)

/-- **The Hecke operator commutes with extension of the base field.** -/
@[simp]
theorem arithmeticHecke_extendScalars (K' : Type) [Field K'] [CharZero K'] [Algebra K K']
    (hp : p.Prime) (f : arithmeticForms K N k) :
    arithmeticHecke K' N k hp (arithmeticForms.extendScalars K' k f) =
      arithmeticForms.extendScalars K' k (arithmeticHecke K N k hp f) := by
  induction f using arithmeticForms_induction with
  | h f => rw [arithmeticForms.extendScalars_extendScalars, arithmeticHecke_extendScalars_rat,
      arithmeticHecke_extendScalars_rat, arithmeticForms.extendScalars_extendScalars]
  | hadd f g hf hg => simp only [map_add, hf, hg]
  | hsmul a f hf => simp only [LinearMap.map_smulₛₗ, RingHom.id_apply, hf]

private theorem arithmeticHecke_complex (hp : p.Prime) (f : arithmeticForms ℂ N k) :
    arithmeticHecke ℂ N k hp f = complexHecke hp f := by
  induction f using arithmeticForms_induction with
  | h f => rw [arithmeticHecke_extendScalars_rat, extendScalars_ratHecke]
  | hadd f g hf hg => rw [map_add, map_add, hf, hg]
  | hsmul a f hf => rw [map_smul, map_smul, hf]

/-- **Over `ℂ` the operator is the classical one**: the identification of arithmetic modular forms
with modular forms commutes with the Hecke operators. -/
@[simp]
theorem arithmeticFormsEquivModularForm_arithmeticHecke (hp : p.Prime) (f : arithmeticForms ℂ N k) :
    arithmeticFormsEquivModularForm N k (arithmeticHecke ℂ N k hp f) =
      heckeTNat k p (_hn := ⟨hp.ne_zero⟩) (arithmeticFormsEquivModularForm N k f) := by
  rw [arithmeticHecke_complex, arithmeticFormsEquivModularForm_complexHecke]

/-- If the avatar of `f` is the modular form `F`, the avatar of `T_p f` is `T_p F`. -/
theorem analyticAvatar_arithmeticHecke (hp : p.Prime) (f : arithmeticForms ℂ N k)
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f.val = F) :
    analyticAvatar k (arithmeticHecke ℂ N k hp f).val = heckeTNat k p (_hn := ⟨hp.ne_zero⟩) F := by
  rw [← coe_arithmeticFormsEquivModularForm_apply] at hF ⊢
  rw [arithmeticFormsEquivModularForm_arithmeticHecke, DFunLike.coe_injective hF]

/-- If the avatar of `f` is the cusp form `F`, the avatar of `T_p f` is `T_p F`. -/
theorem analyticAvatar_arithmeticHecke_cuspForm (hp : p.Prime) (f : arithmeticForms ℂ N k)
    {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f.val = F) :
    analyticAvatar k (arithmeticHecke ℂ N k hp f).val =
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := analyticAvatar_arithmeticHecke hp f
    (F := (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) (by
      rw [ModularFormClass.coe_modularForm, hF])
  rwa [heckeTNat_coe_cuspForm, ModularFormClass.coe_modularForm] at h

/-! ### Expansions and cusp forms -/

/-- **The canonical Tate expansion of `T_p f`.** If `f` has the coefficients `a_n(f)`, then
`a_n(T_p f) = a_{p n}(f) + p^{k-1} a_{n/p}(⟨p⟩ f)`. The second term is present only if `p` divides
`n` and does not divide `N`. -/
theorem coeff_canonicalTateExpansion_arithmeticHecke (hp : p.Prime) (f : arithmeticForms K N k)
    (n : ℤ) :
    (canonicalTateExpansion K N k (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
      (arithmeticHecke K N k hp f))).coeff n =
      (canonicalTateExpansion K N k
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f)).coeff (p * n) +
      if h : p.Coprime N ∧ (p : ℤ) ∣ n then (p : K) ^ (k - 1) *
        (canonicalTateExpansion K N k (weakArithmeticDiamond K N k (ZMod.unitOfCoprime p h.1)
          (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f))).coeff (n / p)
      else 0 := by
  rw [← heckeCoeff]
  induction f using arithmeticForms_induction with
  | h f =>
    rw [arithmeticHecke_extendScalars_rat, inclusion_extendScalars, inclusion_extendScalars,
      heckeCoeff_extendScalars, canonicalTateExpansion_extendScalars, HahnSeries.coeff_mapRingHom]
    -- the identity over `ℚ` may be checked over `ℂ`
    refine congrArg _ ((algebraMap ℚ ℂ).injective ?_)
    rw [← heckeCoeff_extendScalars, ← inclusion_extendScalars, ← coeff_complexHecke hp,
      ← extendScalars_ratHecke, inclusion_extendScalars, canonicalTateExpansion_extendScalars,
      HahnSeries.coeff_mapRingHom]
  | hadd f g hf hg => simp only [map_add, HahnSeries.coeff_add, heckeCoeff_add, hf, hg]
  | hsmul a f hf => simp only [map_smul, HahnSeries.coeff_smul, heckeCoeff_smul, smul_eq_mul, hf]

private theorem arithmeticHecke_complex_mem_arithmeticCuspForms (hp : p.Prime)
    {f : arithmeticForms ℂ N k} (hf : f.val ∈ arithmeticCuspForms ℂ N k) :
    (arithmeticHecke ℂ N k hp f).val ∈ arithmeticCuspForms ℂ N k := by
  have hf' := mem_arithmeticCuspForms.mp hf
  have hg := (mem_arithmeticForms.mp (arithmeticHecke ℂ N k hp f).property).toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mp hf'
  exact mem_arithmeticCuspForms.mpr (hg.isArithmeticCuspForm_iff_exists_cuspForm.mpr
    ⟨_, (analyticAvatar_arithmeticHecke_cuspForm hp f hF.symm).symm⟩)

/-- **The Hecke operator `T_p` preserves the arithmetic cusp forms.** -/
theorem arithmeticHecke_mem_arithmeticCuspForms (hp : p.Prime) {f : arithmeticForms K N k}
    (hf : f.val ∈ arithmeticCuspForms K N k) :
    (arithmeticHecke K N k hp f).val ∈ arithmeticCuspForms K N k := by
  have hle {K : Type} [Field K] [CharZero K] : arithmeticCuspForms K N k ≤ arithmeticForms K N k :=
    arithmeticCuspForms_le_arithmeticForms
  obtain ⟨t, ht⟩ := (arithmeticCuspForms.baseChangeEquiv (K := ℚ) K k).surjective ⟨f.val, hf⟩
  obtain rfl : Submodule.inclusion hle (arithmeticCuspForms.baseChangeEquiv K k t) = f :=
    Subtype.ext (congrArg (fun g ↦ g.val) ht)
  clear ht hf
  induction t with
  | add x y hx hy => simpa only [map_add, Submodule.coe_add] using add_mem hx hy
  | tmul a f =>
    have h : Submodule.inclusion hle (arithmeticCuspForms.extendScalars K k f) =
        arithmeticForms.extendScalars K k (Submodule.inclusion hle f) := Subtype.ext (by simp)
    rw [arithmeticCuspForms.baseChangeEquiv_tmul, map_smul, map_smul, h,
      arithmeticHecke_extendScalars]
    refine Submodule.smul_mem _ a ?_
    -- the condition at the cusps may be checked over `ℚ`, and then over `ℂ`
    have hg := (mem_arithmeticForms.mp
      (arithmeticHecke ℚ N k hp (Submodule.inclusion hle f)).property).toIsWeakArithmeticForm
    rw [arithmeticForms.coe_extendScalars, mem_arithmeticCuspForms,
      hg.isArithmeticCuspForm_extendScalarsRule_iff,
      ← hg.isArithmeticCuspForm_extendScalarsRule_iff (K' := ℂ), ← mem_arithmeticCuspForms,
      ← arithmeticForms.coe_extendScalars, ← arithmeticHecke_extendScalars]
    refine arithmeticHecke_complex_mem_arithmeticCuspForms hp ?_
    rw [arithmeticForms.coe_extendScalars, mem_arithmeticCuspForms]
    exact (mem_arithmeticCuspForms.mp f.property).extendScalars ℂ

/-! ### The values of the operator -/

/-- The Hecke sums over an algebraically closed field `L`, for a form over `ℚ`. -/
private theorem arithmeticHecke_rat_apply_ofPoint (hp : p.Prime) (f : arithmeticForms ℚ N k)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L]
    {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X} (hζ : IsPrimitiveSection ζ)
    (X : exactOrder L N) :
    (arithmeticHecke ℚ N k hp f).val (.of ℚ L) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of ℚ L) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm
  have hg := (mem_arithmeticForms.mp (arithmeticHecke ℚ N k hp f).property).toIsWeakArithmeticForm
  -- transfer between a countable algebraically closed field `E` and its extensions
  have transfer {E M : Type} [Field E] [DecidableEq E] [IsAlgClosed E] [CharZero E] [Field M]
      [CharZero M] [DecidableEq M] (φ : E →ₐ[ℚ] M)
      {ξ : 𝟙_ (Over (Spec (.of E))) ⟶ (mu (Spec (.of E)) N).X} (hξ : IsPrimitiveSection ξ)
      (Y : exactOrder E N) :
      (arithmeticHecke ℚ N k hp f).val (.of ℚ M) (ofPoint (hξ.pullback (Spec.map
        (CommRingCat.ofHom (φ : E →+* M)))) (mapExactOrder (φ : E →+* M) Y)) =
          heckeSum p (fun Z ↦ f.val (.of ℚ M) (ofPoint (hξ.pullback (Spec.map
            (CommRingCat.ofHom (φ : E →+* M)))) Z)) (mapExactOrder (φ : E →+* M) Y) ↔
      (arithmeticHecke ℚ N k hp f).val (.of ℚ E) (ofPoint hξ Y) =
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
    (arithmeticFormsEquivModularForm_arithmeticHecke hp (arithmeticForms.extendScalars ℂ k f))
    (hξ.pullback (Spec.map (CommRingCat.ofHom (j : E →+* ℂ))))
    (mapExactOrder (j : E →+* ℂ) (d • X₀))
  simpa only [arithmeticHecke_extendScalars, arithmeticForms.coe_extendScalars,
    hf.extendScalarsRule_of, hg.extendScalarsRule_of] using h

/-- The Hecke sums over an algebraically closed field `L`. -/
private theorem arithmeticHecke_apply_ofPoint_of_isAlgClosed (hp : p.Prime)
    (f : arithmeticForms K N k) {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
    {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X} (hζ : IsPrimitiveSection ζ)
    (X : exactOrder L N) :
    (arithmeticHecke K N k hp f).val (.of K L) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of K L) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  induction f using arithmeticForms_induction with
  | h f =>
    have hf := (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm
    have hg := (mem_arithmeticForms.mp (arithmeticHecke ℚ N k hp f).property).toIsWeakArithmeticForm
    simp only [arithmeticHecke_extendScalars, arithmeticForms.coe_extendScalars,
      hf.extendScalarsRule_of, hg.extendScalarsRule_of]
    exact arithmeticHecke_rat_apply_ofPoint hp f hζ X
  | hadd f g hf hg =>
    rw [map_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply, hf, hg, ← Pi.add_apply, ← map_add]
    -- the values of `f + g` are the sums of the values, by definition
    rfl
  | hsmul a f hf =>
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
    (arithmeticHecke K N k hp f).val (.of K L) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of K L) (ofPoint hζ Y)) X := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm
  have hg := (mem_arithmeticForms.mp (arithmeticHecke K N k hp f).property).toIsWeakArithmeticForm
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
    (arithmeticHecke K N k hp f).val (.of K L) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of K L) (ofPoint hζ Y)) X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact arithmeticHecke_apply_ofPoint_of_natCard_torsionBy hp f hζ X
    (by simpa using X.val.curve.natCard_torsionBy (n := p) (mod_cast hp.ne_zero))

/-- **Characterization of `T_p f` by its values**: an arithmetic modular form `g` over `K` is
`T_p f` exactly when its values over all algebraically closed fields `L ⊇ K` are the Hecke sums
`p⁻¹ ∑ f(E / Φ, π(P))`. -/
theorem eq_arithmeticHecke_iff (hp : p.Prime) {f g : arithmeticForms K N k} :
    g = arithmeticHecke K N k hp f ↔
      ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
        {ζ : 𝟙_ (Over (Spec (.of L))) ⟶ (mu (Spec (.of L)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder L N), g.val (.of K L) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of K L) (ofPoint hζ Y)) X := by
  refine ⟨?_, fun h ↦ Subtype.ext ?_⟩
  · rintro rfl L _ _ _ _ ζ hζ X
    exact arithmeticHecke_apply_ofPoint hp f hζ X
  exact (mem_arithmeticForms.mp g.property).toIsWeakArithmeticForm.eq_of_forall_ofPoint_eq
    (mem_arithmeticForms.mp (arithmeticHecke K N k hp f).property).toIsWeakArithmeticForm
      fun L _ _ _ _ _ hζ X ↦ (h L hζ X).trans (arithmeticHecke_apply_ofPoint hp f hζ X).symm

/-- **Characterization of `T_p f` over `ℂ`**: for `K = ℂ` the values over `ℂ` itself suffice. -/
theorem eq_arithmeticHecke_complex_iff (hp : p.Prime) {f g : arithmeticForms ℂ N k} :
    g = arithmeticHecke ℂ N k hp f ↔
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g.val (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← arithmeticFormsEquivModularForm_eq_heckeTNat_iff (.inl hp),
    ← (arithmeticFormsEquivModularForm N k).injective.eq_iff,
    arithmeticFormsEquivModularForm_arithmeticHecke]

/-- **The Hecke operators commute with the diamond operators**: if `g = ⟨d⟩ f`, then
`T_p g = ⟨d⟩ (T_p f)`. -/
theorem inclusion_arithmeticHecke_eq_weakArithmeticDiamond (hp : p.Prime) (d : (ZMod N)ˣ)
    {f g : arithmeticForms K N k}
    (h : Submodule.inclusion arithmeticForms_le_weakArithmeticForms g =
      weakArithmeticDiamond K N k d
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f)) :
    Submodule.inclusion arithmeticForms_le_weakArithmeticForms (arithmeticHecke K N k hp g) =
      weakArithmeticDiamond K N k d (Submodule.inclusion arithmeticForms_le_weakArithmeticForms
        (arithmeticHecke K N k hp f)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd (A : CommAlgCat.{0} K) (X : MuMarkedWeierstrassCurve A N) :
      g.val A X = f.val A (d • X) := by
    simpa using congrFun₂ (congrArg (fun h ↦ h.val) h) A X
  refine Subtype.ext ((mem_weakArithmeticForms.mp (Subtype.property _)).eq_of_forall_ofPoint_eq
    (mem_weakArithmeticForms.mp (Subtype.property _)) fun L _ _ _ _ _ hζ X ↦ ?_)
  simp only [weakArithmeticDiamond_apply, Submodule.coe_inclusion, ← ofPoint_units_smul,
    arithmeticHecke_apply_ofPoint, hd, heckeSum_units_smul]

end TauCeti

end
