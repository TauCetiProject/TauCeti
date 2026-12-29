/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.CharZero
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Cusps
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Diamond
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.HeckeSum
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
import TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion

/-!
# Hecke operators on arithmetic modular forms over `ℂ`

Let `f` be an arithmetic modular form of weight `k` on `Γ₁(N)` over `ℂ`, a rule on elliptic curves
with a marking `μ_N ↪ E[N]`. A primitive `N`-th root of unity `ζ` identifies the markings of `E`
with the points `P` of exact order `N`, the images of `ζ`. For a prime `p` the moduli-theoretic
Hecke operator is

`(T_p f)(E, P) = p⁻¹ ∑ f(E / Φ, π(P))`,

the sum over the subgroups `Φ` of order `p` which meet the multiples of `P` trivially, with `E / Φ`
in Vélu's normalization (`TauCeti.PointedWeierstrassCurve.heckeSum`). This file proves that the
analytic avatar carries it to the classical Hecke operator `T_p` on modular forms for `Γ₁(N)`
(`HeckeRing.GL2.heckeTNat`): a weak arithmetic form `g` has avatar `T_p F`, for `F` the avatar of
`f`, exactly when its values over `ℂ` are the sums above
(`TauCeti.IsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff`). This includes the primes dividing
`N`, where `T_p` is the operator usually written `U_p`, and the same holds for `T_n` if every prime
factor of `n` divides `N`.

Arithmetic modular forms over `ℂ` are the same as modular forms
(`TauCeti.arithmeticFormsEquivModularForm`). So for every arithmetic modular form `f` there is
exactly one, `T_n f`, whose values over `ℂ` are the sums over quotients, and it is a cusp form if
`f` is one. In particular these sums extend to families over all `ℂ`-algebras, and are regular at
the cusps.

## Main results

Here `n` is a prime or every prime factor of `n` divides `N`.

* `TauCeti.IsWeakArithmeticForm.heckeSum_ofPoint_eq_heckeTNat`: the Hecke sum of `f` at
  `(ℂ / (ℤ z + ℤ), 1 / N)` is `(T_n F)(z)`, up to the factor `(2 π i)ᵏ` of the avatar.
* `TauCeti.IsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff`: the characterization of the
  arithmetic forms with avatar `T_n F` by their values.
* `TauCeti.arithmeticFormsEquivModularForm_eq_heckeTNat_iff`: the same for arithmetic modular forms,
  in terms of the attached modular forms.
* `TauCeti.IsArithmeticForm.existsUnique_eq_heckeSum`,
  `TauCeti.IsArithmeticCuspForm.existsUnique_eq_heckeSum`: existence and uniqueness of `T_n f`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.11.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §2.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §5.2.
-/

public section

open Complex UpperHalfPlane WeierstrassCurve CongruenceSubgroup ModularForm HeckeRing.GL2
open CategoryTheory AlgebraicGeometry TauCeti.GroupScheme TauCeti.MuMarkedWeierstrassCurve
open TauCeti.PointedWeierstrassCurve
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm MonoidalCategory

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ} {n p : ℕ}
  {f g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}

/-- **The Hecke sum at `(ℂ / (ℤ z + ℤ), 1 / N)` is the classical Hecke operator.** Let `n` be a
prime, or let every prime factor of `n` divide `N`. If the avatar of `f` is the modular form `F`,
the Hecke sum of `f` there, divided by `(2 π i)ᵏ`, is `(T_n F)(z)`. -/
theorem IsWeakArithmeticForm.heckeSum_ofPoint_eq_heckeTNat [NeZero n]
    (hn : n.Prime ∨ n.primeFactors ⊆ N.primeFactors)
    (hf : IsWeakArithmeticForm k f) {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : analyticAvatar k f = F) (z : ℍ) :
    (2 * Real.pi * I) ^ (-k) *
      heckeSum n (fun X ↦ f (.of ℂ ℂ)
          (ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection X))
        ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ =
      heckeTNat k n F z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hs := (hf.hasWeight (.of ℂ ℂ)).comp
    (ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection)
  have hτ (b : Fin n) := coe_upperTriRep_smul n b z
  have hav (w : ℍ) : F w = (2 * Real.pi * I) ^ (-k) * f (.of ℂ ℂ)
      (ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
        ⟨w.pointedWeierstrassCurve N, w.pointedWeierstrassCurve_mem_exactOrder⟩) := by
    rw [← hF, analyticAvatar_apply, muMarkedWeierstrassCurve_def]
  by_cases hnN : n.primeFactors ⊆ N.primeFactors
  · refine (congrArg _
      (heckeSum_pointedWeierstrassCurve_of_primeFactors_subset hnN _ z hτ)).trans ?_
    rw [coe_heckeTNat_of_primeFactors_subset k n hnN, heckeSlashUpperTri_apply]
    simp only [slash_upperTriRep_apply, hav, ← Finset.mul_sum]
    ring
  · have hp := hn.resolve_right hnN
    have hpN := hp.coprime_iff_not_dvd.mpr fun h ↦ hnN (Nat.primeFactors_mono h (NeZero.ne N))
    have hT := congrFun (coe_heckeTNat_prime k hp F) z
    rw [Pi.add_apply, heckeSlashUpperTri_apply] at hT
    simp only [slash_upperTriRep_apply, hav, ← Finset.mul_sum] at hT
    refine Eq.trans ?_ hT.symm
    have hd := analyticAvatar_weakArithmeticDiamond ⟨f, mem_weakArithmeticForms.mpr hf⟩
      (ZMod.unitOfCoprime n hpN) hF
    have hd' := congrFun hd (scaleGL n • z)
    rw [analyticAvatar_apply, weakArithmeticDiamond_apply, muMarkedWeierstrassCurve_def,
      ← ofPoint_units_smul] at hd'
    rw [diamondOpNat_of_coprime k hpN, scaleRep_def, slash_natDiagGL_d_one_apply, ← hd']
    refine (congrArg _ (heckeSum_pointedWeierstrassCurve_of_coprime hp hpN hs z hτ
      (coe_scaleGL_smul z))).trans ?_
    simp only [Function.comp_apply]
    rw [zpow_sub_one₀ hn0]
    ring

/-- **The analytic avatar intertwines the Hecke operators.** Let `f` and `g` be weak arithmetic
modular forms of weight `k`, and let the avatar of `f` be the modular form `F`. If `n` is a prime,
or every prime factor of `n` divides `N`, the avatar of `g` is `T_n F` exactly when
`g(E, P) = n⁻¹ ∑ f(E / Φ, π(P))` for every complex elliptic curve `E` with a point `P` of exact
order `N`, and every primitive root of unity used to turn points into markings. -/
theorem IsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff [NeZero n]
    (hn : n.Prime ∨ n.primeFactors ⊆ N.primeFactors)
    (hf : IsWeakArithmeticForm k f) (hg : IsWeakArithmeticForm k g)
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f = F) :
    analyticAvatar k g = heckeTNat k n F ↔
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum n (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have hζ₀ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  refine ⟨fun h ζ hζ X ↦ ?_, fun h ↦ funext fun z ↦ ?_⟩
  · have hzero := (((hg.hasWeight (.of ℂ ℂ)).comp (ofPoint hζ₀)).sub (((hf.hasWeight
      (.of ℂ ℂ)).comp (ofPoint hζ₀)).heckeSum n)).eq_zero_of_pointedWeierstrassCurve
        fun z ↦ by
          have hz := congrFun h z
          rw [← hf.heckeSum_ofPoint_eq_heckeTNat hn hF, analyticAvatar_apply,
            muMarkedWeierstrassCurve_def, mul_right_inj' (zpow_ne_zero _ two_pi_I_ne_zero)] at hz
          exact sub_eq_zero.mpr hz
    obtain ⟨d, hd⟩ := exists_ofPoint_eq_ofPoint_units_smul hζ₀ hζ
    simp only [hd]
    rw [← heckeSum_units_smul n (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ₀ Y)) d X]
    exact sub_eq_zero.mp (congrFun hzero (d • X))
  · rw [← hf.heckeSum_ofPoint_eq_heckeTNat hn hF, analyticAvatar_apply,
      muMarkedWeierstrassCurve_def, h hζ₀]

/-- The values over `ℂ` of an arithmetic modular form `g` are the Hecke sums of `f` exactly when
`T_n` carries the modular form attached to `f` to that of `g`. -/
theorem arithmeticFormsEquivModularForm_eq_heckeTNat_iff [NeZero n]
    (hn : n.Prime ∨ n.primeFactors ⊆ N.primeFactors) {f g : arithmeticForms ℂ N k} :
    arithmeticFormsEquivModularForm N k g =
        heckeTNat k n (arithmeticFormsEquivModularForm N k f) ↔
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g.val (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum n (fun Y ↦ f.val (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  rw [← (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff
    hn (mem_arithmeticForms.mp g.property).toIsWeakArithmeticForm
    (coe_arithmeticFormsEquivModularForm_apply f).symm, ← DFunLike.coe_fn_eq,
    coe_arithmeticFormsEquivModularForm_apply]

/-- **Existence and uniqueness of `T_n f` for arithmetic modular forms over `ℂ`**: if `n` is a
prime, or every prime factor of `n` divides `N`, there is exactly one arithmetic modular form with
values `n⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`. -/
theorem IsArithmeticForm.existsUnique_eq_heckeSum [NeZero n]
    (hn : n.Prime ∨ n.primeFactors ⊆ N.primeFactors)
    (hf : IsArithmeticForm k f) :
    ∃! g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A, IsArithmeticForm k g ∧
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum n (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  let e := arithmeticFormsEquivModularForm N k
  let f' : arithmeticForms ℂ N k := ⟨f, mem_arithmeticForms.mpr hf⟩
  refine ⟨(e.symm (heckeTNat k n (e f'))).val, ⟨mem_arithmeticForms.mp (e.symm _).property,
    (arithmeticFormsEquivModularForm_eq_heckeTNat_iff hn (f := f')).mp (e.apply_symm_apply _)⟩,
    fun g ⟨hg, h⟩ ↦ ?_⟩
  let g' : arithmeticForms ℂ N k := ⟨g, mem_arithmeticForms.mpr hg⟩
  exact congrArg Subtype.val (e.eq_symm_apply.mpr
    ((arithmeticFormsEquivModularForm_eq_heckeTNat_iff hn (f := f') (g := g')).mpr h))

/-- **Existence and uniqueness of `T_n f` for arithmetic cusp forms over `ℂ`**: if `n` is a prime,
or every prime factor of `n` divides `N`, there is exactly one arithmetic cusp form with values
`n⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`. -/
theorem IsArithmeticCuspForm.existsUnique_eq_heckeSum [NeZero n]
    (hn : n.Prime ∨ n.primeFactors ⊆ N.primeFactors)
    (hf : IsArithmeticCuspForm k f) :
    ∃! g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A, IsArithmeticCuspForm k g ∧
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum n (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  obtain ⟨g, ⟨hg, h⟩, huniq⟩ := hf.isArithmeticForm.existsUnique_eq_heckeSum hn
  have hf' := hf.toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.isArithmeticCuspForm_iff_exists_cuspForm.mp hf
  have hF' : analyticAvatar k f = (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
    rw [ModularFormClass.coe_modularForm, hF]
  have hgF := (hf'.analyticAvatar_eq_heckeTNat_iff hn hg.toIsWeakArithmeticForm hF').mpr h
  rw [heckeTNat_coe_cuspForm, ModularFormClass.coe_modularForm] at hgF
  exact ⟨g, ⟨hg.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mpr
    ⟨heckeTCuspNat k n F, hgF.symm⟩, h⟩, fun g' ⟨hg', h'⟩ ↦ huniq g' ⟨hg'.isArithmeticForm, h'⟩⟩

end TauCeti

end
