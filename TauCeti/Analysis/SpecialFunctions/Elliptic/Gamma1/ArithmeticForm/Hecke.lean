/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.CharZero
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Cusps
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Diamond
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.HeckeSum
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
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
`N`, where `T_p` is the operator usually written `U_p`.

Arithmetic modular forms over `ℂ` are the same as modular forms
(`TauCeti.arithmeticFormsEquivModularForm`), so the classical operator defines an endomorphism `T_p`
of the space of arithmetic modular forms (`TauCeti.arithmeticHecke`), which preserves the cusp
forms. By the above, `T_p f` is the only arithmetic modular form whose values over `ℂ` are the sums
over quotients (`TauCeti.eq_arithmeticHecke_iff`). So these sums extend to families over all
`ℂ`-algebras, and are regular at the cusps.

## Main definitions

* `TauCeti.arithmeticHecke`: the Hecke operator `T_n` on arithmetic modular forms over `ℂ`.

## Main results

* `TauCeti.IsWeakArithmeticForm.heckeSum_ofPoint_eq_heckeTNat`: the Hecke sum of `f` at
  `(ℂ / (ℤ z + ℤ), 1 / N)` is `(T_p F)(z)`, up to the factor `(2 π i)ᵏ` of the avatar.
* `TauCeti.IsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff`: the characterization of the
  arithmetic forms with avatar `T_p F` by their values.
* `TauCeti.arithmeticFormsEquivModularForm_arithmeticHecke`,
  `TauCeti.analyticAvatar_arithmeticHecke`, `TauCeti.analyticAvatar_arithmeticHecke_cuspForm`: the
  avatar of `T_n f` is the classical `T_n` of the avatar of `f`.
* `TauCeti.arithmeticHecke_mem_arithmeticCuspForms`: `T_n` preserves the cusp forms.
* `TauCeti.arithmeticHecke_apply_ofPoint`: the values of `T_p f` over `ℂ` are the Hecke sums of `f`.
* `TauCeti.eq_arithmeticHecke_iff`: `T_p f` is the only arithmetic modular form with these values.
* `TauCeti.IsArithmeticForm.existsUnique_eq_heckeSum`,
  `TauCeti.IsArithmeticCuspForm.existsUnique_eq_heckeSum`: existence and uniqueness of `T_p f`,
  for rules rather than elements of the space of arithmetic forms.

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

variable {N : ℕ} [NeZero N] {k : ℤ} {p : ℕ}
  {f g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}

/-- **The Hecke sum at `(ℂ / (ℤ z + ℤ), 1 / N)` is the classical Hecke operator.** If the avatar of
`f` is the modular form `F`, the Hecke sum of `f` there, divided by `(2 π i)ᵏ`, is `(T_p F)(z)`. -/
theorem IsWeakArithmeticForm.heckeSum_ofPoint_eq_heckeTNat (hp : p.Prime)
    (hf : IsWeakArithmeticForm k f) {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : analyticAvatar k f = F) (z : ℍ) :
    (2 * Real.pi * I) ^ (-k) * heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun X ↦ f (.of ℂ ℂ)
        (ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection X))
      ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ =
        heckeTNat k p (_hn := ⟨hp.ne_zero⟩) F z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hs := (hf.hasWeight (.of ℂ ℂ)).comp
    (ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection)
  have hτ (b : Fin p) := coe_upperTriRep_smul p b z
  have hav (w : ℍ) : F w = (2 * Real.pi * I) ^ (-k) * f (.of ℂ ℂ)
      (ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
        ⟨w.pointedWeierstrassCurve N, w.pointedWeierstrassCurve_mem_exactOrder⟩) := by
    rw [← hF, analyticAvatar_apply, muMarkedWeierstrassCurve_def]
  have hT := congrFun (coe_heckeTNat_prime k hp F) z
  rw [Pi.add_apply, heckeSlashUpperTri_apply] at hT
  simp only [slash_upperTriRep_apply, hav, ← Finset.mul_sum] at hT
  refine Eq.trans ?_ hT.symm
  by_cases hpN : p.Coprime N
  · have hd := analyticAvatar_weakArithmeticDiamond ⟨f, mem_weakArithmeticForms.mpr hf⟩
      (ZMod.unitOfCoprime p hpN) hF
    have hd' := congrFun hd (scaleGL p • z)
    rw [analyticAvatar_apply, weakArithmeticDiamond_apply, muMarkedWeierstrassCurve_def,
      ← ofPoint_units_smul] at hd'
    rw [diamondOpNat_of_coprime k hpN, scaleRep_def, slash_natDiagGL_d_one_apply, ← hd']
    refine (congrArg _ (heckeSum_pointedWeierstrassCurve_of_coprime hp hpN hs z hτ
      (coe_scaleGL_smul z))).trans ?_
    simp only [Function.comp_apply]
    rw [zpow_sub_one₀ hp0]
    ring
  · refine (congrArg _ (heckeSum_pointedWeierstrassCurve_of_dvd
      (hp.dvd_iff_not_coprime.mpr hpN) _ z hτ)).trans ?_
    rw [diamondOpNat_of_not_coprime k hpN]
    simp only [LinearMap.zero_apply, FunLike.coe_zero,
      SlashAction.zero_slash, Pi.zero_apply, add_zero]
    ring

/-- **The analytic avatar intertwines the Hecke operators.** Let `f` and `g` be weak arithmetic
modular forms of weight `k`, and let the avatar of `f` be the modular form `F`. For a prime `p`, the
avatar of `g` is `T_p F` exactly when `g(E, P) = p⁻¹ ∑ f(E / Φ, π(P))` for every complex elliptic
curve `E` with a point `P` of exact order `N`, and every primitive root of unity used to turn points
into markings. -/
theorem IsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff (hp : p.Prime)
    (hf : IsWeakArithmeticForm k f) (hg : IsWeakArithmeticForm k g)
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f = F) :
    analyticAvatar k g = heckeTNat k p (_hn := ⟨hp.ne_zero⟩) F ↔
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ₀ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  refine ⟨fun h ζ hζ X ↦ ?_, fun h ↦ funext fun z ↦ ?_⟩
  · have hzero := (((hg.hasWeight (.of ℂ ℂ)).comp (ofPoint hζ₀)).sub (((hf.hasWeight
      (.of ℂ ℂ)).comp (ofPoint hζ₀)).heckeSum p)).eq_zero_of_pointedWeierstrassCurve
        fun z ↦ by
          have hz := congrFun h z
          rw [← hf.heckeSum_ofPoint_eq_heckeTNat hp hF, analyticAvatar_apply,
            muMarkedWeierstrassCurve_def, mul_right_inj' (zpow_ne_zero _ two_pi_I_ne_zero)] at hz
          exact sub_eq_zero.mpr hz
    obtain ⟨d, hd⟩ := exists_ofPoint_eq_ofPoint_units_smul hζ₀ hζ
    simp only [hd]
    rw [← heckeSum_units_smul p (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ₀ Y)) d X]
    exact sub_eq_zero.mp (congrFun hzero (d • X))
  · rw [← hf.heckeSum_ofPoint_eq_heckeTNat hp hF, analyticAvatar_apply,
      muMarkedWeierstrassCurve_def, h hζ₀]

/-! ### The operator -/

variable (N k) in
/-- **The Hecke operator `T_n` on arithmetic modular forms over `ℂ`**: the operator
`HeckeRing.GL2.heckeTNat` on modular forms for `Γ₁(N)`, transported along
`TauCeti.arithmeticFormsEquivModularForm`. For a prime `p` the form `T_p f` is the one with values
`p⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`, see `TauCeti.arithmeticHecke_apply_ofPoint` and
`TauCeti.eq_arithmeticHecke_iff`. As for `heckeTNat`, this is the classical `T_n` unless `p ^ 2 ∣ n`
for some prime `p ∤ N`. -/
noncomputable def arithmeticHecke (n : ℕ) [_hn : NeZero n] : Module.End ℂ (arithmeticForms ℂ N k) :=
  (arithmeticFormsEquivModularForm N k).symm.conj (heckeTNat k n)

section Avatar

variable (n : ℕ) [NeZero n] (f : arithmeticForms ℂ N k)

/-- The identification of arithmetic modular forms over `ℂ` with modular forms commutes with the
Hecke operators. -/
@[simp]
theorem arithmeticFormsEquivModularForm_arithmeticHecke :
    arithmeticFormsEquivModularForm N k (arithmeticHecke N k n f) =
      heckeTNat k n (arithmeticFormsEquivModularForm N k f) := by
  rw [arithmeticHecke, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_symm]

/-- If the avatar of `f` is the modular form `F`, the avatar of `T_n f` is `T_n F`. -/
theorem analyticAvatar_arithmeticHecke {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : analyticAvatar k f.val = F) :
    analyticAvatar k (arithmeticHecke N k n f).val = heckeTNat k n F := by
  rw [← coe_arithmeticFormsEquivModularForm_apply] at hF ⊢
  rw [arithmeticFormsEquivModularForm_arithmeticHecke, DFunLike.coe_injective hF]

/-- If the avatar of `f` is the cusp form `F`, the avatar of `T_n f` is `T_n F`. -/
theorem analyticAvatar_arithmeticHecke_cuspForm {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : analyticAvatar k f.val = F) :
    analyticAvatar k (arithmeticHecke N k n f).val = heckeTCuspNat k n F := by
  have h := analyticAvatar_arithmeticHecke n f
    (F := (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) (by
      rw [ModularFormClass.coe_modularForm, hF])
  rwa [heckeTNat_coe_cuspForm, ModularFormClass.coe_modularForm] at h

variable {f} in
/-- **The Hecke operator `T_n` preserves the arithmetic cusp forms.** -/
theorem arithmeticHecke_mem_arithmeticCuspForms (hf : f.val ∈ arithmeticCuspForms ℂ N k) :
    (arithmeticHecke N k n f).val ∈ arithmeticCuspForms ℂ N k := by
  have hf' := mem_arithmeticCuspForms.mp hf
  have hg := (mem_arithmeticForms.mp (arithmeticHecke N k n f).property).toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mp hf'
  exact mem_arithmeticCuspForms.mpr (hg.isArithmeticCuspForm_iff_exists_cuspForm.mpr
    ⟨_, (analyticAvatar_arithmeticHecke_cuspForm n f hF.symm).symm⟩)

end Avatar

/-- **Characterization of `T_p f` by its values over `ℂ`**, for a prime `p`: an arithmetic modular
form `g` is `T_p f` exactly when its values over `ℂ` are the Hecke sums `p⁻¹ ∑ f(E / Φ, π(P))`. -/
theorem eq_arithmeticHecke_iff (hp : p.Prime) {f g : arithmeticForms ℂ N k} :
    g = arithmeticHecke N k p (_hn := ⟨hp.ne_zero⟩) f ↔
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g.val (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← (mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff
    hp (mem_arithmeticForms.mp g.property).toIsWeakArithmeticForm
    (coe_arithmeticFormsEquivModularForm_apply f).symm,
    ← (arithmeticFormsEquivModularForm N k).injective.eq_iff,
    arithmeticFormsEquivModularForm_arithmeticHecke, ← DFunLike.coe_fn_eq,
    coe_arithmeticFormsEquivModularForm_apply]

/-- **The values of `T_p f` over `ℂ`**, for a prime `p`, are the Hecke sums `p⁻¹ ∑ f(E / Φ, π(P))`,
for every primitive root of unity used to turn points into markings. -/
theorem arithmeticHecke_apply_ofPoint (hp : p.Prime) (f : arithmeticForms ℂ N k)
    {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
    (X : exactOrder ℂ N) :
    (arithmeticHecke N k p (_hn := ⟨hp.ne_zero⟩) f).val (.of ℂ ℂ) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of ℂ ℂ) (ofPoint hζ Y)) X :=
  (eq_arithmeticHecke_iff hp).mp rfl hζ X

/-- **Existence and uniqueness of `T_p f` for arithmetic modular forms over `ℂ`**: for a prime `p`,
there is exactly one arithmetic modular form with values `p⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`. -/
theorem IsArithmeticForm.existsUnique_eq_heckeSum (hp : p.Prime)
    (hf : IsArithmeticForm k f) :
    ∃! g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A, IsArithmeticForm k g ∧
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f' : arithmeticForms ℂ N k := ⟨f, mem_arithmeticForms.mpr hf⟩
  exact ⟨(arithmeticHecke N k p f').val,
    ⟨mem_arithmeticForms.mp (arithmeticHecke N k p f').property,
      arithmeticHecke_apply_ofPoint hp f'⟩,
    fun g ⟨hg, h⟩ ↦ congrArg Subtype.val
      ((eq_arithmeticHecke_iff hp (g := ⟨g, mem_arithmeticForms.mpr hg⟩) (f := f')).mpr h)⟩

/-- **Existence and uniqueness of `T_p f` for arithmetic cusp forms over `ℂ`**: for a prime `p`,
there is exactly one arithmetic cusp form with values `p⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`. -/
theorem IsArithmeticCuspForm.existsUnique_eq_heckeSum (hp : p.Prime)
    (hf : IsArithmeticCuspForm k f) :
    ∃! g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A, IsArithmeticCuspForm k g ∧
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f' : arithmeticForms ℂ N k := ⟨f, mem_arithmeticForms.mpr hf.isArithmeticForm⟩
  have hg := mem_arithmeticCuspForms.mp
    (arithmeticHecke_mem_arithmeticCuspForms p (f := f') (mem_arithmeticCuspForms.mpr hf))
  exact ⟨_, ⟨hg, arithmeticHecke_apply_ofPoint hp f'⟩, fun g ⟨hg', h⟩ ↦
    (hf.isArithmeticForm.existsUnique_eq_heckeSum hp).unique ⟨hg'.isArithmeticForm, h⟩
      ⟨hg.isArithmeticForm, arithmeticHecke_apply_ofPoint hp f'⟩⟩

end TauCeti

end
