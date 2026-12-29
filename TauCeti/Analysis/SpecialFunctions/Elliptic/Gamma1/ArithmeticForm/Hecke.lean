/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Cusps
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.WeakForm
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

It follows that there is exactly one arithmetic modular form with these values
(`TauCeti.IsArithmeticForm.existsUnique_eq_heckeSum`), which is a cusp form when `f` is
(`TauCeti.IsArithmeticCuspForm.existsUnique_eq_heckeSum`). So the sums over quotients of complex
curves extend to families over all `ℂ`-algebras, and are regular at the cusps. This form is `T_p f`,
and `T_p` is an endomorphism of the space of arithmetic modular forms (`TauCeti.arithmeticHecke`).

## Main definitions

* `TauCeti.arithmeticHecke`: the Hecke operator `T_p` on arithmetic modular forms over `ℂ`, for a
  prime `p`.

## Main results

* `TauCeti.IsWeakArithmeticForm.heckeSum_ofPoint_eq_heckeTNat`: the Hecke sum of `f` at
  `(ℂ / (ℤ z + ℤ), 1 / N)` is `(T_p F)(z)`, up to the factor `(2 π i)ᵏ` of the avatar.
* `TauCeti.IsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff`: the characterization of the
  arithmetic forms with avatar `T_p F` by their values.
* `TauCeti.IsArithmeticForm.existsUnique_eq_heckeSum`,
  `TauCeti.IsArithmeticCuspForm.existsUnique_eq_heckeSum`:
  existence and uniqueness of `T_p f`.
* `TauCeti.arithmeticHecke_apply_ofPoint`: the values of `T_p f` over `ℂ` are the Hecke sums of `f`.
* `TauCeti.eq_arithmeticHecke_iff`: `T_p f` is the only arithmetic modular form with these values.
* `TauCeti.analyticAvatar_arithmeticHecke`, `TauCeti.analyticAvatar_arithmeticHecke_cuspForm`: the
  avatar of `T_p f` is the classical `T_p` of the avatar of `f`.
* `TauCeti.arithmeticHecke_mem_arithmeticCuspForms`: `T_p` preserves the cusp forms.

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
      (hp.dvd_iff_not_coprime.mpr hpN) hs z hτ)).trans ?_
    rw [diamondOpNat_of_not_coprime k hpN]
    simp only [Function.comp_apply, LinearMap.zero_apply, FunLike.coe_zero,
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

/-- **Existence and uniqueness of `T_p f` for arithmetic modular forms over `ℂ`**: for a prime `p`,
there is exactly one arithmetic modular form with values `p⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`. -/
theorem IsArithmeticForm.existsUnique_eq_heckeSum (hp : p.Prime)
    (hf : IsArithmeticForm k f) :
    ∃! g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A, IsArithmeticForm k g ∧
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf' := hf.toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.isArithmeticForm_iff_exists_modularForm.mp hf
  obtain ⟨g, ⟨hg, hgF⟩, -⟩ :=
    ModularFormClass.existsUnique_isWeakArithmeticForm (heckeTNat k p F)
  refine ⟨g, ⟨hg.isArithmeticForm_iff_exists_modularForm.mpr ⟨_, hgF.symm⟩,
    (hf'.analyticAvatar_eq_heckeTNat_iff hp hg hF.symm).mp hgF⟩, fun g' ⟨hg', h⟩ ↦ ?_⟩
  exact hg'.toIsWeakArithmeticForm.eq_of_analyticAvatar_eq hg
    (((hf'.analyticAvatar_eq_heckeTNat_iff hp hg'.toIsWeakArithmeticForm hF.symm).mpr h).trans
      hgF.symm)

/-- **Existence and uniqueness of `T_p f` for arithmetic cusp forms over `ℂ`**: for a prime `p`,
there is exactly one arithmetic cusp form with values `p⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`. -/
theorem IsArithmeticCuspForm.existsUnique_eq_heckeSum (hp : p.Prime)
    (hf : IsArithmeticCuspForm k f) :
    ∃! g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A, IsArithmeticCuspForm k g ∧
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, ⟨hg, h⟩, huniq⟩ := hf.isArithmeticForm.existsUnique_eq_heckeSum hp
  have hf' := hf.toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.isArithmeticCuspForm_iff_exists_cuspForm.mp hf
  have hF' : analyticAvatar k f = (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := hF.symm
  have hgF := (hf'.analyticAvatar_eq_heckeTNat_iff hp hg.toIsWeakArithmeticForm hF').mpr h
  rw [heckeTNat_coe_cuspForm] at hgF
  exact ⟨g, ⟨hg.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mpr
    ⟨heckeTCuspNat k p F, hgF.symm⟩, h⟩, fun g' ⟨hg', h'⟩ ↦ huniq g' ⟨hg'.isArithmeticForm, h'⟩⟩

/-! ### The operator -/

-- The existence and uniqueness of `T_p f`, for elements of the space of arithmetic modular forms.
private theorem existsUnique_arithmeticForms_eq_heckeSum (hp : p.Prime)
    (f : arithmeticForms ℂ N k) :
    ∃! g : arithmeticForms ℂ N k,
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g.val (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  obtain ⟨g, ⟨hg, h⟩, huniq⟩ := (mem_arithmeticForms.mp f.property).existsUnique_eq_heckeSum hp
  exact ⟨⟨g, mem_arithmeticForms.mpr hg⟩, h, fun g' h' ↦
    Subtype.ext (huniq _ ⟨mem_arithmeticForms.mp g'.property, h'⟩)⟩

variable (N k) in
/-- **The Hecke operator `T_p` on arithmetic modular forms over `ℂ`**, for a prime `p`: the form
`T_p f` is the one with values `p⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`, see
`TauCeti.arithmeticHecke_apply_ofPoint` and `TauCeti.eq_arithmeticHecke_iff`. -/
noncomputable def arithmeticHecke (hp : p.Prime) : Module.End ℂ (arithmeticForms ℂ N k) where
  toFun f := (existsUnique_arithmeticForms_eq_heckeSum hp f).choose
  map_add' f g := by
    have h (f : arithmeticForms ℂ N k) :=
      (existsUnique_arithmeticForms_eq_heckeSum hp f).choose_spec
    refine (existsUnique_arithmeticForms_eq_heckeSum hp _).unique (h (f + g)).1 fun hζ X ↦ ?_
    exact (congrArg₂ (· + ·) ((h f).1 hζ X) ((h g).1 hζ X)).trans
      (congrFun (map_add (heckeSum p (_hn := ⟨hp.ne_zero⟩)) _ _) X).symm
  map_smul' c f := by
    have h (f : arithmeticForms ℂ N k) :=
      (existsUnique_arithmeticForms_eq_heckeSum hp f).choose_spec
    refine (existsUnique_arithmeticForms_eq_heckeSum hp _).unique (h (c • f)).1 fun hζ X ↦ ?_
    exact (congrArg (c • ·) ((h f).1 hζ X)).trans
      (congrFun (map_smul (heckeSum p (_hn := ⟨hp.ne_zero⟩)) c _) X).symm

/-- **The values of `T_p f` over `ℂ`** are the Hecke sums `p⁻¹ ∑ f(E / Φ, π(P))`, for every
primitive root of unity used to turn points into markings. -/
@[simp]
theorem arithmeticHecke_apply_ofPoint (hp : p.Prime) (f : arithmeticForms ℂ N k)
    {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
    (X : exactOrder ℂ N) :
    (arithmeticHecke N k hp f).val (.of ℂ ℂ) (ofPoint hζ X) =
      heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of ℂ ℂ) (ofPoint hζ Y)) X :=
  (existsUnique_arithmeticForms_eq_heckeSum hp f).choose_spec.1 hζ X

/-- **Characterization of `T_p f` by its values over `ℂ`**: an arithmetic modular form `g` is
`T_p f` exactly when its values over `ℂ` are the Hecke sums `p⁻¹ ∑ f(E / Φ, π(P))`. -/
theorem eq_arithmeticHecke_iff (hp : p.Prime) {f g : arithmeticForms ℂ N k} :
    g = arithmeticHecke N k hp f ↔
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g.val (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (_hn := ⟨hp.ne_zero⟩) (fun Y ↦ f.val (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  refine ⟨fun h ↦ h ▸ arithmeticHecke_apply_ofPoint hp f, fun h ↦ ?_⟩
  exact (existsUnique_arithmeticForms_eq_heckeSum hp f).unique h
    (arithmeticHecke_apply_ofPoint hp f)

/-- If the avatar of `f` is the modular form `F`, the avatar of `T_p f` is `T_p F`. -/
theorem analyticAvatar_arithmeticHecke (hp : p.Prime) (f : arithmeticForms ℂ N k)
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f.val = F) :
    analyticAvatar k (arithmeticHecke N k hp f).val = heckeTNat k p (_hn := ⟨hp.ne_zero⟩) F :=
  ((mem_arithmeticForms.mp f.property).toIsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff hp
    (mem_arithmeticForms.mp (arithmeticHecke N k hp f).property).toIsWeakArithmeticForm hF).mpr
      (arithmeticHecke_apply_ofPoint hp f)

/-- If the avatar of `f` is the cusp form `F`, the avatar of `T_p f` is `T_p F`. -/
theorem analyticAvatar_arithmeticHecke_cuspForm (hp : p.Prime) (f : arithmeticForms ℂ N k)
    {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f.val = F) :
    analyticAvatar k (arithmeticHecke N k hp f).val =
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := analyticAvatar_arithmeticHecke hp f
    (F := (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) (by
      rw [ModularFormClass.coe_modularForm, hF])
  rwa [heckeTNat_coe_cuspForm, ModularFormClass.coe_modularForm] at h

/-- **The Hecke operator `T_p` preserves the arithmetic cusp forms.** -/
theorem arithmeticHecke_mem_arithmeticCuspForms (hp : p.Prime) {f : arithmeticForms ℂ N k}
    (hf : f.val ∈ arithmeticCuspForms ℂ N k) :
    (arithmeticHecke N k hp f).val ∈ arithmeticCuspForms ℂ N k := by
  have hf' := mem_arithmeticCuspForms.mp hf
  have hg := (mem_arithmeticForms.mp (arithmeticHecke N k hp f).property).toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mp hf'
  exact mem_arithmeticCuspForms.mpr (hg.isArithmeticCuspForm_iff_exists_cuspForm.mpr
    ⟨_, (analyticAvatar_arithmeticHecke_cuspForm hp f hF.symm).symm⟩)

end TauCeti

end
