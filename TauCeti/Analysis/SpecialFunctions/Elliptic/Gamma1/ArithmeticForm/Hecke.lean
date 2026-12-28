/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.HeckeSum
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm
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

For `N ≥ 4` it follows that there is exactly one arithmetic modular form with these values
(`TauCeti.IsArithmeticForm.existsUnique_hecke`), which is a cusp form when `f` is
(`TauCeti.IsArithmeticCuspForm.existsUnique_hecke`). So the sums over quotients of complex curves
extend to families over all `ℂ`-algebras, and are regular at the cusps.

## Main results

* `TauCeti.IsWeakArithmeticForm.heckeSum_ofPoint_eq_heckeTNat`: the Hecke sum of `f` at
  `(ℂ / (ℤ z + ℤ), 1 / N)` is `(T_p F)(z)`, up to the factor `(2 π i)ᵏ` of the avatar.
* `TauCeti.IsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff`: the characterization of the
  arithmetic forms with avatar `T_p F` by their values.
* `TauCeti.IsArithmeticForm.existsUnique_hecke`, `TauCeti.IsArithmeticCuspForm.existsUnique_hecke`:
  existence and uniqueness of `T_p f` for `N ≥ 4`.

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

variable {N : ℕ} [NeZero N] {k : ℤ} {p : ℕ} [NeZero p]
  {f g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}

/-- **The Hecke sum at `(ℂ / (ℤ z + ℤ), 1 / N)` is the classical Hecke operator.** If the avatar of
`f` is the modular form `F`, the Hecke sum of `f` there, divided by `(2 π i)ᵏ`, is `(T_p F)(z)`. -/
theorem IsWeakArithmeticForm.heckeSum_ofPoint_eq_heckeTNat (hp : p.Prime)
    (hf : IsWeakArithmeticForm k f) {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hF : analyticAvatar k f = F) (z : ℍ) :
    (2 * Real.pi * I) ^ (-k) * heckeSum p (fun X ↦ f (.of ℂ ℂ)
        (ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection X))
      ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ =
        heckeTNat k p F z := by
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
  · refine (congrArg _ (heckeSum_pointedWeierstrassCurve_of_dvd hp
      (hp.dvd_iff_not_coprime.mpr hpN) hs z hτ)).trans ?_
    rw [diamondOpNat_of_not_coprime k hpN]
    simp only [Function.comp_apply, LinearMap.zero_apply, FunLike.coe_zero,
      SlashAction.zero_slash, Pi.zero_apply, add_zero]
    ring

/-- Replacing the primitive root of unity by another changes the marking given by a point as a
diamond operator does. -/
private theorem exists_ofPoint_eq_ofPoint_units_smul
    {ζ ξ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X}
    (hζ : IsPrimitiveSection ζ) (hξ : IsPrimitiveSection ξ) :
    ∃ d : (ZMod N)ˣ, ∀ X : exactOrder ℂ N, ofPoint hξ X = ofPoint hζ (d • X) := by
  obtain ⟨j, hj, h⟩ := hξ.exists_eq_pow hζ
  refine ⟨ZMod.unitOfCoprime j hj, fun X ↦ ?_⟩
  obtain ⟨⟨W, P⟩, hX⟩ := X
  have hmem := (ZMod.unitOfCoprime j hj • (⟨⟨W, P⟩, hX⟩ : exactOrder ℂ N)).property
  have hval : ((ZMod.unitOfCoprime j hj • (⟨⟨W, P⟩, hX⟩ : exactOrder ℂ N) : exactOrder ℂ N) :
      PointedWeierstrassCurve ℂ) = ⟨W, j • P⟩ := by
    rw [val_units_smul_of_intCast_eq _ _ (n := j) (by simp)]
    exact mk_inj.mpr (natCast_zsmul _ _)
  rw [← ofPoint_eq_of_eq_pow hξ hζ h hX (hval ▸ hmem) rfl]
  exact congrArg _ (Subtype.ext hval.symm)

/-- **The analytic avatar intertwines the Hecke operators.** Let `f` and `g` be weak arithmetic
modular forms of weight `k`, and let the avatar of `f` be the modular form `F`. For a prime `p`, the
avatar of `g` is `T_p F` exactly when `g(E, P) = p⁻¹ ∑ f(E / Φ, π(P))` for every complex elliptic
curve `E` with a point `P` of exact order `N`, and every primitive root of unity used to turn points
into markings. -/
theorem IsWeakArithmeticForm.analyticAvatar_eq_heckeTNat_iff (hp : p.Prime)
    (hf : IsWeakArithmeticForm k f) (hg : IsWeakArithmeticForm k g)
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hF : analyticAvatar k f = F) :
    analyticAvatar k g = heckeTNat k p F ↔
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have hζ₀ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  refine ⟨fun h ζ hζ X ↦ ?_, fun h ↦ funext fun z ↦ ?_⟩
  · have hzero := (((hg.hasWeight (.of ℂ ℂ)).comp (ofPoint hζ₀)).sub (hasWeight_heckeSum p
      ((hf.hasWeight (.of ℂ ℂ)).comp (ofPoint hζ₀)))).eq_zero_of_pointedWeierstrassCurve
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

/-- **The Hecke operator `T_p` on arithmetic modular forms over `ℂ`**: for `N ≥ 4` and a prime `p`,
there is exactly one arithmetic modular form with values `p⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`. -/
theorem IsArithmeticForm.existsUnique_hecke (hN : 4 ≤ N) (hp : p.Prime)
    (hf : IsArithmeticForm k f) :
    ∃! g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A, IsArithmeticForm k g ∧
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  have hf' := hf.toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.isArithmeticForm_iff_exists_modularForm.mp hf
  obtain ⟨g, ⟨hg, hgF⟩, -⟩ :=
    ModularFormClass.existsUnique_isWeakArithmeticForm hN (heckeTNat k p F)
  refine ⟨g, ⟨hg.isArithmeticForm_iff_exists_modularForm.mpr ⟨_, hgF.symm⟩,
    (hf'.analyticAvatar_eq_heckeTNat_iff hp hg hF.symm).mp hgF⟩, fun g' ⟨hg', h⟩ ↦ ?_⟩
  exact hg'.toIsWeakArithmeticForm.eq_of_analyticAvatar_eq hN hg
    (((hf'.analyticAvatar_eq_heckeTNat_iff hp hg'.toIsWeakArithmeticForm hF.symm).mpr h).trans
      hgF.symm)

/-- **The Hecke operator `T_p` on arithmetic cusp forms over `ℂ`**: for `N ≥ 4` and a prime `p`,
there is exactly one arithmetic cusp form with values `p⁻¹ ∑ f(E / Φ, π(P))` over `ℂ`. -/
theorem IsArithmeticCuspForm.existsUnique_hecke (hN : 4 ≤ N) (hp : p.Prime)
    (hf : IsArithmeticCuspForm k f) :
    ∃! g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A, IsArithmeticCuspForm k g ∧
      ∀ {ζ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (mu (Spec (.of ℂ)) N).X} (hζ : IsPrimitiveSection ζ)
        (X : exactOrder ℂ N), g (.of ℂ ℂ) (ofPoint hζ X) =
          heckeSum p (fun Y ↦ f (.of ℂ ℂ) (ofPoint hζ Y)) X := by
  obtain ⟨g, ⟨hg, h⟩, huniq⟩ := hf.isArithmeticForm.existsUnique_hecke hN hp
  have hf' := hf.toIsWeakArithmeticForm
  obtain ⟨F, hF⟩ := hf'.isArithmeticCuspForm_iff_exists_cuspForm.mp hf
  have hF' : analyticAvatar k f = (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := hF.symm
  have hgF := (hf'.analyticAvatar_eq_heckeTNat_iff hp hg.toIsWeakArithmeticForm hF').mpr h
  rw [heckeTNat_coe_cuspForm] at hgF
  exact ⟨g, ⟨hg.toIsWeakArithmeticForm.isArithmeticCuspForm_iff_exists_cuspForm.mpr
    ⟨heckeTCuspNat k p F, hgF.symm⟩, h⟩, fun g' ⟨hg', h'⟩ ↦ huniq g' ⟨hg'.isArithmeticForm, h'⟩⟩

end TauCeti

end
