/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.Norm.Quadratic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Galois
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# The central scalar `c_w` of the Hecke elements at a split place

Let `E` be a CM field, `𝔸_f` its finite adeles, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with
rational multipliers (`TauCeti.unitarySimilitudes`) and `K₀ ⊆ E` an imaginary quadratic field. For
a finite place `w` of `E` and a unit `π` of `E_w`, let `x_w` be the finite idele of `E` with
component `π` at `w` and `1` elsewhere. The *central scalar* `c_w ∈ GL_n(𝔸_f)`
(`TauCeti.centralScalar`) is the scalar matrix of the conjugate of the norm `N_{E/K₀}(x_w)`,
read in the finite adeles of `E`. With `π` a uniformizer it is the central factor of the Hecke
elements `c_w^{-j} j_w(γᵀ)` at a split place `w`.

* `c_w` lies in `GU`. For every finite idele `y` of `K₀`, the scalar matrix `conj(y)·1`
  (`TauCeti.conjScalar`) satisfies `(conj(y)·1)* (conj(y)·1) = y conj(y)·1`, and
  `y conj(y) = N_{K₀/ℚ}(y)` (`TauCeti.finiteAdeleExtension_mul_star`, a product formula of the
  norm transferred from `K₀` to its finite adeles) is a finite idele of `ℚ`, that is a positive
  rational number times a unit of `Ô_ℚ`
  (`IsDedekindDomain.FiniteAdeleRing.exists_pos_eq_algebraMap_mul_integralAdeles`).
* `c_w` is central, and for integral `π` it is integral, and its component at `conj w` has
  valuation at most that of `π`: it is the conjugate of the image of the local norm
  `N_{E_w/K_{0,u}}(π)`, which `π` divides
  (`IsDedekindDomain.HeightOneSpectrum.exists_adicCompletionExtension_norm_eq_mul`).

## Main definitions

* `TauCeti.conjScalar`: the scalar matrix `conj(y)·1` of a finite idele `y` of `K₀`.
* `TauCeti.normUnitsOfAdicCompletion`: the norm `N_{E/K₀}(x_w)`.
* `TauCeti.centralScalar`: the central scalar `c_w`.

## Main results

* `TauCeti.conjScalar_mem_unitarySimilitudes`, `TauCeti.centralScalar_mem_unitarySimilitudes`:
  `conj(y)·1 ∈ GU` and `c_w ∈ GU`.
* `TauCeti.commute_centralScalar`: `c_w` is central.
* `TauCeti.star_finiteAdeleExtension_normUnitsOfAdicCompletion_mem_integralAdeles`: the entries
  of `c_w` are integral when `π` is.
* `TauCeti.valued_star_finiteAdeleExtension_normUnitsOfAdicCompletion_conjPlace_le`: for integral
  `π`, the component of `c_w` at `conj w` has valuation at most that of `π`.

## Attribution

Adapted from `New.Variety.uniformizerNorm` and `New.Variety.centralScalar` in
`src/Lib/Shimura/HeckeTower/HeckeData.lean`, and `New.Variety.mem_GU_centralScalar`,
`New.Variety.uniformizerNorm_mem_Ô` and `New.Variety.v_uniformizerNorm_lt_one` in
`src/Lib/Shimura/HeckeTower/Model.lean`, of the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

variable (E) in
/-- **Finite ideles of `ℚ` in a number field.** The image in `𝔸_{E,f}` of a finite idele of `ℚ`
becomes the image of an everywhere-integral unit `ε ∈ Ô_ℚ^×` after multiplication by a positive
rational number. -/
theorem exists_pos_algebraMap_mul_finiteAdeleExtension_eq (a : (𝔸ᶠ[ℚ])ˣ) :
    ∃ c : ℚ, 0 < c ∧ ∃ ε : (integralAdeles ℤ ℚ)ˣ,
      algebraMap E 𝔸ᶠ[E] c * finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E a = zhatUnitsMap E ε := by
  -- pass from the finite adeles of `ℚ` over `𝓞 ℚ` to those over `ℤ` along `𝓞 ℚ ≃ ℤ`
  let : Algebra (𝓞 ℚ) ℤ := Rat.ringOfIntegersEquiv.toRingHom.toAlgebra
  have : IsScalarTower (𝓞 ℚ) ℤ ℚ := .of_algebraMap_eq fun x ↦ by
    simp [RingHom.algebraMap_toAlgebra, Rat.ringOfIntegersEquiv_apply_coe]
  have : Algebra.IsIntegral (𝓞 ℚ) ℤ :=
    .of_surjective (Algebra.ofId (𝓞 ℚ) ℤ) Rat.ringOfIntegersEquiv.surjective
  obtain ⟨q, hq, ε, hb⟩ := exists_pos_eq_algebraMap_mul_integralAdeles
    (Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ ℤ ℚ).toMonoidHom a)
  refine ⟨q⁻¹, inv_pos.2 hq, ε, ?_⟩
  have h : finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E a =
      finiteAdeleExtension ℤ ℚ (𝓞 E) E (algebraMap ℚ _ q * (ε : integralAdeles ℤ ℚ)) := by
    rw [← hb, ← finiteAdeleExtension_comp (𝓞 ℚ) ℚ ℤ ℚ (𝓞 E) E, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.comp_apply]
  rw [h, map_mul, finiteAdeleExtension_algebraMap, coe_zhatUnitsMap, ← mul_assoc,
    ← map_mul]
  simp [hq.ne']

variable [IsCMField E] {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

variable (E K₀) in
/-- **Norms of finite adeles of an imaginary quadratic subfield.** For an imaginary quadratic
field `K₀ ⊆ E` and a finite adele `y` of `K₀`, the product of `y` and its conjugate, read in the
finite adeles of `E`, is the image of the norm `N_{K₀/ℚ}(y)`. -/
theorem finiteAdeleExtension_mul_star [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    (y : 𝔸ᶠ[K₀]) :
    finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E y * star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E y) =
      finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E (GlobalNumberFields.finiteAdeleNorm ℚ K₀ y) := by
  -- the nontrivial automorphism of `K₀ / ℚ` is complex conjugation
  have hσ : ((complexConj K₀).restrictScalars ℚ : K₀ ≃ₐ[ℚ] K₀) ≠ 1 := fun h ↦
    complexConj_ne_one K₀ (AlgEquiv.ext fun x ↦ by simpa using DFunLike.congr_fun h x)
  rw [GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm_of_algebraMap_norm_eq_prod ℚ K₀ E
    ![RingEquiv.refl E, (complexConj E).toRingEquiv] fun x ↦ ?_, Fin.prod_univ_two]
  · simp [finiteAdeleEquiv_refl, ← finiteAdeleConj_def]
  · have h := congrArg (algebraMap K₀ E)
      (Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K₀ hσ x)
    rw [← IsScalarTower.algebraMap_apply, map_mul] at h
    simpa [Fin.prod_univ_two, complexConj_algebraMap] using h

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (E K₀ n) in
/-- The scalar matrix `conj(y)·1 ∈ GL_n(𝔸_{E,f})` of the conjugate of a finite idele `y` of a
subfield `K₀ ⊆ E`, read in the finite adeles of `E`. -/
def conjScalar : (𝔸ᶠ[K₀])ˣ →* GL n 𝔸ᶠ[E] :=
  (Matrix.GeneralLinearGroup.scalar n).comp (Units.map ((finiteAdeleConj E : 𝔸ᶠ[E] →+* 𝔸ᶠ[E]).comp
    (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E)).toMonoidHom)

@[simp]
theorem coe_conjScalar (y : (𝔸ᶠ[K₀])ˣ) :
    (conjScalar E K₀ n y : Matrix n n 𝔸ᶠ[E]) =
      Matrix.scalar n (star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E y)) := by
  simp [conjScalar]

/-- The scalar matrices `conjScalar E K₀ n y` are central in `GL_n(𝔸_{E,f})`. -/
theorem commute_conjScalar (y : (𝔸ᶠ[K₀])ˣ) (g : GL n 𝔸ᶠ[E]) : Commute (conjScalar E K₀ n y) g :=
  Matrix.GeneralLinearGroup.scalar_commute _ g

/-- **Scalars from an imaginary quadratic subfield are unitary similitudes.** For an imaginary
quadratic field `K₀ ⊆ E` and a finite idele `y` of `K₀`, the scalar matrix `conj(y)·1` lies in
`GU`: its multiplier `y · conj y = N_{K₀/ℚ}(y)` is a finite idele of `ℚ`. -/
theorem conjScalar_mem_unitarySimilitudes [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    (y : (𝔸ᶠ[K₀])ˣ) : conjScalar E K₀ n y ∈ unitarySimilitudes E n := by
  obtain ⟨c, hc, ε, h⟩ := exists_pos_algebraMap_mul_finiteAdeleExtension_eq E
    (Units.map (finiteAdeleNorm ℚ K₀) y)
  refine mem_unitarySimilitudes_iff.2 ⟨c, hc, ε, ?_⟩
  rw [Units.coe_map, ← finiteAdeleExtension_mul_star] at h
  rw [coe_conjScalar, ← h, Matrix.scalar_apply, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [mul_comm]
  · simp [hij]

/-! ### The central scalar at a finite place -/

open scoped AdicCompletionExtension

variable (K₀) in
/-- The norm `N_{E/K₀}(x_w)` of the finite idele `x_w` of `E` with component `π` at the finite
place `w` and `1` elsewhere. -/
def normUnitsOfAdicCompletion (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) :
    (𝔸ᶠ[K₀])ˣ :=
  Units.map (finiteAdeleNorm K₀ E) (unitsOfAdicCompletion E w π)

omit [IsCMField E] in
/-- The underlying finite adele of `N_{E/K₀}(x_w)` is the finite adele norm of `x_w`. -/
@[simp]
theorem coe_normUnitsOfAdicCompletion (w : HeightOneSpectrum (𝓞 E))
    (π : (w.adicCompletion E)ˣ) :
    (normUnitsOfAdicCompletion K₀ w π : 𝔸ᶠ[K₀]) =
      finiteAdeleNorm K₀ E (ofAdicCompletion E w (π : w.adicCompletion E)) := by
  rw [normUnitsOfAdicCompletion, Units.coe_map, coe_unitsOfAdicCompletion_apply]

omit [IsCMField E] in
/-- The component of `N_{E/K₀}(x_w)` at the place `u` of `K₀` below `w` is the local norm
`N_{E_w/K_{0,u}}(π)`. -/
theorem normUnitsOfAdicCompletion_apply_under (w : HeightOneSpectrum (𝓞 E))
    (π : (w.adicCompletion E)ˣ) :
    (normUnitsOfAdicCompletion K₀ w π : 𝔸ᶠ[K₀]) (w.under (𝓞 K₀)) =
      Algebra.norm ((w.under (𝓞 K₀)).adicCompletion K₀) (π : w.adicCompletion E) := by
  rw [coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply,
    finprod_eq_single _ ⟨w, inferInstance⟩ fun w' hw' ↦ by
      rw [ofAdicCompletion_apply_of_ne E (fun h ↦ hw' (Subtype.ext h)), map_one],
    ofAdicCompletion_apply_self]

omit [IsCMField E] in
/-- The component of `N_{E/K₀}(x_w)` at a place `u` of `K₀` other than the place below `w` is
`1`. -/
theorem normUnitsOfAdicCompletion_apply_of_ne {w : HeightOneSpectrum (𝓞 E)}
    {u : HeightOneSpectrum (𝓞 K₀)} (hu : u ≠ w.under (𝓞 K₀)) (π : (w.adicCompletion E)ˣ) :
    (normUnitsOfAdicCompletion K₀ w π : 𝔸ᶠ[K₀]) u = 1 := by
  rw [coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply]
  refine finprod_eq_one_of_forall_eq_one fun w' ↦ ?_
  -- no place above `u` is `w`, since `w` lies over the place below it
  have hw' : w'.val ≠ w := fun h ↦
    hu (HeightOneSpectrum.under_eq_iff_liesOver.2 (h ▸ w'.property)).symm
  rw [ofAdicCompletion_apply_of_ne E hw', map_one]

/-- For integral `π`, the conjugate of `N_{E/K₀}(x_w)`, read in `𝔸_{E,f}`, is integral. -/
theorem star_finiteAdeleExtension_normUnitsOfAdicCompletion_mem_integralAdeles
    {w : HeightOneSpectrum (𝓞 E)} {π : (w.adicCompletion E)ˣ}
    (hπ : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E) :
    star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E (normUnitsOfAdicCompletion K₀ w π)) ∈
      integralAdeles (𝓞 E) E := by
  rw [star_mem_integralAdeles_iff, mem_integralAdeles]
  intro u
  rw [finiteAdeleExtension_apply, coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply]
  refine HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers K₀ E
    (u.under (𝓞 K₀)) u
    ⟨_, finprod_norm_mem_adicCompletionIntegers K₀ E _ _ fun w' _ ↦ ?_⟩
  rcases eq_or_ne w' w with rfl | hw'
  · rwa [ofAdicCompletion_apply_self]
  · rw [ofAdicCompletion_apply_of_ne E hw']
    exact one_mem _

/-- For integral `π`, the component at `conj w` of the conjugate of `N_{E/K₀}(x_w)`, read in
`𝔸_{E,f}`, has valuation at most that of `π`. -/
theorem valued_star_finiteAdeleExtension_normUnitsOfAdicCompletion_conjPlace_le
    {w : HeightOneSpectrum (𝓞 E)} {π : (w.adicCompletion E)ˣ}
    (hπ : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E) :
    Valued.v ((star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E (normUnitsOfAdicCompletion K₀ w π)))
      w.conjPlace) ≤ Valued.v (π : w.adicCompletion E) := by
  obtain ⟨t, ht, h⟩ := HeightOneSpectrum.exists_adicCompletionExtension_norm_eq_mul
    (K := K₀) (w.under (𝓞 K₀)) w hπ
  rw [valued_star_apply, HeightOneSpectrum.conjPlace_conjPlace, finiteAdeleExtension_apply,
    normUnitsOfAdicCompletion_apply_under, h, map_mul]
  exact mul_le_of_le_one_right' ((HeightOneSpectrum.mem_adicCompletionIntegers ..).1 ht)

variable (E K₀ n) in
/-- **The central scalar `c_w`** at a finite place `w` of `E`, for a unit `π` of `E_w` (a
uniformizer in the applications) and a subfield `K₀ ⊆ E`: the scalar matrix of the conjugate of the
norm `N_{E/K₀}(x_w)` of the finite idele `x_w` with component `π` at `w` and `1` elsewhere. -/
def centralScalar (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) :
    GL n 𝔸ᶠ[E] :=
  conjScalar E K₀ n (normUnitsOfAdicCompletion K₀ w π)

theorem centralScalar_def (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) :
    centralScalar E K₀ n w π = conjScalar E K₀ n (normUnitsOfAdicCompletion K₀ w π) :=
  (rfl)

@[simp]
theorem coe_centralScalar (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) :
    (centralScalar E K₀ n w π : Matrix n n 𝔸ᶠ[E]) =
      Matrix.scalar n
        (star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E (normUnitsOfAdicCompletion K₀ w π))) := by
  rw [centralScalar_def, coe_conjScalar]

/-- `c_w` is central in `GL_n(𝔸_{E,f})`. -/
theorem commute_centralScalar (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ)
    (g : GL n 𝔸ᶠ[E]) : Commute (centralScalar E K₀ n w π) g :=
  commute_conjScalar _ g

/-- **`c_w` is a unitary similitude** for an imaginary quadratic field `K₀ ⊆ E`. -/
theorem centralScalar_mem_unitarySimilitudes [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] (w : HeightOneSpectrum (𝓞 E))
    (π : (w.adicCompletion E)ˣ) : centralScalar E K₀ n w π ∈ unitarySimilitudes E n :=
  conjScalar_mem_unitarySimilitudes _

end TauCeti
