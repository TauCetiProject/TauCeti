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

/-!
# The central scalar `c_w` of the Hecke elements at a split place

Let `E` be a CM field, `𝔸_f` its finite adeles, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with
rational multipliers (`TauCeti.unitarySimilitudes`) and `K₀ ⊆ E` an imaginary quadratic field. For
a finite place `w` of `E` and a unit `π` of `E_w`, let `x_w` be the finite idele of `E` with
component `π` at `w` and `1` elsewhere. The *central scalar* `c_w ∈ GL_n(𝔸_f)`
(`TauCeti.uniformizerScalar`) is the scalar matrix of the conjugate of the norm `N_{E/K₀}(x_w)`,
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
* `TauCeti.normIdele`: the norm `N_{E/K₀}(x_w)`.
* `TauCeti.uniformizerScalar`: the central scalar `c_w`.

## Main results

* `TauCeti.conjScalar_mem_unitarySimilitudes`, `TauCeti.uniformizerScalar_mem_unitarySimilitudes`:
  `conj(y)·1 ∈ GU` and `c_w ∈ GU`.
* `TauCeti.commute_uniformizerScalar`: `c_w` is central.
* `TauCeti.star_finiteAdeleExtension_normIdele_mem_integralAdeles`: the entries of `c_w` are
  integral when `π` is.
* `TauCeti.valued_star_finiteAdeleExtension_normIdele_conjPlace_le`: for integral `π`, the
  component of `c_w` at `conj w` has valuation at most that of `π`.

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

namespace IsDedekindDomain.FiniteAdeleRing

/-- **Finite ideles of `ℚ`**: every finite idele of `ℚ` is a positive rational number times an
everywhere-integral unit, `𝔸_{ℚ,f}^× = ℚ_{>0} · Ô_ℚ^×`. -/
theorem exists_pos_eq_algebraMap_mul_integralAdeles (a : (FiniteAdeleRing ℤ ℚ)ˣ) :
    ∃ q : ℚ, 0 < q ∧ ∃ ε : (integralAdeles ℤ ℚ)ˣ,
      (a : FiniteAdeleRing ℤ ℚ) = algebraMap ℚ _ q * (ε : integralAdeles ℤ ℚ) := by
  -- the class group of `ℤ` is trivial
  have ha : a ∈ integralUnits ℤ ℚ ⊔ (unitEmbedding ℤ ℚ).range := by
    rw [← ker_toClassGroup, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  obtain ⟨y, hy, _, ⟨q, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha
  rw [← range_units_map_val_eq_integralUnits] at hy
  obtain ⟨ε, rfl⟩ := hy
  -- replace `q` by `|q|`, moving the sign into `ε`
  rcases lt_or_gt_of_ne q.ne_zero with hq | hq
  · refine ⟨-q, neg_pos.2 hq, -ε, ?_⟩
    simp [mul_comm]
  · exact ⟨q, hq, ε, by simp [mul_comm]⟩

end IsDedekindDomain.FiniteAdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

open scoped AdicCompletionExtension

/-- **An integral element divides its norm.** For an extension `L / K` of number fields and a
finite place `w` of `L` over `v`, every `x ∈ 𝒪_w` divides in `𝒪_w` the image of its local norm
`N_{L_w/K_v}(x)`. -/
theorem exists_adicCompletionExtension_norm_eq_mul {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] {x : w.adicCompletion L}
    (hx : x ∈ w.adicCompletionIntegers L) :
    ∃ t ∈ w.adicCompletionIntegers L,
      adicCompletionExtension K L v w (Algebra.norm (v.adicCompletion K) x) = x * t := by
  have := adicCompletionIntegers_moduleFinite K L v w
  obtain ⟨t, ht⟩ := Algebra.dvd_algebraMap_intNorm_self (v.adicCompletionIntegers K)
    (w.adicCompletionIntegers L) ⟨x, hx⟩
  -- the norm of `x` is the image of its integral norm
  have h := Algebra.algebraMap_intNorm (A := v.adicCompletionIntegers K)
    (K := v.adicCompletion K) (L := w.adicCompletion L) (B := w.adicCompletionIntegers L) ⟨x, hx⟩
  -- the algebra map `𝒪_w → L_w` is the inclusion of the subring
  rw [show algebraMap (w.adicCompletionIntegers L) (w.adicCompletion L) ⟨x, hx⟩ = x from rfl] at h
  refine ⟨t, t.property, ?_⟩
  rw [← algebraMap_adicCompletionExtensionAlgebra, ← h, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (v.adicCompletionIntegers K) (w.adicCompletionIntegers L), ht]
  -- the coercion of a product in the subring `𝒪_w` is the product of the coercions
  rfl

end IsDedekindDomain.HeightOneSpectrum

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
    rw [← hb, ← finiteAdeleExtension_comp (𝓞 ℚ) ℚ ℤ ℚ (𝓞 E) E]
    -- the underlying adele of `Units.map f a` is `f a`, and the composite applies `f` first
    rfl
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
def normIdele (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) : (𝔸ᶠ[K₀])ˣ :=
  Units.map (finiteAdeleNorm K₀ E) (unitsOfAdicCompletion E w π)

omit [IsCMField E] in
/-- The component of `N_{E/K₀}(x_w)` at the place `u` of `K₀` below `w` is the local norm
`N_{E_w/K_{0,u}}(π)`. -/
theorem normIdele_apply_under (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) :
    (normIdele K₀ w π : 𝔸ᶠ[K₀]) (w.under (𝓞 K₀)) =
      Algebra.norm ((w.under (𝓞 K₀)).adicCompletion K₀) (π : w.adicCompletion E) := by
  rw [normIdele, Units.coe_map, coe_unitsOfAdicCompletion_apply,
    finiteAdeleNorm_apply, finprod_eq_single _ ⟨w, inferInstance⟩ fun w' hw' ↦ by
      rw [ofAdicCompletion_apply_of_ne E (fun h ↦ hw' (Subtype.ext h)), map_one]]
  rw [ofAdicCompletion_apply_self]

/-- For integral `π`, the conjugate of `N_{E/K₀}(x_w)`, read in `𝔸_{E,f}`, is integral. -/
theorem star_finiteAdeleExtension_normIdele_mem_integralAdeles {w : HeightOneSpectrum (𝓞 E)}
    {π : (w.adicCompletion E)ˣ} (hπ : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E) :
    star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E (normIdele K₀ w π)) ∈
      integralAdeles (𝓞 E) E := by
  rw [star_mem_integralAdeles_iff, mem_integralAdeles]
  intro u
  rw [finiteAdeleExtension_apply, normIdele, Units.coe_map, finiteAdeleNorm_apply]
  refine HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers K₀ E
    (u.under (𝓞 K₀)) u
    ⟨_, finprod_norm_mem_adicCompletionIntegers K₀ E _ _ fun w' _ ↦ ?_⟩
  rcases eq_or_ne w' w with rfl | hw'
  · rwa [coe_unitsOfAdicCompletion_apply, ofAdicCompletion_apply_self]
  · rw [coe_unitsOfAdicCompletion_apply, ofAdicCompletion_apply_of_ne E hw']
    exact one_mem _

/-- For integral `π`, the component at `conj w` of the conjugate of `N_{E/K₀}(x_w)`, read in
`𝔸_{E,f}`, has valuation at most that of `π`. -/
theorem valued_star_finiteAdeleExtension_normIdele_conjPlace_le {w : HeightOneSpectrum (𝓞 E)}
    {π : (w.adicCompletion E)ˣ} (hπ : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E) :
    Valued.v ((star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E (normIdele K₀ w π)))
      w.conjPlace) ≤ Valued.v (π : w.adicCompletion E) := by
  obtain ⟨t, ht, h⟩ := HeightOneSpectrum.exists_adicCompletionExtension_norm_eq_mul
    (w.under (𝓞 K₀)) w hπ
  rw [valued_star_apply, HeightOneSpectrum.conjPlace_conjPlace, finiteAdeleExtension_apply,
    normIdele_apply_under, h, map_mul]
  exact mul_le_of_le_one_right' ((HeightOneSpectrum.mem_adicCompletionIntegers ..).1 ht)

variable (E K₀ n) in
/-- **The central scalar `c_w`** at a finite place `w` of `E`, for a unit `π` of `E_w` (a
uniformizer in the applications) and a subfield `K₀ ⊆ E`: the scalar matrix of the conjugate of the
norm `N_{E/K₀}(x_w)` of the finite idele `x_w` with component `π` at `w` and `1` elsewhere. -/
def uniformizerScalar (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) :
    GL n 𝔸ᶠ[E] :=
  conjScalar E K₀ n (normIdele K₀ w π)

theorem coe_uniformizerScalar (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) :
    (uniformizerScalar E K₀ n w π : Matrix n n 𝔸ᶠ[E]) =
      Matrix.scalar n (star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E (normIdele K₀ w π))) :=
  coe_conjScalar _

/-- `c_w` is central in `GL_n(𝔸_{E,f})`. -/
theorem commute_uniformizerScalar (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ)
    (g : GL n 𝔸ᶠ[E]) : Commute (uniformizerScalar E K₀ n w π) g :=
  commute_conjScalar _ g

/-- **`c_w` is a unitary similitude** for an imaginary quadratic field `K₀ ⊆ E`. -/
theorem uniformizerScalar_mem_unitarySimilitudes [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] (w : HeightOneSpectrum (𝓞 E))
    (π : (w.adicCompletion E)ˣ) : uniformizerScalar E K₀ n w π ∈ unitarySimilitudes E n :=
  conjScalar_mem_unitarySimilitudes _

end TauCeti
