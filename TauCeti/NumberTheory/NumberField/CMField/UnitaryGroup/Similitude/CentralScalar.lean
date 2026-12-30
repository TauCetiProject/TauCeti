/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.LocalUnits
public import TauCeti.RingTheory.Norm.Quadratic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.QuadraticNorm
import TauCeti.NumberTheory.NumberField.Global.Adeles.ZhatUnits

/-!
# The central scalar `c_w` of the Hecke elements at a split place

Let `E` be a CM field, `𝔸_f` its finite adeles, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with
rational multipliers (`TauCeti.unitarySimilitudes`) and `K₀ ⊆ E` an imaginary quadratic field. For
a finite place `w` of `E` and a unit `π` of `E_w`, let `x_w` be the finite idele of `E` with
component `π` at `w` and `1` elsewhere. The *central scalar* `c_w ∈ GL_n(𝔸_f)`
(`TauCeti.centralScalar`) is the scalar matrix of the conjugate of the norm `N_{E/K₀}(x_w)`
(`TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion`), read in the finite adeles of `E`.
With `π` a uniformizer it is the central factor of the Hecke elements `c_w^{-j} j_w(γᵀ)` at a
split place `w`.

* `c_w` lies in `GU`. For every finite idele `y` of `K₀`, the scalar matrix `conj(y)·1`
  (`TauCeti.conjScalar`) satisfies `(conj(y)·1)* (conj(y)·1) = y conj(y)·1`, and
  `y conj(y) = N_{K₀/ℚ}(y)` (`TauCeti.finiteAdeleExtension_mul_star`) is a finite idele of `ℚ`,
  which in `𝔸_{E,f}` is a positive rational number times a unit of `Ô_ℚ`
  (`NumberField.exists_pos_algebraMap_mul_finiteAdeleExtension_eq`).
* `c_w` is central, and for integral `π` it is integral, and its component at `conj w` has
  valuation at most that of `π`. Both follow by conjugation from the same facts about
  `N_{E/K₀}(x_w)` itself, which hold for any extension of number fields: it is integral
  (`TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion_mem_integralAdeles`), and its component
  at `w` is the image of the local norm `N_{E_w/K_{0,u}}(π)`, which `π` divides
  (`TauCeti.GlobalNumberFields.valued_finiteAdeleExtension_normUnitsOfAdicCompletion_le`).

## Main definitions

* `TauCeti.conjScalar`: the scalar matrix `conj(y)·1` of a finite idele `y` of `K₀`.
* `TauCeti.centralScalar`: the central scalar `c_w`.

## Main results

* `TauCeti.star_conjScalar_mul_self`: `Y* Y = N_{K₀/ℚ}(y) • 1` for `Y = conj(y)·1`.
* `TauCeti.conjScalar_mem_unitarySimilitudes`, `TauCeti.centralScalar_mem_unitarySimilitudes`:
  `conj(y)·1 ∈ GU` and `c_w ∈ GU`.
* `TauCeti.commute_centralScalar`: `c_w` is central.
* `TauCeti.centralScalar_mul`: `c_w` is multiplicative in `π`.
* `TauCeti.centralScalar_mem_similitudePrincipalLevel`: for a unit `π` of `𝒪_w`, `c_w` lies in
  the principal level `K(𝔑)` when `𝔑` lies in no place above the conjugate of the place of `K₀`
  below `w`.
* `TauCeti.map_proj_centralScalar_of_under_ne`: the component of `c_w` at a finite place `u` is `1`
  unless `conj u` and `w` lie over the same place of `K₀`.
* `TauCeti.map_proj_centralScalar_self`: `c_w` is trivial at `w` when the place of `K₀` below `w`
  is split.
* `TauCeti.star_finiteAdeleExtension_normUnitsOfAdicCompletion_mem_integralAdeles`: the entries
  of `c_w` are integral when `π` is.
* `TauCeti.valued_star_finiteAdeleExtension_normUnitsOfAdicCompletion_conjPlace_le`: for integral
  `π`, the component of `c_w` at `conj w` has valuation at most that of `π`.

## Attribution

Adapted from `New.Variety.centralScalar` in `src/Lib/Shimura/HeckeTower/HeckeData.lean`, and
`New.Variety.mem_GU_centralScalar`, `New.Variety.uniformizerNorm_mem_Ô` and
`New.Variety.v_uniformizerNorm_lt_one` in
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

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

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

/-- For an imaginary quadratic field `K₀ ⊆ E` and a finite idele `y` of `K₀`, the scalar matrix
`Y = conj(y)·1` satisfies `Y* Y = N_{K₀/ℚ}(y) • 1`. -/
theorem star_conjScalar_mul_self [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    (y : (𝔸ᶠ[K₀])ˣ) :
    star (conjScalar E K₀ n y : Matrix n n 𝔸ᶠ[E]) * conjScalar E K₀ n y =
      finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E (finiteAdeleNorm ℚ K₀ y) • 1 := by
  rw [← finiteAdeleExtension_mul_star, coe_conjScalar, Matrix.scalar_apply,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [mul_comm]
  · simp [hij]

/-- **Scalars from an imaginary quadratic subfield are unitary similitudes.** For an imaginary
quadratic field `K₀ ⊆ E` and a finite idele `y` of `K₀`, the scalar matrix `conj(y)·1` lies in
`GU`: its multiplier `y · conj y = N_{K₀/ℚ}(y)` is a finite idele of `ℚ`. -/
theorem conjScalar_mem_unitarySimilitudes [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    (y : (𝔸ᶠ[K₀])ˣ) : conjScalar E K₀ n y ∈ unitarySimilitudes E n := by
  obtain ⟨c, hc, ε, h⟩ := exists_pos_algebraMap_mul_finiteAdeleExtension_eq E
    (Units.map (finiteAdeleNorm ℚ K₀) y)
  refine mem_unitarySimilitudes_iff.2 ⟨c, hc, ε, ?_⟩
  rw [star_conjScalar_mul_self, smul_smul, ← h, Units.coe_map]

/-! ### The central scalar at a finite place -/

open scoped AdicCompletionExtension

/-- For integral `π`, the conjugate of `N_{E/K₀}(x_w)`, read in `𝔸_{E,f}`, is integral. -/
theorem star_finiteAdeleExtension_normUnitsOfAdicCompletion_mem_integralAdeles
    {w : HeightOneSpectrum (𝓞 E)} {π : (w.adicCompletion E)ˣ}
    (hπ : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E) :
    star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E (normUnitsOfAdicCompletion K₀ w π)) ∈
      integralAdeles (𝓞 E) E := by
  have h := mem_integralAdeles.1 (normUnitsOfAdicCompletion_mem_integralAdeles (K := K₀) hπ)
  rw [star_mem_integralAdeles_iff, mem_integralAdeles]
  intro u
  rw [finiteAdeleExtension_apply]
  exact HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers K₀ E
    (u.under (𝓞 K₀)) u ⟨_, h _⟩

/-- For integral `π`, the component at `conj w` of the conjugate of `N_{E/K₀}(x_w)`, read in
`𝔸_{E,f}`, has valuation at most that of `π`. -/
theorem valued_star_finiteAdeleExtension_normUnitsOfAdicCompletion_conjPlace_le
    {w : HeightOneSpectrum (𝓞 E)} {π : (w.adicCompletion E)ˣ}
    (hπ : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E) :
    Valued.v ((star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E (normUnitsOfAdicCompletion K₀ w π)))
      w.conjPlace) ≤ Valued.v (π : w.adicCompletion E) := by
  rw [valued_star_apply, HeightOneSpectrum.conjPlace_conjPlace]
  exact valued_finiteAdeleExtension_normUnitsOfAdicCompletion_le hπ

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

/-- `c_w` is multiplicative in `π`. -/
theorem centralScalar_mul (w : HeightOneSpectrum (𝓞 E)) (π π' : (w.adicCompletion E)ˣ) :
    centralScalar E K₀ n w (π * π') = centralScalar E K₀ n w π * centralScalar E K₀ n w π' := by
  simp only [centralScalar_def, normUnitsOfAdicCompletion_mul, map_mul]

/-- The central scalar of `π⁻¹` is `c_w⁻¹`. -/
theorem centralScalar_inv (w : HeightOneSpectrum (𝓞 E)) (π : (w.adicCompletion E)ˣ) :
    centralScalar E K₀ n w π⁻¹ = (centralScalar E K₀ n w π)⁻¹ := by
  simpa only [MonoidHom.mk'_apply] using
    map_inv (MonoidHom.mk' (centralScalar E K₀ n w) (centralScalar_mul w)) π

/-- The component of `c_w` at a finite place `u` is `1` when the place of `K₀` below `conj u` is not
the one below `w`. -/
theorem map_proj_centralScalar_of_under_ne {w u : HeightOneSpectrum (𝓞 E)}
    (hu : u.conjPlace.under (𝓞 K₀) ≠ w.under (𝓞 K₀)) (π : (w.adicCompletion E)ˣ) :
    Matrix.GeneralLinearGroup.map (FiniteAdeleRing.proj E u : 𝔸ᶠ[E] →+* u.adicCompletion E)
      (centralScalar E K₀ n w π) = 1 := by
  have hv (x : E) : u.valuation E ((complexConj E).toRingEquiv x) = u.conjPlace.valuation E x :=
    HeightOneSpectrum.valuation_complexConj u x
  have h₁ : (star (finiteAdeleExtension (𝓞 K₀) K₀ (𝓞 E) E
      (normUnitsOfAdicCompletion K₀ w π))) u = 1 := by
    rw [star_apply_eq_adicCompletionCongr hv, finiteAdeleExtension_apply,
      normUnitsOfAdicCompletion_apply_of_ne hu, map_one, map_one]
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_map_apply, coe_centralScalar, Units.val_one,
    Matrix.scalar_apply, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_one]
  simp only [RingHom.coe_coe, FiniteAdeleRing.proj_apply, h₁]

/-- **`c_w` is trivial at `w`** when the place `u` of `K₀` below `w` is split: the place of `K₀`
below `conj w` is then `conj u ≠ u`. -/
theorem map_proj_centralScalar_self [IsCMField K₀] {w : HeightOneSpectrum (𝓞 E)}
    (hu : (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀)) (π : (w.adicCompletion E)ˣ) :
    Matrix.GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
      (centralScalar E K₀ n w π) = 1 :=
  map_proj_centralScalar_of_under_ne
    (by rwa [HeightOneSpectrum.under_conjPlace_eq_conjPlace_under]) π

/-- **`c_w` is a unitary similitude** for an imaginary quadratic field `K₀ ⊆ E`. -/
theorem centralScalar_mem_unitarySimilitudes [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] (w : HeightOneSpectrum (𝓞 E))
    (π : (w.adicCompletion E)ˣ) : centralScalar E K₀ n w π ∈ unitarySimilitudes E n :=
  conjScalar_mem_unitarySimilitudes _

/-- **The central scalar of a unit of `𝒪_w` lies in `K(𝔑)`** when `𝔑` lies in no place of `E` above
the conjugate of the place of `K₀` below `w`, for an imaginary quadratic field `K₀ ⊆ E`: these are
the only places at which `c_w` is not trivial. -/
theorem centralScalar_mem_similitudePrincipalLevel [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] {w : HeightOneSpectrum (𝓞 E)} {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ∀ v : HeightOneSpectrum (𝓞 E),
      v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace → ¬ 𝔑 ≤ v.asIdeal)
    {π : (w.adicCompletion E)ˣ} (hπ : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E)
    (hπ' : (↑π⁻¹ : w.adicCompletion E) ∈ w.adicCompletionIntegers E) :
    centralScalar E K₀ n w π ∈ similitudePrincipalLevel E n 𝔑 := by
  have hint {π : (w.adicCompletion E)ˣ}
      (hπ : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E) (i j : n) :
      (centralScalar E K₀ n w π : Matrix n n 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E := by
    rw [coe_centralScalar, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact star_finiteAdeleExtension_normUnitsOfAdicCompletion_mem_integralAdeles hπ
    · exact zero_mem _
  refine mem_similitudePrincipalLevel_iff_forall.2 ⟨centralScalar_mem_unitarySimilitudes w π,
    hint hπ, fun i j ↦ ?_, fun i j ↦ mem_completedIdeal_iff_forall_valued_le.2
      fun v k hk hle ↦ ?_⟩
  · rw [← centralScalar_inv]
    exact hint hπ' i j
  · -- `𝔑 ⊆ v`, so `v` does not lie above the conjugate of the place below `w`
    have hv : v.conjPlace.under (𝓞 K₀) ≠ w.under (𝓞 K₀) := fun h ↦
      h𝔑 v (by rw [← h, HeightOneSpectrum.under_conjPlace_eq_conjPlace_under,
        HeightOneSpectrum.conjPlace_conjPlace]) (hle.trans (Ideal.pow_le_self hk.ne'))
    have h₁ := congrArg (fun g : GL n (v.adicCompletion E) ↦
      (g : Matrix n n (v.adicCompletion E)) i j)
      (map_proj_centralScalar_of_under_ne (K₀ := K₀) (n := n) hv π)
    have h₂ : (centralScalar E K₀ n w π : Matrix n n 𝔸ᶠ[E]) i j v =
        (1 : Matrix n n (v.adicCompletion E)) i j := by simpa using h₁
    simp only [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, h₂, Matrix.one_apply]
    split <;> simp

end TauCeti
