/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Tau
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.CentralScalar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Multiplier
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass.MulVec

/-!
# The Hecke elements at a split place on the classes of `(𝔸_f/Ô)ⁿ`

Let `E` be a CM field, `K₀ ⊆ E` an imaginary quadratic field, `w` a finite place of `E` with
`conj w ≠ w` and `g = c_w^{-j} j_w(γᵀ)` the Hecke element (`TauCeti.heckeElement`) of the image `γ`
of an integral matrix `A` over `𝒪_w` that divides a uniformizer, with `j > 0`, or `j = 0` and the
reduction `Ā` injective. Its inverse has integral entries,
so it acts on the classes `[z] ∈ (𝔸_f/Ô)ⁿ` of the vectors `z ∈ 𝔸_fⁿ`, which are the torsion points
of the abelian varieties in the Shimura variety. This file describes the action.

* If `w` is safe for the ideal `𝔑`, then `[g⁻¹ z] = [z]` for all classes killed by `𝔑`: at the
  places containing `𝔑` the component of `g` is `1`.
* The classes with `[g⁻¹ z] = 0` are killed by `q ^ j`, where `q` is the norm of `w`, because
  `q ^ j g* g` is a unit of `Ô_ℚ`.
* If moreover `[z]` is killed by a power of an integer `x` of `K₀` that lies in `w` and whose
  conjugate does not, then `[z]` is killed by `w`.

## Main results

* `TauCeti.map_proj_inv_heckeElement_of_ne`: the components of `g⁻¹` at the places other than `w`
  that do not lie above the conjugate of the place of `K₀` below `w` are `1`.
* `TauCeti.mk_comp_inv_heckeElement_mulVec_eq_self`: `g⁻¹` fixes the classes killed by `𝔑`.
* `TauCeti.absNorm_pow_nsmul_mk_comp_eq_zero`: `q ^ j` kills the classes killed by `g⁻¹`.
* `TauCeti.mk_comp_mem_torsionBySet_of_pow_smul_eq_zero`: classes killed by `g⁻¹` and by a power
  of `x` are killed by `w`.

## Attribution

Adapted from `New.Variety.invHeckeIsogeny_inv_mulVec_of_ne`,
`New.Variety.torsionClass_inv_mulVec_eq_of_mem_levelTorsion`,
`New.Variety.q_pow_smul_torsionClass_eq_zero`,
and `New.Variety.mem_torsionBySet_of_pow_smul_eq_zero_of_torsionClass_inv_mulVec_eq_zero` in
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean`, of the Riemann Hypothesis project of the
Lean community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
  NumberField NumberField.IsCMField TauCeti.finiteAdelicUnitaryGroup TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}

/-! ### Similitudes with a natural multiplier -/

/-- Let `g ∈ GL_n(𝔸_f)` have integral inverse and satisfy `N g* g = ε` for a natural number `N` and
a unit `ε` of `Ô_ℚ`. If the class of `g⁻¹ z` in `(𝔸_f/Ô)ⁿ` vanishes, then `N` kills the class of
`z`: `N z = (g⁻¹)* ε g⁻¹ z`. -/
theorem nsmul_mk_comp_eq_zero_of_smul_star_mul_self_eq {g : GL ι 𝔸ᶠ[E]}
    (hg : ∀ i j, (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E) {N : ℕ}
    {ε : (integralAdeles ℤ ℚ)ˣ}
    (h : algebraMap E 𝔸ᶠ[E] (N : ℚ) • (star (g : Matrix ι ι 𝔸ᶠ[E]) * g) =
      (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1) {z : ι → 𝔸ᶠ[E]}
    (hz : Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘
      ((↑g⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) = 0) :
    N • (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘ z) = 0 := by
  -- `N = (g⁻¹)* ε g⁻¹`
  have hN : (N : 𝔸ᶠ[E]) • (1 : Matrix ι ι 𝔸ᶠ[E]) =
      (star (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * ((zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1)) *
        (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[E]) := by
    have hs : star (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * star (g : Matrix ι ι 𝔸ᶠ[E]) = 1 := by
      rw [← star_mul, Units.mul_inv, star_one]
    rw [← h, Matrix.mul_smul, ← Matrix.mul_assoc, hs, Matrix.one_mul, Matrix.smul_mul,
      Units.mul_inv]
    simp
  have hint (i j : ι) : (star (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * ((zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1)) i j ∈
      integralAdeles (𝓞 E) E := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, star_apply]
    exact mul_mem (zhatUnitsMap_mem_integralAdeles ε) (star_mem_integralAdeles_iff.2 (hg j i))
  have h₁ := mk_comp_eq_zero_iff.1 (mk_comp_mulVec_eq_zero hint hz)
  rw [mulVec_mulVec, ← hN] at h₁
  refine nsmul_mk_comp_eq_zero_iff.2 fun i ↦ ?_
  simpa [smul_mulVec] using h₁ i

/-! ### The components of the Hecke elements away from `w` -/

/-- **The Hecke element at `w` is trivial away from `w` and the places above the conjugate of the
place of `K₀` below `w`.** The component of
`(c_w^{-j} j_w(γᵀ))⁻¹` at a finite place `u ≠ w` is `1` when the place of `K₀` below `u` is not the
conjugate of the one below `w`. -/
theorem map_proj_inv_heckeElement_of_ne [IsCMField K₀] (hw : w.conjPlace ≠ w)
    {u : HeightOneSpectrum (𝓞 E)} (hu : u ≠ w)
    (hu' : u.under (𝓞 K₀) ≠ (w.under (𝓞 K₀)).conjPlace) (π : (w.adicCompletion E)ˣ) (j : ℕ)
    (γ : GL ι (w.adicCompletion E)) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E u : 𝔸ᶠ[E] →+* u.adicCompletion E)
      (heckeElement K₀ hw π j γ)⁻¹ = 1 := by
  have h₁ : u.conjPlace.under (𝓞 K₀) ≠ w.under (𝓞 K₀) := fun h ↦
    hu' (by rw [← h, under_conjPlace_eq_conjPlace_under, conjPlace_conjPlace])
  have h₂ : u ≠ w.conjPlace := fun h ↦ hu' (by rw [h, under_conjPlace_eq_conjPlace_under])
  rw [inv_heckeElement, map_mul, map_pow, map_proj_centralScalar_of_under_ne h₁, one_pow, mul_one,
    ← proj_eq_map, proj_ofSplitPlace_of_ne hw hu h₂]

/-! ### The action on classes -/

section SafePlace

variable [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀] {ϖ : w.adicCompletionIntegers E}
  {π : (w.adicCompletion E)ˣ} {A B : Matrix ι ι (w.adicCompletionIntegers E)}
  {γ : GL ι (w.adicCompletion E)} {j : ℕ} {z : ι → 𝔸ᶠ[E]}

/-- **The Hecke elements at a safe place fix the classes killed by the level.** Let `conj w ≠ w`,
and let the ideal `𝔑` be contained neither in `w` nor in a place above the conjugate of the place
of `K₀` below `w`; for a place `w` safe for `𝔑` (`TauCeti.IsSafePlace`), these hypotheses are
`hs.conjPlace_ne`, `hs.not_le` and `hs.not_le_of_under_eq`. Let `g = c_w^{-j} j_w(γᵀ)` for `γ`
the image of an integral `A` with `A B = ϖ` for an integral `B`, and with `Ā` injective if
`j = 0`. If `𝔑` kills the class of `z` in `(𝔸_f/Ô)ⁿ`, then `g⁻¹ z` and `z` have the same class. -/
theorem mk_comp_inv_heckeElement_mulVec_eq_self (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ∀ v : HeightOneSpectrum (𝓞 E), v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace →
      ¬ 𝔑 ≤ v.asIdeal) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (hAB : A * B = ϖ • 1)
    (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ) (hj₀ : j = 0 → A.residueKer = ⊥)
    (hz : ∀ a ∈ 𝔑, a • (Submodule.Quotient.mk
      (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘ z) = 0) :
    Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘
        ((↑(heckeElement K₀ hw π j γ)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) =
      Submodule.Quotient.mk ∘ z := by
  refine mk_comp_mulVec_eq_self (mem_unitarySimilitudesPlus_iff.1
    (heckeElement_mem_unitarySimilitudesPlus hw hπ hAB hγ hj₀)).2 fun u ↦ ?_
  by_cases hu : 𝔑 ≤ u.asIdeal
  · -- a place containing `𝔑` is neither `w` nor above the conjugate of the place below `w`
    have h := congrArg Units.val (map_proj_inv_heckeElement_of_ne hw (fun h ↦ h𝔑 (h ▸ hu))
      (fun h ↦ h𝔑' u h hu) π j γ)
    simp only [GeneralLinearGroup.val_map_apply, Units.val_one] at h
    exact Or.inl h
  · obtain ⟨a, ha, hau⟩ := not_le_iff_exists_mem_notMem.1 hu
    exact Or.inr (valued_apply_le_one_of_smul_mk_comp_eq_zero (hz a ha) hau)

/-- **`q ^ j` kills the classes killed by the Hecke element.** Let `g = c_w^{-j} j_w(γᵀ)` for `γ`
the image of an integral `A` with `A B = ϖ` for an integral `B`, a uniformizer `ϖ` of `𝒪_w`, and
with `Ā` injective if `j = 0`. If the class of `g⁻¹ z` in `(𝔸_f/Ô)ⁿ` vanishes, then `q ^ j`
kills the class of `z`, where `q` is the norm of `w`. -/
theorem absNorm_pow_nsmul_mk_comp_eq_zero (hw : w.conjPlace ≠ w) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (hAB : A * B = ϖ • 1)
    (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ) (hj₀ : j = 0 → A.residueKer = ⊥)
    (hz : Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘
      ((↑(heckeElement K₀ hw π j γ)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) = 0) :
    w.asIdeal.absNorm ^ j •
      (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘ z) = 0 := by
  obtain ⟨ε, hε⟩ := exists_smul_star_heckeElement_mul_self_eq (K₀ := K₀) hw
    (hπ ▸ w.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ) j γ
  exact nsmul_mk_comp_eq_zero_of_smul_star_mul_self_eq (mem_unitarySimilitudesPlus_iff.1
    (heckeElement_mem_unitarySimilitudesPlus hw hπ hAB hγ hj₀)).2 hε hz

omit [Algebra.IsQuadraticExtension ℚ K₀] in
/-- **A class killed by the Hecke element and by a power of `x` is killed by `w`.** Let the place
of `K₀` below `w` contain an integer `x` but not its conjugate, and let `g = c_w^{-j} j_w(γᵀ)`
for `γ` the image of an integral `A` with `A B = ϖ` for an integral `B`, a uniformizer `ϖ` of
`𝒪_w`. If the class of `g⁻¹ z` in `(𝔸_f/Ô)ⁿ` vanishes and `x ^ N` kills the class of `z`, then
`w` kills the class of `z`. -/
theorem mk_comp_mem_torsionBySet_of_pow_smul_eq_zero (hw : w.conjPlace ≠ w) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (hAB : A * B = ϖ • 1)
    (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ) {x : 𝓞 K₀}
    (hx : x ∈ (w.under (𝓞 K₀)).asIdeal)
    (hx' : ringOfIntegersComplexConj K₀ x ∉ (w.under (𝓞 K₀)).asIdeal) {N : ℕ}
    (hN : algebraMap (𝓞 K₀) (𝓞 E) x ^ N •
      (Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘ z) = 0)
    (hz : Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘
      ((↑(heckeElement K₀ hw π j γ)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) = 0) :
    Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles (𝓞 E) E)) ∘ z ∈
      Submodule.torsionBySet (𝓞 E) (ι → AdeleQuotient (𝓞 E) E) w.asIdeal := by
  -- the place `v` of `K₀` below `w` is split, as it contains `x` but not its conjugate
  have hv : (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀) := fun h ↦
    hx' (((w.under (𝓞 K₀)).ringOfIntegersComplexConj_mem_iff_of_conjPlace_eq h _).2 hx)
  -- `B γ = π`
  have hBA : B.map (algebraMap _ (w.adicCompletion E)) * (γ : Matrix ι ι _) =
      (π : w.adicCompletion E) • 1 := by
    have hϖ₀ : ϖ ∈ nonZeroDivisors (w.adicCompletionIntegers E) :=
      mem_nonZeroDivisors_of_ne_zero fun h ↦ π.ne_zero (by rw [← hπ, h, map_zero])
    rw [← hγ, ← hπ]
    exact Matrix.map_mul_eq_smul_one _ ((Matrix.mul_eq_smul_one_comm hϖ₀).1 hAB)
  -- the components of `g⁻¹ z` are integral
  have hint (i : ι) (u : HeightOneSpectrum (𝓞 E)) :
      Valued.v (((↑(GeneralLinearGroup.map (FiniteAdeleRing.proj E u : 𝔸ᶠ[E] →+* u.adicCompletion E)
        (heckeElement K₀ hw π j γ)⁻¹) : Matrix ι ι _) *ᵥ fun k ↦ z k u) i) ≤ 1 := by
    have h := mem_integralAdeles.1 (mk_comp_eq_zero_iff.1 hz i) u
    rw [mulVec_apply_apply, HeightOneSpectrum.mem_adicCompletionIntegers] at h
    simpa only [GeneralLinearGroup.val_map_apply, RingHom.coe_coe] using h
  refine (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨a, ha⟩ ↦
    smul_mk_comp_eq_zero_iff_intValuation_mul_le.2 fun i u ↦ ?_
  rcases eq_or_ne u w with rfl | hu
  · -- at `w`, `g⁻¹` is `γ`, so `π z = B γ z` is integral
    have h₂ := mul_mem_of_mul_eq_smul_of_mulVec_mem _ hBA (S := u.adicCompletionIntegers E)
      (fun i k ↦ by simp) (x := fun k ↦ z k u)
      (fun k ↦ (HeightOneSpectrum.mem_adicCompletionIntegers ..).2
        (by simpa only [map_proj_inv_heckeElement hw hv] using hint k u)) i
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, ← hπ,
      u.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ] at h₂
    refine le_trans (mul_le_mul_left ?_ _) h₂
    simpa using (u.intValuation_le_pow_iff_mem a 1).2 (by simpa using ha)
  · -- elsewhere `z` is integral
    refine mul_le_one (u.intValuation_le_one a) ?_
    by_cases hxu : algebraMap (𝓞 K₀) (𝓞 E) x ∈ u.asIdeal
    · -- `u` does not lie above `conj v`, which does not contain `x`; so `g⁻¹` is `1` at `u`
      have hu' : u.under (𝓞 K₀) ≠ (w.under (𝓞 K₀)).conjPlace := fun h ↦ by
        have hxu' : x ∈ (u.under (𝓞 K₀)).asIdeal := by
          rwa [under_asIdeal, Ideal.mem_comap]
        rw [h, mem_asIdeal_conjPlace_iff] at hxu'
        exact hx' hxu'
      have h₃ := hint i u
      rwa [map_proj_inv_heckeElement_of_ne hw hu hu', Units.val_one, one_mulVec] at h₃
    · exact valued_apply_le_one_of_smul_mk_comp_eq_zero hN
        (fun h ↦ hxu (u.isPrime.mem_of_pow_mem _ h)) i

end SafePlace

end TauCeti
