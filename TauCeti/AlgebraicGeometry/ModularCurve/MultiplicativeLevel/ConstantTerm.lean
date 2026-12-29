/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Constant terms of arithmetic modular forms at the cusps

Let `L` be a field which contains a primitive `N`-th root of unity `ζ`. The **Tate expansion** at
`γ ∈ SL₂(ℤ)` of a weak arithmetic modular form `f` of weight `k` on `Γ₁(N)`, over a ring `R` of
which `L` is an algebra, is its value at the marked Tate curve
`TauCeti.cuspTateMarkedCurve hζ γ`, a Laurent series over `L` in `X = q ^ (1 / N)`. It depends on
the representative `γ` of the cusp `γ ∞` in the same way as the `q`-expansions of a modular form:

* it does not change under left multiplication by `Γ₁(N)`;
* replacing `γ` by `γ T ^ n` substitutes `ζ ^ n X` for `X`;
* replacing `γ` by `-γ` multiplies it by `(-1) ^ k`.

It is a Laurent series in the parameter `q ^ (1 / w) = X ^ gcd (c, N)` of the cusp, for the lower
left entry `c` of `γ` and `w = N / gcd (c, N)`. An extension of `L` extends its coefficients.

For the arithmetic modular forms over a subfield `K` of `L` the constant coefficient is a `K`-linear
map `TauCeti.arithmeticConstantTermAt hζ γ` to `L`, which depends only on the cusp up to the sign
`(±1) ^ k`. **The arithmetic cusp forms are the common kernel of these maps**, and it is enough to
take one representative of every cusp. A cusp may be left out if all constant terms vanish there, as
they do for `2 ≠ 0` in odd weight if `Γ₁(N)` contains some `-γ T ^ n γ⁻¹`. So the
arithmetic cusp forms have finite codimension, at most the number of cusps if `ζ ∈ K`.

## Main declarations

* `TauCeti.IsWeakArithmeticForm.apply_cuspTateMarkedCurve_mul_T_zpow`,
  `TauCeti.IsWeakArithmeticForm.apply_cuspTateMarkedCurve_neg`: the Tate expansions at other
  representatives of a cusp.
* `TauCeti.IsWeakArithmeticForm.rescale_apply_cuspTateMarkedCurve_of_mem_Gamma1`,
  `TauCeti.IsWeakArithmeticForm.rescale_apply_cuspTateMarkedCurve_of_neg_mem_Gamma1`: the action of
  the stabilizer of a cusp on the Tate expansion.
* `TauCeti.IsWeakArithmeticForm.apply_cuspTateMarkedCurve_mem_range_expand`: the Tate expansion at a
  cusp is a Laurent series in the parameter of the cusp.
* `TauCeti.IsWeakArithmeticForm.apply_cuspTateMarkedCurve_map`: extension of the splitting field.
* `TauCeti.arithmeticConstantTermAt`: the constant term at a cusp.
* `TauCeti.exists_arithmeticConstantTermAt_eq_zpow_mul_of_cuspOrbitOfSL2Z_eq`: its dependence on the
  representative of the cusp.
* `TauCeti.arithmeticConstantTermAt_eq_zero_of_odd`: its vanishing at irregular cusps.
* `TauCeti.mem_arithmeticCuspForms_iff_arithmeticConstantTermAt_eq_zero`,
  `TauCeti.ker_pi_arithmeticConstantTermAt`: the cusp forms are the common kernel.
* `TauCeti.finite_quotient_arithmeticCuspForms`,
  `TauCeti.finrank_quotient_arithmeticCuspForms_le`: the bound on the codimension.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Math. 228,
  Springer, 2005, §§3.2, 3.8.
-/

public section

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.LaurentSeries
open scoped LaurentSeries PowerSeries MatrixGroups

universe u

namespace TauCeti

variable {N : ℕ} [NeZero N] {k l : ℤ} {L : Type u} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ N)

/-! ### The Tate expansions at the cusps -/

namespace IsWeakArithmeticForm

variable {R : Type u} [CommRing R] [Algebra R L]
  {f : ∀ A : CommAlgCat.{u} R, MuMarkedWeierstrassCurve A N → A}
  (hf : IsWeakArithmeticForm k f) (γ : SL(2, ℤ))

include hf

/-- **Extension of the splitting field.** An embedding `σ` of fields over `R` carries the
coefficients of the Tate expansion at `γ` for `ζ` to those of the one for `σ ζ`. -/
theorem apply_cuspTateMarkedCurve_map {L' : Type u} [Field L'] [Algebra R L'] (σ : L →ₐ[R] L') :
    f (.of R L'⸨X⸩) (cuspTateMarkedCurve (hζ.map_of_injective (σ : L →+* L').injective) γ) =
      HahnSeries.mapRingHom (σ : L →+* L') (f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ)) := by
  rw [← map_cuspTateMarkedCurve, hf.apply_map_mapRingHom]

/-- **Translations at a cusp.** The Tate expansion at `γ T ^ n` arises from the one at `γ` by
substituting `ζ ^ n X` for `X`. -/
theorem apply_cuspTateMarkedCurve_mul_T_zpow (n : ℤ) :
    f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ (γ * ModularGroup.T ^ n)) =
      rescale ((hζ.toRootsOfUnity : Lˣ) ^ n) (f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ)) := by
  rw [← map_rescale_cuspTateMarkedCurve]
  exact hf.apply_map_of_comp_algebraMap _
    (RingHom.ext fun a ↦ by simp [algebraMap_eq_C_comp, -map_zpow]) _

/-- The Tate expansion at `-γ` is `(-1) ^ k` times the one at `γ`. -/
theorem apply_cuspTateMarkedCurve_neg :
    f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ (-γ)) =
      (-1) ^ k * f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ) := by
  rw [cuspTateMarkedCurve_neg, hf.apply_neg_one_smul]
  simp

variable {γ} in
/-- **The stabilizer of a cusp.** If `Γ₁(N)` contains `γ T ^ n γ⁻¹`, the Tate expansion at `γ` is
fixed by the substitution `X ↦ ζ ^ n X`. -/
theorem rescale_apply_cuspTateMarkedCurve_of_mem_Gamma1 {n : ℤ}
    (hn : γ * ModularGroup.T ^ n * γ⁻¹ ∈ Gamma1 N) :
    rescale ((hζ.toRootsOfUnity : Lˣ) ^ n) (f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ)) =
      f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ) := by
  rw [← hf.apply_cuspTateMarkedCurve_mul_T_zpow, ← inv_mul_cancel_right (γ * _) γ,
    cuspTateMarkedCurve_mul_left_of_mem_Gamma1 hζ hn]

variable {γ} in
/-- **The stabilizer of an irregular cusp.** If `Γ₁(N)` contains `-γ T ^ n γ⁻¹`, the substitution
`X ↦ ζ ^ n X` multiplies the Tate expansion at `γ` by `(-1) ^ k`. -/
theorem rescale_apply_cuspTateMarkedCurve_of_neg_mem_Gamma1 {n : ℤ}
    (hn : -(γ * ModularGroup.T ^ n * γ⁻¹) ∈ Gamma1 N) :
    rescale ((hζ.toRootsOfUnity : Lˣ) ^ n) (f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ)) =
      (-1) ^ k * f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ) := by
  rw [← hf.apply_cuspTateMarkedCurve_mul_T_zpow, ← hf.apply_cuspTateMarkedCurve_neg,
    ← cuspTateMarkedCurve_mul_left_of_mem_Gamma1 hζ hn (-γ), neg_mul_neg, inv_mul_cancel_right]

variable {γ} in
/-- **The parameter of a cusp.** If `n` divides `N` and the lower left entry of `γ`, the Tate
expansion at `γ` is a Laurent series in `X ^ n`. For `n = gcd (c, N)` this is the parameter
`q ^ (1 / w)` of the cusp, where `w = N / gcd (c, N)`. -/
theorem apply_cuspTateMarkedCurve_mem_range_expand {n : ℕ+} (hn : (n : ℕ) ∣ N)
    (hc : (n : ℤ) ∣ γ 1 0) :
    f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ) ∈ (_root_.LaurentSeries.expand L n).range := by
  obtain ⟨M, hM⟩ := hn
  obtain ⟨b, hb⟩ := hc
  have : NeZero M := ⟨fun h ↦ NeZero.ne N (by rw [hM, h, mul_zero])⟩
  rw [← map_expand_tateMarkedCurve_eq_cuspTateMarkedCurve hζ hM.symm hb]
  exact ⟨_, (hf.apply_map (A := .of R L⸨X⸩) (B := .of R L⸨X⸩)
    ((_root_.LaurentSeries.expand L n).restrictScalars R) _).symm⟩

/-- The exponents of `X` in the Tate expansion at `γ` are multiples of `gcd (c, N)`, for the lower
left entry `c` of `γ`. -/
theorem coeff_apply_cuspTateMarkedCurve_eq_zero {m : ℤ} (hm : ¬ (Int.gcd (γ 1 0) N : ℤ) ∣ m) :
    (f (.of R L⸨X⸩) (cuspTateMarkedCurve hζ γ)).coeff m = 0 := by
  have hpos : 0 < Int.gcd (γ 1 0) N :=
    Int.gcd_pos_of_ne_zero_right _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have h := (_root_.LaurentSeries.mem_range_expand_iff ⟨_, hpos⟩).mp
    (hf.apply_cuspTateMarkedCurve_mem_range_expand hζ (n := ⟨_, hpos⟩)
      (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)) (Int.gcd_dvd_left _ _)) m
  exact not_not.mp fun h0 ↦ hm (h h0)

end IsWeakArithmeticForm

/-! ### The constant terms -/

variable {K : Type u} [Field K] [NeZero (N : K)] [Algebra K L] (γ : SL(2, ℤ))

/-- **The constant term of an arithmetic modular form at the cusp of `γ`**: the constant coefficient
of its Tate expansion at `γ`, for the primitive `N`-th root of unity `ζ` in the field `L` over
`K`. -/
noncomputable def arithmeticConstantTermAt : arithmeticForms K N k →ₗ[K] L where
  toFun f := (f.val (.of K L⸨X⸩) (cuspTateMarkedCurve hζ γ)).coeff 0
  map_add' _ _ := rfl
  map_smul' a f := by
    rw [Submodule.coe_smul, smul_apply_laurentSeries, HahnSeries.coeff_smul, RingHom.id_apply]

/-- The defining formula of the constant term. -/
theorem arithmeticConstantTermAt_apply (f : arithmeticForms K N k) :
    arithmeticConstantTermAt hζ γ f =
      (f.val (.of K L⸨X⸩) (cuspTateMarkedCurve hζ γ)).coeff 0 := (rfl)

/-- The Tate expansion of an arithmetic modular form at `γ` is a power series, and its constant
coefficient is the constant term at `γ`. -/
theorem exists_coe_eq_apply_cuspTateMarkedCurve (f : arithmeticForms K N k) :
    ∃ p : L⟦X⟧, (p : L⸨X⸩) = f.val (.of K L⸨X⸩) (cuspTateMarkedCurve hζ γ) ∧
      p.constantCoeff = arithmeticConstantTermAt hζ γ f := by
  have hf := mem_arithmeticForms.mp f.property
  obtain ⟨p, hp⟩ := mem_range_ofPowerSeries_iff_zero_le_order.mpr
    (HahnSeries.zero_le_orderTop_iff.mp ((hf.isArithmeticForm_iff hζ).mp hf γ))
  exact ⟨p, hp, by
    rw [arithmeticConstantTermAt_apply, ← hp, PowerSeries.coeff_coe]
    simp⟩

/-- The constant term at the cusp `i∞` is that of the canonical Tate expansion, the value at the
Tate curve with parameter `q` and the marking `μ_N ⊆ 𝔾_m`. -/
theorem arithmeticConstantTermAt_one (f : arithmeticForms K N k) :
    arithmeticConstantTermAt hζ 1 f =
      (f.val (.of K L⸨X⸩) (canonicalTateMarkedCurveOfRoot hζ)).coeff 0 := by
  rw [arithmeticConstantTermAt_apply,
    ← (mem_arithmeticForms.mp f.property).expand_apply_canonicalTateMarkedCurveOfRoot]
  simpa using _root_.LaurentSeries.coeff_expand_mul N.toPNat'
    (f.val (.of K L⸨X⸩) (canonicalTateMarkedCurveOfRoot hζ)) 0

/-- **Extension of the splitting field** for the constant terms. -/
theorem arithmeticConstantTermAt_map {L' : Type u} [Field L'] [Algebra K L'] (σ : L →ₐ[K] L')
    (f : arithmeticForms K N k) :
    arithmeticConstantTermAt (hζ.map_of_injective (σ : L →+* L').injective) γ f =
      σ (arithmeticConstantTermAt hζ γ f) := by
  rw [arithmeticConstantTermAt_apply, arithmeticConstantTermAt_apply,
    (mem_arithmeticForms.mp f.property).apply_cuspTateMarkedCurve_map hζ γ σ]
  simp

/-- The constant terms are multiplicative. -/
theorem arithmeticConstantTermAt_mul (f : arithmeticForms K N k) (g : arithmeticForms K N l) :
    arithmeticConstantTermAt hζ γ
        (GradedMonoid.GMul.mul (A := fun i ↦ arithmeticForms K N i) f g) =
      arithmeticConstantTermAt hζ γ f * arithmeticConstantTermAt hζ γ g := by
  obtain ⟨p, hp, hp0⟩ := exists_coe_eq_apply_cuspTateMarkedCurve hζ γ f
  obtain ⟨q, hq, hq0⟩ := exists_coe_eq_apply_cuspTateMarkedCurve hζ γ g
  rw [arithmeticConstantTermAt_apply, SetLike.coe_gMul, ← hp0, ← hq0, ← map_mul]
  simp only [Pi.mul_apply, ← hp, ← hq, ← map_mul, PowerSeries.coeff_coe]
  simp

/-- The constant term does not change when `γ` is multiplied on the left by an element of
`Γ₁(N)`. -/
theorem arithmeticConstantTermAt_mul_left {g : SL(2, ℤ)} (hg : g ∈ Gamma1 N)
    (f : arithmeticForms K N k) :
    arithmeticConstantTermAt hζ (g * γ) f = arithmeticConstantTermAt hζ γ f := by
  rw [arithmeticConstantTermAt_apply, arithmeticConstantTermAt_apply,
    cuspTateMarkedCurve_mul_left_of_mem_Gamma1 hζ hg]

/-- The constant term does not change when `γ` is multiplied on the right by a power of `T`. -/
theorem arithmeticConstantTermAt_mul_T_zpow (n : ℤ) (f : arithmeticForms K N k) :
    arithmeticConstantTermAt hζ (γ * ModularGroup.T ^ n) f = arithmeticConstantTermAt hζ γ f := by
  rw [arithmeticConstantTermAt_apply, arithmeticConstantTermAt_apply,
    (mem_arithmeticForms.mp f.property).apply_cuspTateMarkedCurve_mul_T_zpow, coeff_rescale,
    zpow_zero, Units.val_one, one_mul]

/-- The constant term at `-γ` is `(-1) ^ k` times the one at `γ`. -/
theorem arithmeticConstantTermAt_neg (f : arithmeticForms K N k) :
    arithmeticConstantTermAt hζ (-γ) f = (-1) ^ k * arithmeticConstantTermAt hζ γ f := by
  rw [arithmeticConstantTermAt_apply, arithmeticConstantTermAt_apply,
    (mem_arithmeticForms.mp f.property).apply_cuspTateMarkedCurve_neg]
  obtain h | h := Int.even_or_odd k <;> simp [h.neg_one_zpow]

/-- Multiplying `γ` on the right by an element `m` which fixes `∞` multiplies the constant term by
the `k`-th power of the upper left entry `±1` of `m`. -/
theorem arithmeticConstantTermAt_mul_of_c_eq_zero {m : SL(2, ℤ)} (hm : m 1 0 = 0)
    (f : arithmeticForms K N k) :
    arithmeticConstantTermAt hζ (γ * m) f = (m 0 0 : L) ^ k * arithmeticConstantTermAt hζ γ f := by
  rcases ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hm with h | h <;> rw [h]
  · simp [arithmeticConstantTermAt_mul_T_zpow, ModularGroup.coe_T_zpow]
  · rw [mul_neg, arithmeticConstantTermAt_neg, arithmeticConstantTermAt_mul_T_zpow]
    simp [ModularGroup.coe_T_zpow]

variable {γ} in
/-- **The constant terms at a cusp agree up to sign.** If `γ ∞` and `γ' ∞` represent the same cusp
of `Γ₁(N)`, the constant terms at `γ` and `γ'` differ by the factor `u ^ k` for a sign `u`. -/
theorem exists_arithmeticConstantTermAt_eq_zpow_mul_of_cuspOrbitOfSL2Z_eq {γ' : SL(2, ℤ)}
    (h : (Gamma1 N).cuspOrbitOfSL2Z γ = (Gamma1 N).cuspOrbitOfSL2Z γ') :
    ∃ u : ℤˣ, ∀ f : arithmeticForms K N k,
      arithmeticConstantTermAt hζ γ' f = ((u : ℤ) : L) ^ k * arithmeticConstantTermAt hζ γ f := by
  obtain ⟨g, hg, m, hm, rfl⟩ := (Gamma1 N).exists_eq_mul_mul_of_cuspOrbitOfSL2Z_eq h
  have hdet : m 0 0 * m 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hm, mul_zero, sub_zero] using m.det_coe
  refine ⟨⟨m 0 0, m 1 1, hdet, by rw [mul_comm, hdet]⟩, fun f ↦ ?_⟩
  rw [arithmeticConstantTermAt_mul_of_c_eq_zero hζ _ hm, arithmeticConstantTermAt_mul_left hζ γ hg]

/-- **Irregular cusps.** If `Γ₁(N)` contains `γ m γ⁻¹` for some `m = -T ^ n`, all constant terms of
odd weight at `γ` vanish, provided that `2 ≠ 0` in `K`. -/
theorem arithmeticConstantTermAt_eq_zero_of_odd (h2 : (2 : K) ≠ 0) {m : SL(2, ℤ)}
    (hγ : γ * m * γ⁻¹ ∈ Gamma1 N) (hm₁₀ : m 1 0 = 0) (hm₀₀ : m 0 0 = -1) (hk : Odd k)
    (f : arithmeticForms K N k) : arithmeticConstantTermAt hζ γ f = 0 := by
  have h := arithmeticConstantTermAt_mul_of_c_eq_zero hζ γ hm₁₀ f
  rw [show γ * m = γ * m * γ⁻¹ * γ by group, arithmeticConstantTermAt_mul_left hζ γ hγ, hm₀₀,
    Int.cast_neg, Int.cast_one, hk.neg_one_zpow] at h
  have h2' : (2 : L) ≠ 0 := map_ofNat (algebraMap K L) 2 ▸ (map_ne_zero (algebraMap K L)).mpr h2
  exact (mul_eq_zero.mp (by linear_combination h : 2 * _ = (0 : L))).resolve_left h2'

/-! ### The cusp forms as the common kernel -/

/-- **An arithmetic modular form is a cusp form exactly when all its constant terms vanish.** Here
`ζ` is a primitive `N`-th root of unity in any field over `K`. -/
theorem mem_arithmeticCuspForms_iff_arithmeticConstantTermAt_eq_zero (f : arithmeticForms K N k) :
    f.val ∈ arithmeticCuspForms K N k ↔
      ∀ γ : SL(2, ℤ), arithmeticConstantTermAt hζ γ f = 0 := by
  have hf := mem_arithmeticForms.mp f.property
  rw [mem_arithmeticCuspForms, hf.isArithmeticCuspForm_iff hζ]
  refine forall_congr' fun γ ↦ ?_
  obtain ⟨p, hp, hp0⟩ := exists_coe_eq_apply_cuspTateMarkedCurve hζ γ f
  rw [← hp, ← hp0, PowerSeries.zero_lt_orderTop_coe_iff]

/-- **The arithmetic cusp forms are the common kernel of the constant terms**, taken at any family
`r` which represents every cusp of `Γ₁(N)`, except possibly some at which all constant terms of
weight `k` vanish. -/
theorem ker_pi_arithmeticConstantTermAt {ι : Type*} (r : ι → SL(2, ℤ))
    (hr : ∀ γ : SL(2, ℤ),
      (∃ i, (Gamma1 N).cuspOrbitOfSL2Z (r i) = (Gamma1 N).cuspOrbitOfSL2Z γ) ∨
        ∀ f : arithmeticForms K N k, arithmeticConstantTermAt hζ γ f = 0) :
    LinearMap.ker (LinearMap.pi fun i ↦ arithmeticConstantTermAt (K := K) (k := k) hζ (r i)) =
      (arithmeticCuspForms K N k).submoduleOf (arithmeticForms K N k) := by
  ext f
  rw [Submodule.mem_submoduleOf, mem_arithmeticCuspForms_iff_arithmeticConstantTermAt_eq_zero hζ,
    LinearMap.mem_ker, funext_iff]
  refine ⟨fun h γ ↦ ?_, fun h i ↦ h (r i)⟩
  obtain ⟨i, hi⟩ | h0 := hr γ
  · obtain ⟨u, hu⟩ :=
      exists_arithmeticConstantTermAt_eq_zpow_mul_of_cuspOrbitOfSL2Z_eq (K := K) (k := k) hζ hi
    rw [hu f, show arithmeticConstantTermAt hζ (r i) f = 0 from h i, mul_zero]
  · exact h0 f

/-- **The codimension of the arithmetic cusp forms.** Let `r` be a finite family which represents
every cusp of `Γ₁(N)`, except possibly some at which all constant terms of weight `k` vanish. The
codimension of the cusp forms is at most `[L : K]` times the number of members of `r`. -/
theorem finrank_quotient_arithmeticCuspForms_le [FiniteDimensional K L] {ι : Type*} [Finite ι]
    (r : ι → SL(2, ℤ))
    (hr : ∀ γ : SL(2, ℤ),
      (∃ i, (Gamma1 N).cuspOrbitOfSL2Z (r i) = (Gamma1 N).cuspOrbitOfSL2Z γ) ∨
        ∀ f : arithmeticForms K N k, arithmeticConstantTermAt hζ γ f = 0) :
    Module.finrank K (arithmeticForms K N k ⧸
      (arithmeticCuspForms K N k).submoduleOf (arithmeticForms K N k)) ≤
        Nat.card ι * Module.finrank K L := by
  have := Fintype.ofFinite ι
  rw [← ker_pi_arithmeticConstantTermAt hζ r hr, (LinearMap.quotKerEquivRange _).finrank_eq]
  refine (Submodule.finrank_le _).trans_eq ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-- If `K` contains a primitive `N`-th root of unity, the codimension of the arithmetic cusp forms
is at most the number of cusps of `Γ₁(N)`. -/
theorem finrank_quotient_arithmeticCuspForms_le_card_cuspOrbit {ζ : K} (hζ : IsPrimitiveRoot ζ N) :
    Module.finrank K (arithmeticForms K N k ⧸
      (arithmeticCuspForms K N k).submoduleOf (arithmeticForms K N k)) ≤
        Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit := by
  have hs := (Gamma1 N).cuspOrbitOfSL2Z_surjective
  simpa using finrank_quotient_arithmeticCuspForms_le (K := K) (k := k) hζ (Function.surjInv hs)
    fun γ ↦ .inl ⟨_, Function.surjInv_eq hs _⟩

/-- **The arithmetic cusp forms have finite codimension** in the arithmetic modular forms, over
every field in which `N` is invertible. -/
instance finite_quotient_arithmeticCuspForms : Module.Finite K
    (arithmeticForms K N k ⧸ (arithmeticCuspForms K N k).submoduleOf (arithmeticForms K N k)) := by
  have hs := (Gamma1 N).cuspOrbitOfSL2Z_surjective
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta N K (CyclotomicField N K)) N :=
    IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K)
  have : FiniteDimensional K (CyclotomicField N K) :=
    IsCyclotomicExtension.finiteDimensional {N} K (CyclotomicField N K)
  rw [← ker_pi_arithmeticConstantTermAt (K := K) hζ (Function.surjInv hs)
    fun γ ↦ .inl ⟨_, Function.surjInv_eq hs _⟩]
  exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm

end TauCeti
