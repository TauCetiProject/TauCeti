/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.AbsoluteValue.ValuationSubring
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.RingTheory.Artinian.EquivPi
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.FieldTheory.Minpoly.Lifts
import TauCeti.FieldTheory.Separable.GeometricallyReduced

/-!
# Extensions of a nonarchimedean absolute value to a finite extension

Let `v` be a nonarchimedean real absolute value on a field `K`, with completion `K_v`
(`v.Completion`), and let `L / K` be a finite extension of fields. The finite `K_v`-algebra
`K_v ⊗[K] L` has finitely many maximal ideals `P`. Each residue field `L_P = (K_v ⊗[K] L) ⧸ P` is a
finite extension of the complete ultrametric field `K_v`, so its spectral norm is the unique
absolute value on `L_P` extending the norm of `K_v`. Restricting it along `L → L_P` gives an
absolute value `AbsoluteValue.extension hv P` on `L` lying over `v`
(`AbsoluteValue.extension_algebraMap`). It is nonarchimedean, and raised to the local degree
`[L_P : K_v]` it is the absolute value of the local norm `N_{L_P/K_v}`
(`AbsoluteValue.extension_pow_finrank`).

These are all the extensions of `v` to `L`, each obtained once: an absolute value `w` on `L` over
`v` is `extension hv P` for the kernel `P` of `K_v ⊗[K] L → L_w`
(`AbsoluteValue.exists_extension_eq`), and distinct `P` give distinct absolute values
(`AbsoluteValue.extension_injective`), because by weak approximation
(`AbsoluteValue.exists_forall_spectralNorm_sub_lt`) an element of `L` can be close to `0` in one
`L_P` and to `1` in another. So `P ↦ extension hv P` is a bijection
(`AbsoluteValue.maximalSpectrumEquivLiesOver`) and `v` has finitely many extensions to `L`
(`AbsoluteValue.finite_setOf_liesOver`).

When `K_v ⊗[K] L` is reduced it is the product of the fields `L_P`. This holds when `K_v` is
geometrically reduced (separable) over `K`, which for a discrete valuation ring with fraction
field `K` is its excellence, and also whenever `L / K` is separable. Then the local degrees
add up to the global one, `∑_P [L_P : K_v] = [K_v ⊗[K] L : K_v] = [L : K]`
(`IsArtinianRing.sum_finrank_quotient_maximalSpectrum` and `Module.finrank_baseChange`), the
global norm is the product of the local ones (`IsArtinianRing.norm_eq_prod_norm_quotient` and
`TauCeti.Algebra.norm_baseChange_tmul`), and so

`∏_P (extension hv P y) ^ [L_P : K_v] = v (N_{L/K} y)`

(`AbsoluteValue.prod_extension_pow_finrank`). These are the local identities from which the product
formula over `K` gives the product formula over `L` for the places above the nonarchimedean ones.
In that product formula the places of `L` are normalized as the absolute values of the local norms,
`AbsoluteValue.normalizedExtension hv P = extension hv P ^ [L_P : K_v]`, which multiply to
`v (N_{L/K} y)` (`AbsoluteValue.prod_normalizedExtension`) and are still pairwise distinct
(`AbsoluteValue.normalizedExtension_injective`). Their values are values of `v`
(`AbsoluteValue.exists_apply_eq_normalizedExtension`), and over `L = K` the normalized extension is
`v` itself (`AbsoluteValue.normalizedExtension_self`).

If `v` is at most `1` on the coefficients of the minimal polynomial of `y` over `K`, then `y` is
integral over the valuation subring of `v`, so every extension of `v` is at most `1` at `y`
(`AbsoluteValue.extension_apply_le_one_of_coeff_minpoly`).

Weak approximation also prescribes the values of a single element at all the extensions at once:
for `c ≠ 0` in `K`, some `y ∈ L` has value `v c` at one extension and `1` at all the others
(`AbsoluteValue.exists_extension_apply_eq_ite`). When `v` is nontrivial and `K_v ⊗[K] L` is
reduced, this shows that the local norm formula characterizes the normalized extensions among
representatives of the equivalence classes above `v`
(`AbsoluteValue.eq_normalizedExtension_of_prod_eq`). For a tower `L' / L / K` with `K_v ⊗[K] L'`
reduced, this separates the extensions to `L` in the identity obtained from the local norm formulas
over `L'` and over `L` and the transitivity of norms, `v (N_{L'/K} y) = v (N_{L/K} y) ^ [L' : L]`
for `y ∈ L`. So the local degrees `[L'_Q : K_v]` of the extensions to `L'` restricting to the
extension at `P` add up to `[L_P : K_v] [L' : L]`
(`AbsoluteValue.sum_finrank_quotient_eq_finrank_quotient_mul_finrank`). Products over the
extensions to `L'` can be grouped by their restrictions to `L`
(`AbsoluteValue.prod_under_extension_pow_finrank_eq_prod_pow_sum`), which together give
`AbsoluteValue.prod_under_extension_pow_finrank`.

## Main definitions

* `AbsoluteValue.extension hv P`: the absolute value on `L` above `v` attached to the maximal ideal
  `P` of `v.Completion ⊗[K] L`.
* `AbsoluteValue.maximalSpectrumEquivLiesOver hv`: the bijection between the maximal ideals of
  `v.Completion ⊗[K] L` and the absolute values on `L` lying over `v`.
* `AbsoluteValue.normalizedExtension hv P`: the extension raised to the local degree.

## Main results

* `AbsoluteValue.extension_algebraMap`, `AbsoluteValue.liesOver_extension`: it extends `v`.
* `AbsoluteValue.isNonarchimedean_extension`: it is nonarchimedean.
* `AbsoluteValue.extension_pow_finrank`: its power by the local degree is the absolute value of the
  local norm.
* `AbsoluteValue.exists_extension_eq`, `AbsoluteValue.extension_injective`: every absolute value on
  `L` over `v` is some `extension hv P`, for a unique `P`.
* `AbsoluteValue.IsEquiv.eq_of_liesOver`: equivalent absolute values on `L` over the same
  nontrivial `v` are equal.
* `AbsoluteValue.exists_forall_spectralNorm_sub_lt`: `L` is dense in `v.Completion ⊗[K] L` for the
  spectral norms of all the residue fields at once.
* `AbsoluteValue.finite_setOf_liesOver`: `v` has finitely many extensions to `L`.
* `AbsoluteValue.prod_extension_pow_finrank`:
  `∏_P (extension hv P y) ^ [L_P : K_v] = v (N_{L/K} y)`.
* `AbsoluteValue.prod_normalizedExtension`: `∏_P normalizedExtension hv P y = v (N_{L/K} y)`.
* `AbsoluteValue.extension_apply_le_one_of_coeff_minpoly`: an extension is at most `1` at an
  element whose minimal polynomial has coefficients of absolute value at most `1`.
* `AbsoluteValue.exists_extension_apply_eq_ite`: an element of `L` with prescribed values `v c` at
  one extension and `1` at the others.
* `AbsoluteValue.eq_normalizedExtension_of_prod_eq`: for nontrivial `v` and reduced
  `v.Completion ⊗[K] L`, representatives of the equivalence classes of absolute values of `L` above
  `v` that satisfy the local norm formula are the normalized extensions.
* `AbsoluteValue.normalizedExtension_self`: the normalized extension of `v` to `K` is `v`.
* `AbsoluteValue.exists_apply_eq_normalizedExtension`: every value of a normalized extension of `v`
  is a value of `v`.
* `AbsoluteValue.sum_finrank_quotient_eq_finrank_quotient_mul_finrank`: in a tower `L' / L / K`,
  the local degrees above an extension to `L` add up to its local degree times `[L' : L]`.
* `AbsoluteValue.prod_under_extension_pow_finrank_eq_prod_pow_sum`,
  `AbsoluteValue.prod_under_extension_pow_finrank`: grouping the extensions to `L'` by their
  restrictions to `L`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §8.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, §8.
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {L : Type*} [Field L] [Algebra K L]
  [FiniteDimensional K L]

attribute [local instance] Ideal.Quotient.field

/-- The absolute value on a finite extension `L` of `K` above a nonarchimedean absolute value `v`
attached to a maximal ideal `P` of `v.Completion ⊗[K] L`: the spectral norm of the residue field
`(v.Completion ⊗[K] L) ⧸ P` over the completion `v.Completion`, restricted to `L`. -/
def extension (hv : IsNonarchimedean v) (P : MaximalSpectrum (v.Completion ⊗[K] L)) :
    AbsoluteValue L ℝ :=
  letI := hv.isUltrametricDist_completion
  let ι : L →ₐ[K] v.Completion ⊗[K] L ⧸ P.asIdeal :=
    (Ideal.Quotient.mkₐ K P.asIdeal).comp Algebra.TensorProduct.includeRight
  { toFun y := spectralNorm v.Completion _ (ι y)
    map_mul' x y := by
      rw [map_mul]
      exact TauCeti.spectralNorm_mul_eq (Algebra.IsAlgebraic.isAlgebraic _)
        (Algebra.IsAlgebraic.isAlgebraic _)
    nonneg' _ := spectralNorm_nonneg _
    eq_zero' y := ⟨fun h ↦ ι.toRingHom.injective <| by
        rw [map_zero]
        exact eq_zero_of_map_spectralNorm_eq_zero h (Algebra.IsAlgebraic.isAlgebraic _),
      fun h ↦ by rw [h, map_zero, spectralNorm_zero]⟩
    add_le' x y := by
      rw [map_add]
      exact isNonarchimedean_spectralNorm.add_le fun _ ↦ spectralNorm_nonneg _ }

variable (hv : IsNonarchimedean v) (P : MaximalSpectrum (v.Completion ⊗[K] L))

theorem extension_apply (y : L) :
    extension hv P y = spectralNorm v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal)
      (Ideal.Quotient.mk P.asIdeal ((1 : v.Completion) ⊗ₜ[K] y)) :=
  (rfl)

/-- `AbsoluteValue.extension hv P` extends `v`. -/
@[simp]
theorem extension_algebraMap (a : K) : extension hv P (algebraMap K L a) = v a := by
  have h : Ideal.Quotient.mk P.asIdeal ((1 : v.Completion) ⊗ₜ[K] algebraMap K L a) =
      algebraMap v.Completion _ (algebraMap K v.Completion a) := by
    rw [← Algebra.TensorProduct.algebraMap_apply', Ideal.Quotient.mk_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  rw [extension_apply, h, spectralNorm_extends, Completion.norm_algebraMap]

instance liesOver_extension : (extension hv P).LiesOver v :=
  ⟨AbsoluteValue.ext fun a ↦ by rw [under_apply, extension_algebraMap]⟩

/-- The absolute value `AbsoluteValue.extension hv P` on `L` is nonarchimedean. -/
theorem isNonarchimedean_extension : IsNonarchimedean (extension hv P) := fun x y ↦ by
  have := hv.isUltrametricDist_completion
  simpa only [extension_apply, TensorProduct.tmul_add, map_add] using
    isNonarchimedean_spectralNorm _ _

/-- The absolute value `AbsoluteValue.extension hv P` raised to the local degree
`[L_P : K_v]`, where `L_P = (v.Completion ⊗[K] L) ⧸ P`, is the absolute value of the local norm
`N_{L_P / K_v}`. -/
theorem extension_pow_finrank (y : L) :
    extension hv P y ^ finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) =
      ‖Algebra.norm v.Completion (Ideal.Quotient.mk P.asIdeal ((1 : v.Completion) ⊗ₜ[K] y))‖ := by
  have := hv.isUltrametricDist_completion
  rw [extension_apply, TauCeti.spectralNorm_pow_finrank_eq_norm_norm]

/-- Every absolute value `w` on `L` lying over `v` is `AbsoluteValue.extension hv P` for some
maximal ideal `P` of `v.Completion ⊗[K] L`, namely the kernel of the map
`v.Completion ⊗[K] L → w.Completion`. -/
theorem exists_extension_eq (w : AbsoluteValue L ℝ) [w.LiesOver v] :
    ∃ P : MaximalSpectrum (v.Completion ⊗[K] L), extension hv P = w := by
  have := hv.isUltrametricDist_completion
  let := Completion.normedAlgebraOfLiesOver v w
  -- The `v.Completion`-algebra map `v.Completion ⊗[K] L → w.Completion`; its kernel is prime, as
  -- `w.Completion` is a field, hence maximal, as `v.Completion ⊗[K] L` is Artinian.
  let φ : v.Completion ⊗[K] L →ₐ[v.Completion] w.Completion :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom K L w.Completion)
      fun _ _ ↦ .all _ _
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  have : (RingHom.ker (φ : v.Completion ⊗[K] L →+* w.Completion)).IsPrime :=
    RingHom.ker_isPrime _
  let P : MaximalSpectrum (v.Completion ⊗[K] L) :=
    ⟨RingHom.ker (φ : v.Completion ⊗[K] L →+* w.Completion), inferInstance⟩
  let ψ : (v.Completion ⊗[K] L ⧸ P.asIdeal) →ₐ[v.Completion] w.Completion :=
    Ideal.Quotient.liftₐ P.asIdeal φ fun _ ha ↦ ha
  refine ⟨P, AbsoluteValue.ext fun y ↦ ?_⟩
  have hψ : ψ (Ideal.Quotient.mk P.asIdeal ((1 : v.Completion) ⊗ₜ[K] y)) =
      algebraMap L w.Completion y := by
    have h := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp P.asIdeal φ fun _ ha ↦ ha)
      ((1 : v.Completion) ⊗ₜ[K] y)
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    exact h.trans (by simp [φ])
  have halg := (Algebra.IsAlgebraic.isAlgebraic (R := v.Completion)
    (Ideal.Quotient.mk P.asIdeal ((1 : v.Completion) ⊗ₜ[K] y))).algHom ψ
  rw [hψ] at halg
  rw [extension_apply, ← AlgHom.spectralNorm_map ψ, hψ,
    ← TauCeti.norm_eq_spectralNorm v.Completion halg, Completion.norm_algebraMap]

include hv in
/-- **Weak approximation** in `v.Completion ⊗[K] L`: every element `z` is approximated by an element
`y` of `L` simultaneously in all the residue fields `L_P = (v.Completion ⊗[K] L) ⧸ P`, each with
its spectral norm over `v.Completion`. -/
theorem exists_forall_spectralNorm_sub_lt (z : v.Completion ⊗[K] L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : L, ∀ P : MaximalSpectrum (v.Completion ⊗[K] L),
      spectralNorm v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal)
        (Ideal.Quotient.mk P.asIdeal (z - (1 : v.Completion) ⊗ₜ[K] y)) < ε := by
  have := hv.isUltrametricDist_completion
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  induction z using TensorProduct.inductionOn generalizing ε with
  | tmul c x =>
    -- Approximate `c` by `a : K` and take `y = a • x`; the error is `(c - a) • (1 ⊗ x)`.
    obtain ⟨C, hC⟩ := (Set.finite_range fun P : MaximalSpectrum (v.Completion ⊗[K] L) ↦
      extension hv P x).bddAbove
    have hD : 0 < max C 0 + 1 := by positivity
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (Completion.denseRange_coe v) c _ (div_pos hε hD)
    refine ⟨a.ofAbs • x, fun P ↦ ?_⟩
    have ha' : (a : v.Completion) = a.ofAbs • (1 : v.Completion) := by
      simp [← Algebra.algebraMap_eq_smul_one, Completion.algebraMap_def,
        WithAbs.algebraMap_right_apply]
    have heq : c ⊗ₜ[K] x - (1 : v.Completion) ⊗ₜ[K] (a.ofAbs • x) =
        algebraMap v.Completion _ (c - a) * (1 : v.Completion) ⊗ₜ[K] x := by
      simp [Algebra.TensorProduct.algebraMap_apply, TensorProduct.sub_tmul, ha',
        TensorProduct.smul_tmul, sub_mul]
    rw [heq, map_mul, Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def,
      spectralNorm_smul _ (Algebra.IsAlgebraic.isAlgebraic _)]
    simp only [coe_nnNorm, ← extension_apply hv P, ← dist_eq_norm]
    calc dist c a * extension hv P x ≤ dist c a * (max C 0 + 1) := by
          gcongr
          exact (hC ⟨P, rfl⟩).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      _ < ε := (lt_div_iff₀ hD).1 ha
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨y₁, hy₁⟩ := h₁ hε
    obtain ⟨y₂, hy₂⟩ := h₂ hε
    refine ⟨y₁ + y₂, fun P ↦ ?_⟩
    rw [TensorProduct.tmul_add, add_sub_add_comm, map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans_lt (max_lt (hy₁ P) (hy₂ P))

/-- Distinct maximal ideals of `v.Completion ⊗[K] L` give distinct absolute values on `L`. -/
theorem extension_injective : Function.Injective (extension (L := L) hv) := by
  intro P Q hPQ
  by_contra hne
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.1 (MaximalSpectrum.isCoprime_of_ne hne)
  -- Approximate `a`, which is `0` modulo `P` and `1` modulo `Q`, by `y : L`.
  obtain ⟨y, hy⟩ := exists_forall_spectralNorm_sub_lt hv a one_pos
  have := hv.isUltrametricDist_completion
  have hP : extension hv P y < 1 := by
    have := hy P
    rwa [map_sub, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_sub,
      spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic _), ← extension_apply] at this
  have hQ : extension hv Q (1 - y) < 1 := by
    have h : (1 : v.Completion) ⊗ₜ[K] (1 - y) = a - (1 : v.Completion) ⊗ₜ[K] y + b := by
      rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def, ← hab]
      abel
    rw [extension_apply, h, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hb, add_zero]
    exact hy Q
  rw [hPQ] at hP
  have h1 := isNonarchimedean_extension hv Q y (1 - y)
  rw [add_sub_cancel, map_one] at h1
  exact (h1.trans_lt (max_lt hP hQ)).false

/-- Over a trivial absolute value `v`, the ring `v.Completion ⊗[K] L` has at most one maximal
ideal: every extension of `v` to `L` is trivial, and distinct maximal ideals give distinct
extensions. -/
theorem subsingleton_maximalSpectrum_of_not_isNontrivial (hv' : ¬ v.IsNontrivial) :
    Subsingleton (MaximalSpectrum (v.Completion ⊗[K] L)) := by
  have hv := isNonarchimedean_of_not_isNontrivial hv'
  refine ⟨fun P₁ P₂ ↦ extension_injective hv (AbsoluteValue.ext fun y ↦ ?_)⟩
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have htriv (R : MaximalSpectrum (v.Completion ⊗[K] L)) : extension hv R y = 1 :=
    (not_isNontrivial_iff _).mp ((isNontrivial_iff_of_liesOver _ v).not.mpr hv') y hy
  rw [htriv, htriv]

/-- Two maximal ideals of `v.Completion ⊗[K] L` give the same absolute value on `L` if and only if
they are equal. -/
@[simp]
theorem extension_inj {P Q : MaximalSpectrum (v.Completion ⊗[K] L)} :
    extension hv P = extension hv Q ↔ P = Q :=
  (extension_injective hv).eq_iff

/-- The absolute values on `L` lying over a nonarchimedean absolute value `v` of `K` correspond
bijectively to the maximal ideals `P` of `v.Completion ⊗[K] L`, by `P ↦ extension hv P`. -/
def maximalSpectrumEquivLiesOver :
    MaximalSpectrum (v.Completion ⊗[K] L) ≃ {w : AbsoluteValue L ℝ // w.LiesOver v} :=
  .ofBijective (fun P ↦ ⟨extension hv P, inferInstance⟩)
    ⟨fun _ _ h ↦ extension_injective hv (congrArg Subtype.val h),
      fun ⟨w, _⟩ ↦ (exists_extension_eq hv w).imp fun _ h ↦ Subtype.ext h⟩

@[simp]
theorem coe_maximalSpectrumEquivLiesOver_apply :
    (maximalSpectrumEquivLiesOver hv P : AbsoluteValue L ℝ) = extension hv P :=
  (rfl)

include hv in
/-- A nonarchimedean absolute value of `K` has only finitely many extensions to a finite extension
`L` of `K`. -/
theorem finite_setOf_liesOver : {w : AbsoluteValue L ℝ | w.LiesOver v}.Finite := by
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  exact Set.finite_coe_iff.1 (.of_equiv _ (maximalSpectrumEquivLiesOver hv))

/-- **The local norm formula** at a nonarchimedean absolute value `v`: if `v.Completion ⊗[K] L`
is reduced, then the product over its maximal ideals `P` of the absolute values
`AbsoluteValue.extension hv P y`, each raised to its local degree `[L_P : K_v]`, is
`v (N_{L/K} y)`. -/
theorem prod_extension_pow_finrank [IsReduced (v.Completion ⊗[K] L)]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L))] (y : L) :
    ∏ P : MaximalSpectrum (v.Completion ⊗[K] L),
      extension hv P y ^ finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) =
        v (Algebra.norm K y) := by
  simp_rw [extension_pow_finrank, ← norm_prod, ← IsArtinianRing.norm_eq_prod_norm_quotient,
    TauCeti.Algebra.norm_baseChange_tmul, Completion.norm_algebraMap]

/-- If `v` is at most `1` on the coefficients of the minimal polynomial of `y ∈ L` over `K`, then
every extension of `v` to `L` is at most `1` at `y`: such a `y` is integral over the valuation
subring of `v`. -/
theorem extension_apply_le_one_of_coeff_minpoly (y : L)
    (h : ∀ n, v ((minpoly K y).coeff n) ≤ 1) : extension hv P y ≤ 1 := by
  let R := v.valuationSubring hv
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun _ ↦ rfl
  -- The minimal polynomial of `y` has coefficients in `R`, so `y` is integral over `R`.
  have hlifts : minpoly K y ∈ Polynomial.lifts (algebraMap R K) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun n ↦
      ⟨⟨_, (mem_valuationSubring_iff hv).mpr (h n)⟩, rfl⟩
  have hint : IsIntegral R y :=
    (Algebra.IsIntegral.isIntegral (R := K) y).of_minpoly_mem_lifts hlifts
  refine (isNonarchimedean_extension hv P).apply_le_one_of_isIntegral (fun r ↦ ?_) hint
  rw [IsScalarTower.algebraMap_apply R K L, extension_algebraMap]
  exact (mem_valuationSubring_iff hv).mp r.property

/-! ### Normalized extensions -/

/-- The *normalized* absolute value on `L` above `v` attached to the maximal ideal `P` of
`v.Completion ⊗[K] L`: `AbsoluteValue.extension hv P` raised to the local degree `[L_P : K_v]`,
which is the absolute value of the local norm `N_{L_P/K_v}` (`normalizedExtension_apply_eq_norm`).
On `K` it is `v ^ [L_P : K_v]` (`normalizedExtension_algebraMap`). -/
noncomputable def normalizedExtension : AbsoluteValue L ℝ :=
  (extension hv P).nonarchRpow (isNonarchimedean_extension hv P)
    (Nat.cast_pos.mpr
      (Module.finrank_pos (R := v.Completion) (M := v.Completion ⊗[K] L ⧸ P.asIdeal)))

theorem normalizedExtension_apply (y : L) :
    normalizedExtension hv P y =
      extension hv P y ^ finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) := by
  rw [normalizedExtension, nonarchRpow_apply, Real.rpow_natCast]

/-- The normalized absolute value `AbsoluteValue.normalizedExtension hv P y` is the absolute value
of the local norm `N_{L_P / K_v}` of `y`. -/
theorem normalizedExtension_apply_eq_norm (y : L) :
    normalizedExtension hv P y =
      ‖Algebra.norm v.Completion (Ideal.Quotient.mk P.asIdeal ((1 : v.Completion) ⊗ₜ[K] y))‖ := by
  rw [normalizedExtension_apply, extension_pow_finrank]

/-- On `K`, the normalized absolute value above `v` attached to `P` is `v ^ [L_P : K_v]`. -/
@[simp]
theorem normalizedExtension_algebraMap (a : K) :
    normalizedExtension hv P (algebraMap K L a) =
      v a ^ finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) := by
  rw [normalizedExtension_apply, extension_algebraMap]

/-- The normalized absolute value `AbsoluteValue.normalizedExtension hv P` is nonarchimedean. -/
theorem isNonarchimedean_normalizedExtension : IsNonarchimedean (normalizedExtension hv P) :=
  isNonarchimedean_nonarchRpow _ _ _

omit [FiniteDimensional K L] in
/-- Equivalent absolute values of `L` lying over the same nontrivial absolute value are equal. -/
theorem IsEquiv.eq_of_liesOver (hnt : v.IsNontrivial) {u w : AbsoluteValue L ℝ} [u.LiesOver v]
    [w.LiesOver v] (h : u.IsEquiv w) : u = w := by
  obtain ⟨a, ha, ha1⟩ := hnt
  exact h.eq_of_apply_eq (x := algebraMap K L a) (by simpa using ha)
    (by rwa [LiesOver.apply_algebraMap v])
    (by rw [LiesOver.apply_algebraMap v, LiesOver.apply_algebraMap v])

/-- The normalized absolute value `AbsoluteValue.normalizedExtension hv P` is a power of
`AbsoluteValue.extension hv P`, hence equivalent to it. -/
theorem isEquiv_normalizedExtension : (extension hv P).IsEquiv (normalizedExtension hv P) :=
  isEquiv_nonarchRpow _ _ _

/-- Distinct maximal ideals of `v.Completion ⊗[K] L` give distinct normalized absolute values on
`L`. -/
theorem normalizedExtension_injective : Function.Injective (normalizedExtension (L := L) hv) := by
  intro P Q h
  refine extension_injective hv ?_
  -- The two extensions are equivalent, being equivalent to equal normalized absolute values.
  have heq : (extension hv P).IsEquiv (extension hv Q) :=
    (isEquiv_normalizedExtension hv P).trans (h ▸ (isEquiv_normalizedExtension hv Q).symm)
  by_cases hv' : v.IsNontrivial
  · exact heq.eq_of_liesOver hv'
  · -- Over a trivial `v`, there is only one maximal ideal.
    rw [(subsingleton_maximalSpectrum_of_not_isNontrivial hv').elim P Q]

/-- **The local norm formula** at a nonarchimedean absolute value `v`, for the normalized
absolute values: if `v.Completion ⊗[K] L` is reduced, then
`∏_P normalizedExtension hv P y = v (N_{L/K} y)`. -/
theorem prod_normalizedExtension [IsReduced (v.Completion ⊗[K] L)]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L))] (y : L) :
    ∏ P : MaximalSpectrum (v.Completion ⊗[K] L), normalizedExtension hv P y =
      v (Algebra.norm K y) := by
  simp_rw [normalizedExtension_apply, prod_extension_pow_finrank]

/-! When `K_v` is geometrically reduced over `K`, as for the completions of a generalized global
field, the reducedness hypothesis above holds for every finite extension `L`. -/

example [Algebra.IsGeometricallyReduced K v.Completion] : IsReduced (v.Completion ⊗[K] L) :=
  TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L

include hv in
/-- **Prescribed values at the extensions.** For a maximal ideal `P` of `v.Completion ⊗[K] L` and
a nonzero `c ∈ K`, some `y ∈ L` has `extension hv P y = v c` and `extension hv P' y = 1` at every
other maximal ideal `P'`. -/
theorem exists_extension_apply_eq_ite [DecidableEq (MaximalSpectrum (v.Completion ⊗[K] L))]
    {c : K} (hc : c ≠ 0) :
    ∃ y : L, ∀ P', extension hv P' y = if P' = P then v c else 1 := by
  -- It suffices to treat `v c < 1`: for `v c = 1` take `y = 1`, and for `v c > 1` invert the
  -- element obtained for `c⁻¹`.
  suffices h : ∀ c : K, 0 < v c → v c < 1 →
      ∃ y : L, ∀ P', extension hv P' y = if P' = P then v c else 1 by
    rcases lt_trichotomy (v c) 1 with h1 | h1 | h1
    · exact h c (v.pos hc) h1
    · exact ⟨1, fun P' ↦ by simp [h1]⟩
    · obtain ⟨y, hy⟩ := h c⁻¹ (v.pos (inv_ne_zero hc))
        (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1)
      refine ⟨y⁻¹, fun P' ↦ ?_⟩
      rw [map_inv₀, hy, map_inv₀]
      split_ifs <;> simp
  intro c hc0 hc1
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  -- Approximate an element of `v.Completion ⊗[K] L` that is `0` at `P` and `1` elsewhere by
  -- `y₁ ∈ L` to within `v c`, and add `c`.
  obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective (I := fun P' : MaximalSpectrum _ ↦ P'.asIdeal)
    (fun _ _ h ↦ MaximalSpectrum.isCoprime_of_ne h) fun P' ↦ if P' = P then 0 else 1
  obtain ⟨y₁, hy₁⟩ := exists_forall_spectralNorm_sub_lt hv a hc0
  have := hv.isUltrametricDist_completion
  refine ⟨y₁ + algebraMap K L c, fun P' ↦ ?_⟩
  have h := hy₁ P'
  rw [map_sub, ha] at h
  have hna := isNonarchimedean_extension hv P'
  have hneg (z : L) : extension hv P' (-z) = extension hv P' z := (extension hv P').map_neg z
  split_ifs at h ⊢ with hP'
  · -- At `P`, `y₁` is smaller than `c`.
    rw [zero_sub, spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic _), ← extension_apply] at h
    rw [hna.add_eq_right_of_lt hneg (by rwa [extension_algebraMap]), extension_algebraMap]
  · -- At `P' ≠ P`, both `1 - y₁` and `c` are smaller than `1`.
    have h' : extension hv P' (1 - y₁) < 1 := by
      rw [extension_apply, TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def, map_sub,
        map_one]
      exact h.trans hc1
    have hlt : extension hv P' (algebraMap K L c - (1 - y₁)) < extension hv P' 1 := by
      rw [map_one, sub_eq_add_neg]
      exact (hna _ _).trans_lt (max_lt (by rwa [extension_algebraMap]) (by rwa [hneg]))
    rw [show y₁ + algebraMap K L c = 1 + (algebraMap K L c - (1 - y₁)) by ring,
      hna.add_eq_left_of_lt hneg hlt, map_one]

/-- Every value of a normalized extension of `v` is a value of `v`. -/
theorem exists_apply_eq_normalizedExtension (y : L) :
    ∃ a : K, v a = normalizedExtension hv P y := by
  rw [normalizedExtension_apply_eq_norm]
  exact exists_apply_eq_norm_completion hv _

/-- The normalized extension of `v` to `K` itself is `v`. -/
@[simp]
theorem normalizedExtension_self (P : MaximalSpectrum (v.Completion ⊗[K] K)) :
    normalizedExtension hv P = v := by
  have h : finrank v.Completion (v.Completion ⊗[K] K ⧸ P.asIdeal) = 1 := by
    refine le_antisymm ?_ Module.finrank_pos
    calc finrank v.Completion (v.Completion ⊗[K] K ⧸ P.asIdeal)
        ≤ finrank v.Completion (v.Completion ⊗[K] K) :=
          LinearMap.finrank_le_finrank_of_surjective
            (f := (Ideal.Quotient.mkₐ v.Completion P.asIdeal).toLinearMap)
            Ideal.Quotient.mk_surjective
      _ = 1 := by rw [Module.finrank_baseChange, finrank_self]
  ext a
  simpa [h] using normalizedExtension_algebraMap hv P a

/-- **The local norm formula characterizes the normalized extensions.** Let `v` be nontrivial and
`v.Completion ⊗[K] L` reduced, and let `u P` be an absolute value of `L` equivalent to
`AbsoluteValue.extension hv P`, for each maximal ideal `P` of `v.Completion ⊗[K] L`. If
`∏_P u P y = v (N_{L/K} y)` for every `y`, then every `u P` is the normalized extension of `v`
attached to `P`. -/
theorem eq_normalizedExtension_of_prod_eq [IsReduced (v.Completion ⊗[K] L)]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L))] (hnt : v.IsNontrivial)
    {u : MaximalSpectrum (v.Completion ⊗[K] L) → AbsoluteValue L ℝ}
    (hu : ∀ P, (u P).IsEquiv (extension hv P))
    (hprod : ∀ y, ∏ P, u P y = v (Algebra.norm K y))
    (P : MaximalSpectrum (v.Completion ⊗[K] L)) : u P = normalizedExtension hv P := by
  classical
  -- Compare the two norm formulas at an element that is a unit at every `Q ≠ P`, but not at `P`.
  obtain ⟨c, hc0, hc1⟩ := hnt
  obtain ⟨y, hy⟩ := exists_extension_apply_eq_ite hv P hc0
  have hone (Q) (hQ : Q ≠ P) : extension hv Q y = 1 := by rw [hy, ite_eq_right hQ]
  have hP : extension hv P y = v c := by rw [hy, ite_eq_left rfl]
  have hy0 : y ≠ 0 := (extension hv P).ne_zero_iff.mp (hP ▸ v.ne_zero hc0)
  refine ((hu P).trans (isEquiv_normalizedExtension hv P)).eq_of_apply_eq hy0
    (by rwa [Ne, (hu P).eq_one_iff, hP]) ?_
  calc u P y = ∏ Q, u Q y :=
        (Fintype.prod_eq_single P fun Q hQ ↦ (hu Q).eq_one_iff.mpr (hone Q hQ)).symm
    _ = ∏ Q, normalizedExtension hv Q y := by rw [hprod, prod_normalizedExtension]
    _ = normalizedExtension hv P y := Fintype.prod_eq_single P fun Q hQ ↦ by
        rw [normalizedExtension_apply, hone Q hQ, one_pow]

/-! ### Extensions in a tower -/

section Tower

variable (L' : Type*) [Field L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K L L']
  [FiniteDimensional K L']

/-- **Grouping the extensions to `L'` by their restriction to `L`.** A product over the maximal
ideals `Q` of `v.Completion ⊗[K] L'` of `f ((extension hv Q).under L) ^ [L'_Q : K_v]` is the
product over the maximal ideals `P` of `v.Completion ⊗[K] L` of `f (extension hv P)` raised to the
sum of the local degrees `[L'_Q : K_v]` of the `Q` whose extension lies over `extension hv P`. -/
theorem prod_under_extension_pow_finrank_eq_prod_pow_sum
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L'))]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L))]
    [∀ P : MaximalSpectrum (v.Completion ⊗[K] L), DecidablePred
      fun Q : MaximalSpectrum (v.Completion ⊗[K] L') ↦ (extension hv Q).LiesOver (extension hv P)]
    {M : Type*} [CommMonoid M] (f : AbsoluteValue L ℝ → M) :
    ∏ Q : MaximalSpectrum (v.Completion ⊗[K] L'),
        f ((extension hv Q).under L) ^ finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal) =
      ∏ P : MaximalSpectrum (v.Completion ⊗[K] L), f (extension hv P) ^
        ∑ Q with (extension hv Q).LiesOver (extension hv P),
          finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal) := by
  classical
  -- The maximal ideal of `v.Completion ⊗[K] L` below each `Q`.
  choose below hbelow using fun Q : MaximalSpectrum (v.Completion ⊗[K] L') ↦
    exists_extension_eq hv ((extension hv Q).under L)
  simp_rw [← hbelow]
  rw [← Finset.prod_fiberwise Finset.univ below]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [Finset.prod_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2],
    Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun Q _ ↦ ?_) fun _ _ ↦ rfl
  rw [liesOver_iff, ← hbelow, extension_inj]

/-- **Local degrees in a tower.** Let `L' / L / K` be finite extensions with
`v.Completion ⊗[K] L'` reduced, and let `P` be a maximal ideal of `v.Completion ⊗[K] L`. The local
degrees `[L'_Q : K_v]` of the maximal ideals `Q` of `v.Completion ⊗[K] L'` whose extension of `v`
lies over the extension attached to `P` add up to `[L_P : K_v] [L' : L]`. -/
theorem sum_finrank_quotient_eq_finrank_quotient_mul_finrank [IsReduced (v.Completion ⊗[K] L')]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L'))]
    [DecidablePred fun Q : MaximalSpectrum (v.Completion ⊗[K] L') ↦
      (extension hv Q).LiesOver (extension hv P)] :
    ∑ Q with (extension hv Q).LiesOver (extension hv P),
        finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal) =
      finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) * finrank L L' := by
  -- `v.Completion ⊗[K] L` embeds in `v.Completion ⊗[K] L'`, so it is reduced too.
  have : IsReduced (v.Completion ⊗[K] L) := isReduced_of_injective
    (Algebra.TensorProduct.map (AlgHom.id K v.Completion) (IsScalarTower.toAlgHom K L L')).toRingHom
    (Module.Flat.lTensor_preserves_injective_linearMap (M := v.Completion)
      (IsScalarTower.toAlgHom K L L').toLinearMap (algebraMap L L').injective)
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  have := Fintype.ofFinite (MaximalSpectrum (v.Completion ⊗[K] L))
  classical
  -- The local degrees above each `P`, and the identity they satisfy at every `y ∈ L`: by the local
  -- norm formulas over `L'` and over `L`, both products are
  -- `v (N_{L'/K} y) = v (N_{L/K} y) ^ [L' : L]`.
  set a : MaximalSpectrum (v.Completion ⊗[K] L) → ℕ := fun P ↦
    ∑ Q with (extension hv Q).LiesOver (extension hv P),
      finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal)
  set n : MaximalSpectrum (v.Completion ⊗[K] L) → ℕ := fun P ↦
    finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal)
  have key (y : L) :
      ∏ P, extension hv P y ^ a P = ∏ P, extension hv P y ^ (n P * finrank L L') := by
    have h := prod_extension_pow_finrank hv (algebraMap L L' y)
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow, map_pow,
      ← prod_extension_pow_finrank hv y, ← Finset.prod_pow] at h
    simp_rw [← pow_mul] at h
    rw [← h]
    exact (prod_under_extension_pow_finrank_eq_prod_pow_sum hv L' fun u ↦ u y).symm
  by_cases hnt : v.IsNontrivial
  · -- Evaluate `key` at an element `y` with `extension hv P y = v c < 1` and with
    -- `extension hv P' y = 1` at every other `P'`; then `v c ^ a P = v c ^ (n P * [L' : L])`.
    obtain ⟨c, hc0, hc1⟩ := hnt.exists_abv_lt_one
    obtain ⟨y, hy⟩ := exists_extension_apply_eq_ite hv P hc0
    have h := key y
    simp only [hy, ite_pow, one_pow, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
    convert pow_right_injective₀ (v.pos hc0) hc1.ne h
  · -- Over a trivial `v`, `v.Completion ⊗[K] L` and `v.Completion ⊗[K] L'` have one maximal ideal.
    have := subsingleton_maximalSpectrum_of_not_isNontrivial (L := L) hnt
    have := subsingleton_maximalSpectrum_of_not_isNontrivial (L := L') hnt
    have hall (Q : MaximalSpectrum (v.Completion ⊗[K] L')) :
        (extension hv Q).LiesOver (extension hv P) := by
      obtain ⟨P', hP'⟩ := exists_extension_eq hv ((extension hv Q).under L)
      rw [liesOver_iff, ← hP', Subsingleton.elim P' P]
    simp only [hall, Finset.sum_filter, ↓reduceIte]
    -- Both sides are computed from the tower law `[L' : K] = [L : K] [L' : L]`.
    calc ∑ Q : MaximalSpectrum (v.Completion ⊗[K] L'), finrank v.Completion (_ ⧸ Q.asIdeal)
        = finrank K L' := by
          rw [IsArtinianRing.sum_finrank_quotient_maximalSpectrum, Module.finrank_baseChange]
      _ = (∑ P' : MaximalSpectrum (v.Completion ⊗[K] L), finrank v.Completion (_ ⧸ P'.asIdeal)) *
            finrank L L' := by
          rw [IsArtinianRing.sum_finrank_quotient_maximalSpectrum, Module.finrank_baseChange,
            Module.finrank_mul_finrank]
      _ = _ := by rw [Fintype.sum_subsingleton _ P]

/-- **Grouping the extensions to `L'` by their restriction to `L`.** If `v.Completion ⊗[K] L'` is
reduced, a product over the maximal ideals `Q` of `v.Completion ⊗[K] L'` of
`f ((extension hv Q).under L) ^ [L'_Q : K_v]` is the product over the maximal ideals `P` of
`v.Completion ⊗[K] L` of `f (extension hv P) ^ ([L_P : K_v] [L' : L])`. -/
theorem prod_under_extension_pow_finrank [IsReduced (v.Completion ⊗[K] L')]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L'))]
    [Fintype (MaximalSpectrum (v.Completion ⊗[K] L))] {M : Type*} [CommMonoid M]
    (f : AbsoluteValue L ℝ → M) :
    ∏ Q : MaximalSpectrum (v.Completion ⊗[K] L'),
        f ((extension hv Q).under L) ^ finrank v.Completion (v.Completion ⊗[K] L' ⧸ Q.asIdeal) =
      ∏ P : MaximalSpectrum (v.Completion ⊗[K] L),
        f (extension hv P) ^ (finrank v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal) *
          finrank L L') := by
  classical
  rw [prod_under_extension_pow_finrank_eq_prod_pow_sum hv L' f]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [sum_finrank_quotient_eq_finrank_quotient_mul_finrank hv P L']

end Tower

end AbsoluteValue
