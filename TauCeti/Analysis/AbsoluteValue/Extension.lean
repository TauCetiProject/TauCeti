/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.RingTheory.Artinian.EquivPi
import TauCeti.RingTheory.NormTrace.BaseChange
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

## Main definitions

* `AbsoluteValue.extension hv P`: the absolute value on `L` above `v` attached to the maximal ideal
  `P` of `v.Completion ⊗[K] L`.
* `AbsoluteValue.maximalSpectrumEquivLiesOver hv`: the bijection between the maximal ideals of
  `v.Completion ⊗[K] L` and the absolute values on `L` lying over `v`.

## Main results

* `AbsoluteValue.extension_algebraMap`, `AbsoluteValue.liesOver_extension`: it extends `v`.
* `AbsoluteValue.isNonarchimedean_extension`: it is nonarchimedean.
* `AbsoluteValue.extension_pow_finrank`: its power by the local degree is the absolute value of the
  local norm.
* `AbsoluteValue.exists_extension_eq`, `AbsoluteValue.extension_injective`: every absolute value on
  `L` over `v` is some `extension hv P`, for a unique `P`.
* `AbsoluteValue.exists_forall_spectralNorm_sub_lt`: `L` is dense in `v.Completion ⊗[K] L` for the
  spectral norms of all the residue fields at once.
* `AbsoluteValue.finite_setOf_liesOver`: `v` has finitely many extensions to `L`.
* `AbsoluteValue.prod_extension_pow_finrank`:
  `∏_P (extension hv P y) ^ [L_P : K_v] = v (N_{L/K} y)`.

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
  have h := ((Ideal.Quotient.mkₐ K P.asIdeal).comp
    (Algebra.TensorProduct.includeRight (R := K) (A := v.Completion) (B := L))).commutes a
  rw [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, Ideal.Quotient.mkₐ_eq_mk,
    IsScalarTower.algebraMap_apply K v.Completion (v.Completion ⊗[K] L ⧸ P.asIdeal)] at h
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
  let := Completion.algebraOfLiesOver v w
  let : NormedAlgebra v.Completion w.Completion :=
    { norm_smul_le c x := by
        rw [Algebra.smul_def, norm_mul, Completion.algebraMap_apply_of_liesOver,
          Completion.norm_map] }
  let g : L →ₐ[K] w.Completion :=
    { algebraMap L w.Completion with
      commutes' a := by
        simp [Completion.algebraMap_def, WithAbs.algebraMap_right_apply] }
  -- The `v.Completion`-algebra map `v.Completion ⊗[K] L → w.Completion`; its kernel is prime, as
  -- `w.Completion` is a field, hence maximal, as `v.Completion ⊗[K] L` is Artinian.
  let φ : v.Completion ⊗[K] L →ₐ[v.Completion] w.Completion :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) g fun _ _ ↦ .all _ _
  have : IsArtinianRing (v.Completion ⊗[K] L) := .of_finite v.Completion _
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let P : MaximalSpectrum (v.Completion ⊗[K] L) := ⟨RingHom.ker φ, inferInstance⟩
  let ψ : (v.Completion ⊗[K] L ⧸ P.asIdeal) →ₐ[v.Completion] w.Completion :=
    Ideal.Quotient.liftₐ P.asIdeal φ fun _ ha ↦ ha
  refine ⟨P, AbsoluteValue.ext fun y ↦ ?_⟩
  have hψ : ψ (Ideal.Quotient.mk P.asIdeal ((1 : v.Completion) ⊗ₜ[K] y)) =
      algebraMap L w.Completion y := by
    have h := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp P.asIdeal φ fun _ ha ↦ ha)
      ((1 : v.Completion) ⊗ₜ[K] y)
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    exact h.trans (by simp [φ, g])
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

/-! When `K_v` is geometrically reduced over `K`, as for the completions of a generalized global
field, the reducedness hypothesis above holds for every finite extension `L`. -/

example [Algebra.IsGeometricallyReduced K v.Completion] : IsReduced (v.Completion ⊗[K] L) :=
  TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced L

end AbsoluteValue
