/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.Normed.Field.WithAbs
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Embedding
public import TauCeti.RingTheory.Norm.Units
import Mathlib.RingTheory.Complex
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension

/-!
# The norm from `ℂ` to an archimedean completion

Let `v` be an infinite place of a field `K` and let `σ : K →+* ℂ` be a complex embedding that
induces `v`. The continuous extension of `σ` makes `ℂ` an extension of the completion `K_v`, of
degree one if `v` is complex and of degree two if `v` is real. This file studies the norm
`ℂˣ → K_vˣ` of this extension. At a complex place it is the inverse of the isomorphism `K_vˣ ≃ ℂˣ`
that extends `σ`; at a real place it is `z ↦ |z|²`.

With this norm the two kinds of places can be treated together: it is compatible with the norms
`L_wˣ → K_vˣ` of an extension `L/K` and with field isomorphisms, and replacing `σ` by its
complex conjugate composes it with complex conjugation.

## Main definitions

* `NumberField.InfinitePlace.Completion.complexNorm v σ`: the norm `ℂˣ →ₜ* K_vˣ` along `σ`.

## Main results

All in the namespace `NumberField.InfinitePlace.Completion`:

* `extensionEmbeddingOf_complexNorm_of_isComplex`, `extensionEmbeddingOf_complexNorm_of_isReal`: the
  values of the norm.
* `completionNormalizedAbsValue_complexNorm`: the normalized absolute value of the norm of `z` is
  `|z|²`.
* `normUnits_complexNorm`: transitivity of the norm in `K_v ⊆ L_w ⊆ ℂ`.
* `complexNorm_conjugate`: the norm along the conjugate embedding.
* `unitsMap_congr_complexNorm`: compatibility with field isomorphisms.
-/

public section

noncomputable section

open NumberField.ComplexEmbedding
open scoped ComplexConjugate

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] {v : InfinitePlace K}

section Values

variable (σ : K →+* ℂ)

private theorem extensionEmbeddingOf_norm_of_isComplex (hv : v.IsComplex) (z : ℂ) :
    letI := (extensionEmbeddingOf v σ).toAlgebra
    extensionEmbeddingOf v σ (Algebra.norm v.Completion z) = z := by
  let := (extensionEmbeddingOf v σ).toAlgebra
  let e : v.Completion ≃+* ℂ := RingEquiv.ofBijective (extensionEmbeddingOf v σ)
    ⟨RingHom.injective _, surjective_extensionEmbeddingOf_of_isComplex σ hv⟩
  have he (x : v.Completion) : e x = extensionEmbeddingOf v σ x := RingEquiv.ofBijective_apply ..
  have hnorm := Algebra.norm_eq_of_ringEquiv e (RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.coe_coe, he, Algebra.algebraMap_self_apply,
      RingHom.algebraMap_toAlgebra]) z
  rwa [he, Algebra.norm_self, MonoidHom.id_apply] at hnorm

private theorem extensionEmbeddingOf_norm_of_isReal (hv : v.IsReal) (z : ℂ) :
    letI := (extensionEmbeddingOf v σ).toAlgebra
    extensionEmbeddingOf v σ (Algebra.norm v.Completion z) = Complex.normSq z := by
  let := (extensionEmbeddingOf v σ).toAlgebra
  rw [extensionEmbeddingOf_of_isReal σ hv, ← Algebra.norm_complex_apply,
    ← Algebra.norm_eq_of_ringEquiv (ringEquivRealOfIsReal hv)
      (RingHom.ext fun x ↦ by
        rw [RingHom.comp_apply, RingHom.coe_coe, ringEquivRealOfIsReal_apply,
          Complex.coe_algebraMap, RingHom.algebraMap_toAlgebra,
          extensionEmbeddingOf_of_isReal σ hv]) z,
    ringEquivRealOfIsReal_apply]

variable (v)

/-- **The norm `ℂˣ → K_vˣ` along a complex embedding** `σ` that induces `v`. The extension of `σ` to
the completion `K_v` makes `ℂ` a finite extension of `K_v`, and this is its norm. At a complex place
it inverts the extension of `σ` (`extensionEmbeddingOf_complexNorm_of_isComplex`); at a real place
it is `z ↦ |z|²` (`extensionEmbeddingOf_complexNorm_of_isReal`).

If `σ` does not induce `v`, this is the norm along the junk value `extensionEmbeddingOf v σ`, which
does not extend `σ`. -/
def complexNorm : ℂˣ →ₜ* v.Completionˣ where
  toMonoidHom :=
    letI := (extensionEmbeddingOf v σ).toAlgebra
    TauCeti.Algebra.normUnits v.Completion
  continuous_toFun := by
    let := (extensionEmbeddingOf v σ).toAlgebra
    refine (Continuous.units_map (Algebra.norm v.Completion : ℂ →* v.Completion) ?_).congr
      (DFunLike.congr_fun (TauCeti.Algebra.unitsMap_norm_eq_normUnits v.Completion))
    -- `K_v` has the topology induced by the isometry to `ℂ`.
    refine (isometry_extensionEmbeddingOf v σ).isEmbedding.continuous_iff.2 ?_
    rcases v.isReal_or_isComplex with hv | hv
    · exact (Complex.continuous_ofReal.comp Complex.continuous_normSq).congr fun z ↦
        (extensionEmbeddingOf_norm_of_isReal σ hv z).symm
    · exact continuous_id.congr fun z ↦ (extensionEmbeddingOf_norm_of_isComplex σ hv z).symm

/-- The norm `ℂˣ → K_vˣ` along `σ` is the norm of the algebra given by
`extensionEmbeddingOf v σ`. -/
theorem coe_complexNorm (z : ℂˣ) :
    letI := (extensionEmbeddingOf v σ).toAlgebra
    (complexNorm v σ z : v.Completion) = Algebra.norm v.Completion (z : ℂ) :=
  letI := (extensionEmbeddingOf v σ).toAlgebra
  TauCeti.Algebra.coe_normUnits v.Completion z

variable {v}

/-- At a complex place the norm `ℂˣ → K_vˣ` along `σ` inverts
`extensionEmbeddingOf v σ`. -/
@[simp]
theorem extensionEmbeddingOf_complexNorm_of_isComplex (hv : v.IsComplex) (z : ℂˣ) :
    extensionEmbeddingOf v σ (complexNorm v σ z : v.Completion) = z := by
  rw [coe_complexNorm, extensionEmbeddingOf_norm_of_isComplex σ hv]

/-- At a real place the norm `ℂˣ → K_vˣ` is `z ↦ |z|²`. -/
@[simp]
theorem extensionEmbeddingOf_complexNorm_of_isReal (hv : v.IsReal) (z : ℂˣ) :
    extensionEmbeddingOf v σ (complexNorm v σ z : v.Completion) = Complex.normSq z := by
  rw [coe_complexNorm, extensionEmbeddingOf_norm_of_isReal σ hv]

/-- The normalized absolute value of the norm of `z` to `K_v` is `|z|²`, at real and at complex
places. -/
@[simp↓]
theorem completionNormalizedAbsValue_complexNorm (z : ℂˣ) :
    completionNormalizedAbsValue v (complexNorm v σ z : v.Completion) = ‖(z : ℂ)‖ ^ 2 := by
  rcases v.isReal_or_isComplex with h | h
  · rw [completionNormalizedAbsValue_of_isReal _ h, ← norm_extensionEmbeddingOf v σ,
      extensionEmbeddingOf_complexNorm_of_isReal σ h, Complex.norm_real, Complex.normSq_eq_norm_sq,
      Real.norm_of_nonneg (sq_nonneg _)]
  · rw [completionNormalizedAbsValue_of_isComplex _ h, ← norm_extensionEmbeddingOf v σ,
      extensionEmbeddingOf_complexNorm_of_isComplex σ h]

/-- At a complex place the norm `ℂˣ → K_vˣ` is injective. -/
theorem complexNorm_injective (hv : v.IsComplex) : Function.Injective (complexNorm v σ) :=
  fun z z' h ↦ Units.ext <| by
    rw [← extensionEmbeddingOf_complexNorm_of_isComplex σ hv, h,
      extensionEmbeddingOf_complexNorm_of_isComplex σ hv]

end Values

/-- **The norm along the conjugate embedding** is the norm along `σ` composed with complex
conjugation. -/
theorem complexNorm_conjugate {σ : K →+* ℂ} (h : mk σ = v) (z : ℂˣ) :
    complexNorm v (conjugate σ) z = complexNorm v σ (star z) := by
  refine Units.ext ((extensionEmbeddingOf v (conjugate σ)).injective ?_)
  conv_rhs => rw [extensionEmbeddingOf_conjugate h, RingHom.comp_apply]
  rcases v.isReal_or_isComplex with hv | hv
  · simp [extensionEmbeddingOf_complexNorm_of_isReal _ hv, Complex.normSq_conj]
  · simp [extensionEmbeddingOf_complexNorm_of_isComplex _ hv]

section Extension

variable {L : Type*} [Field L] [Algebra K L] {w : InfinitePlace L} [w.LiesOver v] {τ : L →+* ℂ}

/-- **Transitivity of the norm** in the tower `K_v ⊆ L_w ⊆ ℂ`. -/
theorem normUnits_complexNorm (h : mk τ = w) (z : ℂˣ) :
    TauCeti.Algebra.normUnits v.Completion (complexNorm w τ z) =
      complexNorm v (τ.comp (algebraMap K L)) z := by
  let := (extensionEmbeddingOf w τ).toAlgebra
  let := (extensionEmbeddingOf v (τ.comp (algebraMap K L))).toAlgebra
  have : IsScalarTower v.Completion w.Completion ℂ :=
    .of_algebraMap_eq fun x ↦ by
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
        extensionEmbeddingOf_algebraMap_completion h]
  refine Units.ext ?_
  rw [TauCeti.Algebra.coe_normUnits, coe_complexNorm, coe_complexNorm]
  exact Algebra.norm_norm

end Extension

/-- **The norm from `ℂ` is compatible with field isomorphisms.** If `e : K ≃+* L` carries the place
`v` to `w`, the isomorphism `K_v ≃ L_w` that extends `e` carries the norm along `σ` to the norm
along `σ ∘ e⁻¹`. -/
theorem unitsMap_congr_complexNorm {L : Type*} [Field L] {w : InfinitePlace L} {σ : K →+* ℂ}
    (h : mk σ = v) (e : K ≃+* L) (he : ∀ x, w (e x) = v x) (z : ℂˣ) :
    Units.map (AbsoluteValue.Completion.congr e he).toMonoidHom (complexNorm v σ z) =
      complexNorm w (σ.comp (e.symm : L →+* K)) z := by
  have hw : mk (σ.comp (e.symm : L →+* K)) = w := InfinitePlace.ext _ _ fun y ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [he, ← h]
    simp
  have hvw : v = w.comap (e : K →+* L) := InfinitePlace.ext _ _ fun x ↦ by simp [he]
  have hc (x : v.Completion) : extensionEmbeddingOf w (σ.comp (e.symm : L →+* K))
      (AbsoluteValue.Completion.congr e he x) = extensionEmbeddingOf v σ x := by
    rw [← eq_extensionEmbeddingOf h (f := (extensionEmbeddingOf w (σ.comp (e.symm : L →+* K))).comp
        (AbsoluteValue.Completion.congr e he : v.Completion →+* w.Completion))
      ((continuous_extensionEmbeddingOf w _).comp (AbsoluteValue.Completion.continuous_congr he))
      fun y ↦ ?_, RingHom.comp_apply, RingHom.coe_coe]
    rw [RingHom.comp_apply, RingHom.coe_coe, AbsoluteValue.Completion.congr_algebraMap,
      extensionEmbeddingOf_algebraMap hw]
    simp
  refine Units.ext ((extensionEmbeddingOf w (σ.comp (e.symm : L →+* K))).injective ?_)
  rw [Units.coe_map, RingEquiv.toMonoidHom, RingHom.coe_toMonoidHom, RingEquiv.coe_toRingHom, hc]
  rcases v.isReal_or_isComplex with hv | hv
  · rw [extensionEmbeddingOf_complexNorm_of_isReal _ hv,
      extensionEmbeddingOf_complexNorm_of_isReal _ ((isReal_comap_iff e).1 (hvw ▸ hv))]
  · rw [extensionEmbeddingOf_complexNorm_of_isComplex _ hv,
      extensionEmbeddingOf_complexNorm_of_isComplex _ (.of_comap (e : K →+* L) (hvw ▸ hv))]

end NumberField.InfinitePlace.Completion
