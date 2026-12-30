/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.Normed.Field.WithAbs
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
  exact (Algebra.norm_eq_of_ringEquiv e (RingHom.ext fun _ ↦ rfl) z).trans
    (by rw [Algebra.norm_self, MonoidHom.id_apply])

private theorem extensionEmbeddingOf_norm_of_isReal (hv : v.IsReal) (z : ℂ) :
    letI := (extensionEmbeddingOf v σ).toAlgebra
    extensionEmbeddingOf v σ (Algebra.norm v.Completion z) = Complex.normSq z := by
  let := (extensionEmbeddingOf v σ).toAlgebra
  rw [extensionEmbeddingOf_of_isReal σ hv, ← Algebra.norm_complex_apply,
    ← Algebra.norm_eq_of_ringEquiv (ringEquivRealOfIsReal hv)
      (RingHom.ext fun x ↦ (extensionEmbeddingOf_of_isReal σ hv x).symm) z,
    ringEquivRealOfIsReal_apply]

variable (v)

/-- **The norm `ℂˣ → K_vˣ` along a complex embedding.** The extension of `σ` to the completion `K_v`
makes `ℂ` a finite extension of `K_v`, and this is its norm. At a complex place it inverts the
extension of `σ` (`extensionEmbeddingOf_complexNorm_of_isComplex`); at a real place it is `z ↦ |z|²`
(`extensionEmbeddingOf_complexNorm_of_isReal`). -/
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

/-- The norm `ℂˣ → K_vˣ` along `σ` is the norm of the algebra given by the extension of `σ`. -/
theorem coe_complexNorm (z : ℂˣ) :
    letI := (extensionEmbeddingOf v σ).toAlgebra
    (complexNorm v σ z : v.Completion) = Algebra.norm v.Completion (z : ℂ) :=
  letI := (extensionEmbeddingOf v σ).toAlgebra
  TauCeti.Algebra.coe_normUnits v.Completion z

variable {v}

/-- At a complex place the norm `ℂˣ → K_vˣ` along `σ` inverts the extension of `σ`. -/
theorem extensionEmbeddingOf_complexNorm_of_isComplex (hv : v.IsComplex) (z : ℂˣ) :
    extensionEmbeddingOf v σ (complexNorm v σ z : v.Completion) = z := by
  rw [coe_complexNorm, extensionEmbeddingOf_norm_of_isComplex σ hv]

/-- At a real place the norm `ℂˣ → K_vˣ` is `z ↦ |z|²`. -/
theorem extensionEmbeddingOf_complexNorm_of_isReal (hv : v.IsReal) (z : ℂˣ) :
    extensionEmbeddingOf v σ (complexNorm v σ z : v.Completion) = Complex.normSq z := by
  rw [coe_complexNorm, extensionEmbeddingOf_norm_of_isReal σ hv]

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

/-- For `w` above `v`, the extension to `L_w` of an embedding `τ` of `L` restricts on `K_v` to the
extension of the restriction of `τ` to `K`. -/
theorem extensionEmbeddingOf_algebraMap_completion (h : mk τ = w) (x : v.Completion) :
    extensionEmbeddingOf w τ (algebraMap v.Completion w.Completion x) =
      extensionEmbeddingOf v (τ.comp (algebraMap K L)) x := by
  have hv : mk (τ.comp (algebraMap K L)) = v := by
    rw [← comap_mk, h, LiesOver.comap_eq w v]
  refine DFunLike.congr_fun (eq_extensionEmbeddingOf hv
    (f := (extensionEmbeddingOf w τ).comp (algebraMap v.Completion w.Completion))
    ((continuous_extensionEmbeddingOf w τ).comp (continuous_algebraMap _ _)) fun y ↦ ?_) x
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K v.Completion w.Completion,
    IsScalarTower.algebraMap_apply K L w.Completion, extensionEmbeddingOf_algebraMap h,
    RingHom.comp_apply]

/-- **Transitivity of the norm** in the tower `K_v ⊆ L_w ⊆ ℂ`. -/
theorem normUnits_complexNorm (h : mk τ = w) (z : ℂˣ) :
    TauCeti.Algebra.normUnits v.Completion (complexNorm w τ z) =
      complexNorm v (τ.comp (algebraMap K L)) z := by
  let := (extensionEmbeddingOf w τ).toAlgebra
  let := (extensionEmbeddingOf v (τ.comp (algebraMap K L))).toAlgebra
  have : IsScalarTower v.Completion w.Completion ℂ :=
    .of_algebraMap_eq fun x ↦ (extensionEmbeddingOf_algebraMap_completion h x).symm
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
    refine DFunLike.congr_fun (eq_extensionEmbeddingOf h (f := (extensionEmbeddingOf w _).comp
        (AbsoluteValue.Completion.congr e he : v.Completion →+* w.Completion))
      ((continuous_extensionEmbeddingOf w _).comp (AbsoluteValue.Completion.continuous_congr he))
      fun y ↦ ?_) x
    refine (congrArg _ (AbsoluteValue.Completion.congr_algebraMap he y)).trans ?_
    refine (extensionEmbeddingOf_algebraMap hw _).trans ?_
    simp
  refine Units.ext ((extensionEmbeddingOf w (σ.comp (e.symm : L →+* K))).injective ?_)
  refine (hc _).trans ?_
  rcases v.isReal_or_isComplex with hv | hv
  · rw [extensionEmbeddingOf_complexNorm_of_isReal _ hv,
      extensionEmbeddingOf_complexNorm_of_isReal _ ((isReal_comap_iff e).1 (hvw ▸ hv))]
  · rw [extensionEmbeddingOf_complexNorm_of_isComplex _ hv,
      extensionEmbeddingOf_complexNorm_of_isComplex _ (.of_comap (e : K →+* L) (hvw ▸ hv))]

end NumberField.InfinitePlace.Completion
