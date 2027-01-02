/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.ComplexNorm

/-!
# Idele classes concentrated at one archimedean place

Let `K` be a number field. A complex embedding `τ` of `K` makes `ℂ` an extension of the completion
of `K` at the place of `τ`. The norm of this extension, followed by the inclusion of the completion,
is a continuous homomorphism `ℂˣ → C_K` to the idele class group. An infinite place `v` of `K` also
gives a continuous homomorphism `ℝˣ → C_K`, because `ℝ ⊆ K_v`.

For an extension `L/K` the homomorphisms `ℂˣ → C_L` and `ℂˣ → C_K` of an embedding of `L` and of its
restriction to `K` are compatible with the norm `C_L → C_K`, and the homomorphisms of `ℝˣ` are
compatible with the extension `C_K → C_L` of idele classes. Automorphisms permute both.

## Main definitions

* `TauCeti.GlobalNumberFields.complexIdeleClassMap τ`: the homomorphism `ℂˣ →ₜ* C_K` of a complex
  embedding `τ` of `K`.
* `TauCeti.GlobalNumberFields.realIdeleClassMap v`: the homomorphism `ℝˣ →ₜ* C_K` of an infinite
  place `v` of `K`.

## Main results

All in the namespace `TauCeti.GlobalNumberFields`:

* `ideleClassNormMap_complexIdeleClassMap`: compatibility with the norm.
* `smul_complexIdeleClassMap`, `smul_realIdeleClassMap`: the action of automorphisms.
* `smul_complexIdeleClassMap_of_isConj`: a complex conjugation of `τ` acts as conjugation of `ℂˣ`.
* `complexIdeleClassMap_of_isReal`, `complexIdeleClassMap_ofReal`: the comparison of the two kinds
  of homomorphisms.
* `ideleClassExtension_realIdeleClassMap`,
  `ideleClassExtension_realIdeleClassMap_eq_prod_smul`: the extension to `L` of an idele class
  concentrated at one infinite place, as a product over the places above it, and as a product of
  conjugates if `L/K` is Galois.
* `realIdeleClassMap_injective`, `realIdeleClassMap_left_inj`: the homomorphism of an infinite
  place is injective and determines the place.
* `complexIdeleClassMap_injective`, `complexIdeleClassMap_left_inj`: an embedding that is not
  real gives an injective homomorphism, and every embedding is determined by its homomorphism.
* `coe_ideleClassNorm_realIdeleClassMap`, `coe_ideleClassNorm_complexIdeleClassMap`: the norms of
  the idele classes in the images.
-/

public section

noncomputable section

open NumberField NumberField.ComplexEmbedding NumberField.InfinitePlace
open NumberField.InfinitePlace.Completion
open scoped AdeleGaloisAction NNReal

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **The homomorphism `ℂˣ → C_K` of a complex embedding** `τ` of `K`: the norm to the completion of
`K` at the place of `τ`, followed by the inclusion of this completion in the idele class group. -/
def complexIdeleClassMap (τ : K →+* ℂ) : ℂˣ →ₜ* IdeleClassGroup (𝓞 K) K where
  toMonoidHom := (IdeleClassGroup.ofCompletion (𝓞 K) K (mk τ)).comp (complexNorm (mk τ) τ)
  continuous_toFun :=
    (IdeleClassGroup.continuous_ofCompletion _ _ _).comp (complexNorm (mk τ) τ).continuous

/-- The value of `complexIdeleClassMap τ` at `z` is concentrated at each infinite place `v` that is
the place of `τ`, with the norm of `z` as coordinate. -/
theorem complexIdeleClassMap_apply {τ : K →+* ℂ} {v : InfinitePlace K} (h : mk τ = v) (z : ℂˣ) :
    complexIdeleClassMap τ z = IdeleClassGroup.ofCompletion (𝓞 K) K v (complexNorm v τ z) := by
  subst h
  rfl

/-- **The homomorphism `ℝˣ → C_K` of an infinite place** `v` of `K`: the inclusion `ℝ ⊆ K_v`,
followed by the inclusion of the completion `K_v` in the idele class group. -/
def realIdeleClassMap (v : InfinitePlace K) : ℝˣ →ₜ* IdeleClassGroup (𝓞 K) K where
  toMonoidHom := (IdeleClassGroup.ofCompletion (𝓞 K) K v).comp (Units.map (Completion.ofReal v))
  continuous_toFun := (IdeleClassGroup.continuous_ofCompletion _ _ _).comp
    ((continuous_ofReal v).units_map _)

/-- The value of `realIdeleClassMap v` at `r` is concentrated at `v`, with coordinate `r`. -/
theorem realIdeleClassMap_apply (v : InfinitePlace K) (r : ℝˣ) :
    realIdeleClassMap v r =
      IdeleClassGroup.ofCompletion (𝓞 K) K v (Units.map (Completion.ofReal v).toMonoidHom r) :=
  (rfl)

/-- The homomorphism `ℝˣ → C_K` of an infinite place is injective. -/
theorem realIdeleClassMap_injective (v : InfinitePlace K) :
    Function.Injective (realIdeleClassMap v) := fun r r' h ↦ by
  rw [realIdeleClassMap_apply, realIdeleClassMap_apply] at h
  exact Units.map_injective (Completion.ofReal v).injective
    (IdeleClassGroup.ofCompletion_injective (RingOfIntegers.not_isField K) v h)

/-- An infinite place is determined by its homomorphism `ℝˣ → C_K`. -/
@[simp]
theorem realIdeleClassMap_left_inj {v v' : InfinitePlace K} :
    realIdeleClassMap v = realIdeleClassMap v' ↔ v = v' := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  let two : ℝˣ := Units.mk0 2 two_ne_zero
  have h1 : Units.map (Completion.ofReal v).toMonoidHom two = 1 :=
    IdeleClassGroup.eq_one_of_ofCompletion_eq_ofCompletion (RingOfIntegers.not_isField K) hne
      (by rw [← realIdeleClassMap_apply, ← realIdeleClassMap_apply, h])
  have h2 := congrArg Units.val
    (Units.map_injective (Completion.ofReal v).injective (h1.trans (map_one _).symm))
  norm_num [two] at h2

/-- The homomorphism of the conjugate embedding is the homomorphism of `τ` composed with complex
conjugation. -/
@[simp]
theorem complexIdeleClassMap_conjugate (τ : K →+* ℂ) (z : ℂˣ) :
    complexIdeleClassMap (conjugate τ) z = complexIdeleClassMap τ (star z) := by
  rw [complexIdeleClassMap_apply (mk_conjugate_eq τ), complexNorm_conjugate rfl,
    complexIdeleClassMap_apply rfl]

/-- For a real embedding `τ` the homomorphism `ℂˣ → C_K` is `z ↦ |z|²` followed by the homomorphism
`ℝˣ → C_K` of the place of `τ`. -/
theorem complexIdeleClassMap_of_isReal {τ : K →+* ℂ} (hτ : ComplexEmbedding.IsReal τ) (z : ℂˣ) :
    complexIdeleClassMap τ z = realIdeleClassMap (mk τ) (Units.map Complex.normSq z) := by
  have h : (mk τ).IsReal := isReal_mk_iff.2 hτ
  rw [complexIdeleClassMap_apply rfl, realIdeleClassMap_apply]
  refine congrArg _ (Units.ext ((extensionEmbeddingOf (mk τ) τ).injective ?_))
  rw [extensionEmbeddingOf_complexNorm_of_isReal _ h, extensionEmbeddingOf_of_isReal _ h]
  simp

/-- For an embedding `τ` that is not real the homomorphism `ℂˣ → C_K` restricts on `ℝˣ` to the
homomorphism of the place of `τ`. -/
theorem complexIdeleClassMap_ofReal {τ : K →+* ℂ} (hτ : ¬ComplexEmbedding.IsReal τ) (r : ℝˣ) :
    complexIdeleClassMap τ (Units.map (algebraMap ℝ ℂ).toMonoidHom r) =
      realIdeleClassMap (mk τ) r := by
  have h : (mk τ).IsComplex := isComplex_mk_iff.2 hτ
  rw [complexIdeleClassMap_apply rfl, realIdeleClassMap_apply]
  refine congrArg _ (Units.ext ((extensionEmbeddingOf (mk τ) τ).injective ?_))
  rw [extensionEmbeddingOf_complexNorm_of_isComplex _ h]
  simp

/-- An embedding that is not real gives an injective homomorphism `ℂˣ → C_K`. -/
theorem complexIdeleClassMap_injective {τ : K →+* ℂ} (hτ : ¬ComplexEmbedding.IsReal τ) :
    Function.Injective (complexIdeleClassMap τ) := fun z z' h ↦ by
  rw [complexIdeleClassMap_apply rfl, complexIdeleClassMap_apply rfl] at h
  exact complexNorm_injective τ (isComplex_mk_iff.2 hτ)
    (IdeleClassGroup.ofCompletion_injective (RingOfIntegers.not_isField K) _ h)

/-- An embedding is determined by its homomorphism `ℂˣ → C_K`. -/
@[simp]
theorem complexIdeleClassMap_left_inj {τ τ' : K →+* ℂ} :
    complexIdeleClassMap τ = complexIdeleClassMap τ' ↔ τ = τ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmk : mk τ = mk τ' := by
    by_contra hne
    let two : ℂˣ := Units.mk0 2 two_ne_zero
    have h1 : complexNorm (mk τ) τ two = 1 :=
      IdeleClassGroup.eq_one_of_ofCompletion_eq_ofCompletion (RingOfIntegers.not_isField K) hne
        (by rw [← complexIdeleClassMap_apply rfl, ← complexIdeleClassMap_apply rfl, h])
    have h2 : extensionEmbeddingOf (mk τ) τ (complexNorm (mk τ) τ two : (mk τ).Completion) = 1 := by
      rw [h1, Units.val_one, map_one]
    rcases (mk τ).isReal_or_isComplex with hv | hv
    · rw [extensionEmbeddingOf_complexNorm_of_isReal _ hv] at h2
      norm_num [two, Complex.normSq_apply] at h2
    · rw [extensionEmbeddingOf_complexNorm_of_isComplex _ hv] at h2
      norm_num [two] at h2
  refine (mk_eq_iff.1 hmk).elim id fun hc ↦ ?_
  by_cases hτ : ComplexEmbedding.IsReal τ
  · exact (ComplexEmbedding.isReal_iff.1 hτ).symm.trans hc
  -- If `τ'` were the conjugate of `τ`, complex conjugation would be trivial.
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hi : i = star i := complexIdeleClassMap_injective hτ <| by
    rw [← complexIdeleClassMap_conjugate, hc, h]
  exact absurd (congrArg (fun u : ℂˣ ↦ (u : ℂ).im) hi) (by norm_num [i])

/-- The idele class norm of the class of a real number `r` at an infinite place `v` is `|r|` if `v`
is real, and `|r|²` if `v` is complex. -/
@[simp]
theorem coe_ideleClassNorm_realIdeleClassMap (v : InfinitePlace K) (r : ℝˣ) :
    ((ideleClassNorm (realIdeleClassMap v r) : ℝ≥0) : ℝ) = |(r : ℝ)| ^ v.mult := by
  rw [realIdeleClassMap_apply, IdeleClassGroup.ofCompletion_apply, ideleClassNorm_mk,
    coe_ideleNorm_ofCompletion, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    completionNormalizedAbsValue_ofReal]

/-- The idele class norm on the image of the homomorphism `ℂˣ → C_K` of a complex embedding is
`z ↦ |z|²`, whether or not the embedding is real. -/
@[simp]
theorem coe_ideleClassNorm_complexIdeleClassMap (τ : K →+* ℂ) (z : ℂˣ) :
    ((ideleClassNorm (complexIdeleClassMap τ z) : ℝ≥0) : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  rw [complexIdeleClassMap_apply rfl, IdeleClassGroup.ofCompletion_apply, ideleClassNorm_mk,
    coe_ideleNorm_ofCompletion, completionNormalizedAbsValue_complexNorm]

end NumberField

/-! ### Extensions of number fields -/

section Extension

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- **Compatibility with the norm.** The norm `C_L → C_K` takes the homomorphism of an embedding `τ`
of `L` to that of its restriction to `K`. -/
@[simp]
theorem ideleClassNormMap_complexIdeleClassMap [NumberField K] (τ : L →+* ℂ) (z : ℂˣ) :
    ideleClassNormMap K L (complexIdeleClassMap τ z) =
      complexIdeleClassMap (τ.comp (algebraMap K L)) z := by
  have : (mk τ).LiesOver (mk (τ.comp (algebraMap K L))) :=
    liesOver_iff_comap_eq.2 (comap_mk τ _)
  rw [complexIdeleClassMap_apply rfl, complexIdeleClassMap_apply rfl,
    ideleClassNormMap_ofCompletion (mk (τ.comp (algebraMap K L))), normUnits_complexNorm rfl]

/-- An automorphism `g` of `L/K` takes the homomorphism `ℂˣ → C_L` of an embedding `τ` to that of
`τ ∘ g⁻¹`. -/
@[simp]
theorem smul_complexIdeleClassMap (g : L ≃ₐ[K] L) (τ : L →+* ℂ) (z : ℂˣ) :
    g • complexIdeleClassMap τ z = complexIdeleClassMap (τ.comp (g.symm : L →+* L)) z := by
  have hg (x : L) : mk (τ.comp (g.symm : L →+* L)) (g x) = mk τ x := by simp
  rw [complexIdeleClassMap_apply rfl, complexIdeleClassMap_apply rfl,
    IdeleClassGroup.smul_ofCompletion g hg, unitsMap_congr_complexNorm rfl,
    ← AlgEquiv.symm_toRingEquiv, AlgEquiv.toRingEquiv_toRingHom]

/-- If `c` is the complex conjugation of the embedding `τ`, it acts on the image of the homomorphism
of `τ` as complex conjugation. -/
theorem smul_complexIdeleClassMap_of_isConj {τ : L →+* ℂ} {c : L ≃ₐ[K] L} (hc : IsConj τ c)
    (z : ℂˣ) : c • complexIdeleClassMap τ z = complexIdeleClassMap τ (star z) := by
  rw [smul_complexIdeleClassMap, ← complexIdeleClassMap_conjugate]
  exact congrArg (complexIdeleClassMap · z)
    (RingHom.ext fun x ↦ by simpa using hc.symm.eq x)

/-- An automorphism `g` of `L/K` takes the homomorphism `ℝˣ → C_L` of an infinite place `w` to that
of `g • w`. -/
@[simp]
theorem smul_realIdeleClassMap (g : L ≃ₐ[K] L) (w : InfinitePlace L) (r : ℝˣ) :
    g • realIdeleClassMap w r = realIdeleClassMap (g • w) r := by
  rw [realIdeleClassMap_apply, realIdeleClassMap_apply,
    IdeleClassGroup.smul_ofCompletion g (w' := g • w) (by simp)]
  exact congrArg _ (Units.ext (by simp))

variable (L) in
/-- **The extension to `L` of an idele class concentrated at one infinite place** `v` of `K`, with
a real coordinate `r`, is the product of the classes concentrated at the places above `v` with the
same coordinate. -/
theorem ideleClassExtension_realIdeleClassMap [NumberField K] (v : InfinitePlace K) (r : ℝˣ) :
    ideleClassExtension K L (realIdeleClassMap v r) =
      ∏ᶠ w : {w : InfinitePlace L // w.LiesOver v}, realIdeleClassMap w.val r := by
  rw [realIdeleClassMap_apply, ideleClassExtension_ofCompletion]
  refine finprod_congr fun w ↦ ?_
  have := w.property
  rw [realIdeleClassMap_apply]
  exact congrArg _ (Units.ext (by simp))

/-- **The extension to a Galois extension `L/K` of an idele class concentrated at one infinite
place** `v` of `K`, with a real coordinate `r`. Let `w` be a place above `v` and let `t i` represent
the left cosets of the decomposition group of `w`. Then the extension is the product of the
conjugates under `t i` of the class concentrated at `w` with coordinate `r`. -/
theorem ideleClassExtension_realIdeleClassMap_eq_prod_smul [NumberField K] [IsGalois K L]
    (w : InfinitePlace L) {ι : Type*} [Fintype ι] {H : Subgroup (L ≃ₐ[K] L)}
    (hH : H = MulAction.stabilizer _ w) (t : ι → L ≃ₐ[K] L)
    (ht : Function.Bijective fun i ↦ (t i : (L ≃ₐ[K] L) ⧸ H)) (r : ℝˣ) :
    ideleClassExtension K L (realIdeleClassMap (w.comap (algebraMap K L)) r) =
      ∏ i, t i • realIdeleClassMap w r := by
  rw [realIdeleClassMap_apply, ideleClassExtension_ofCompletion_eq_prod_smul _ w hH t ht]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg (t i • ·) ?_
  rw [realIdeleClassMap_apply]
  exact congrArg _ (Units.ext (by simp))

end Extension

end TauCeti.GlobalNumberFields
