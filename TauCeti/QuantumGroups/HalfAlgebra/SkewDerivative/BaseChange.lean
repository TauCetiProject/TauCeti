/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel

import TauCeti.RingTheory.TensorProduct.AlgEquiv

/-!
# Scalar extension of the kernels of the skew derivatives

Let `f_R` be Lusztig's half algebra over a commutative ring `R`, at parameters for which the norms
of the powers of the generator `θᵢ` are not zero divisors. Then `ker Rᵢ` is a direct summand of
`f_R`, because `f_R ≃ ker Rᵢ ⊗ R[θᵢ]`. Consequently, if `S` is an `R`-algebra for which `f_S` is the
scalar extension of `f_R`, then the kernel of `Rᵢ` on `f_S` is the scalar extension of the kernel of
`Rᵢ` on `f_R`. The same holds for `ker Lᵢ`.

## Main definitions and results

* `exists_retraction_halfRemoveRightKer`: if the norms of the powers of `θᵢ` are not zero divisors,
  then `ker Rᵢ` is a direct summand of the half algebra.
* `halfRemoveRightKerMap`, `halfRemoveKerMap`: the maps of kernels induced by an algebra map
  `f_R → f_S` which preserves the generators.
* `isBaseChange_halfRemoveRightKerMap`, `isBaseChange_halfRemoveKerMap`: if the norms of
  the powers of `θᵢ` over `R` are not zero divisors, these maps are scalar extensions when
  `f_R → f_S` is.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra TensorProduct

section Summand

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ : I → I → R}
  {hχ : ∀ i j, χ i j = χ j i} {i : I}

/-- If the norms of the powers of `θᵢ` are not zero divisors, the kernel of `Rᵢ` is a direct summand
of the half algebra. -/
theorem exists_retraction_halfRemoveRightKer
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n))) :
    ∃ r : Half χ hχ →ₗ[R] halfRemoveRightKer χ hχ i, ∀ x : halfRemoveRightKer χ hχ i, r x = x := by
  let θ := halfGenerator χ hχ i
  let A := Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i)
  let B := Subalgebra.toSubmodule (Algebra.adjoin R {θ})
  have hd : A.LinearDisjoint B := linearDisjoint_halfRemoveRightKer_adjoin_halfGenerator h
  have ht : A * B = ⊤ := halfRemoveRightKer_mul_adjoin_halfGenerator_eq_top χ hχ i
  let e : A ⊗[R] B ≃ₗ[R] Half χ hχ := hd.mulMap.trans (LinearEquiv.ofTop _ ht)
  let ε : B →ₗ[R] R := (halfAugmentation χ hχ).toLinearMap ∘ₗ B.subtype
  let r : Half χ hχ →ₗ[R] A := (TensorProduct.rid R A).toLinearMap ∘ₗ ε.lTensor A ∘ₗ
    e.symm.toLinearMap
  refine ⟨r, fun x => ?_⟩
  have he : e.symm (x : Half χ hχ) =
      (⟨x, x.property⟩ : A) ⊗ₜ[R] (⟨1, Subalgebra.one_mem _⟩ : B) := by
    rw [LinearEquiv.symm_apply_eq]
    exact (mul_one (x : Half χ hχ)).symm
  simp only [r, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, LinearMap.lTensor_tmul, ε]
  simp

end Summand

section BaseChange

variable {R S I : Type*} [CommRing R] [CommRing S] [Algebra R S] [DecidableEq I]
  {χ : I → I → R} {hχ : ∀ i j, χ i j = χ j i} {χ' : I → I → S} {hχ' : ∀ i j, χ' i j = χ' j i}
  {ρ : Half χ hχ →ₐ[R] Half χ' hχ'}

/-- An algebra map from the half algebra which preserves the generators is `halfMap`. -/
private theorem eq_halfMap (hχχ' : ∀ i j, χ' i j = algebraMap R S (χ i j))
    (hρ : ∀ i, ρ (halfGenerator χ hχ i) = halfGenerator χ' hχ' i)
    {P : ∀ (χ' : I → I → S) (hχ' : ∀ i j, χ' i j = χ' j i),
      (Half χ hχ →ₐ[R] Half χ' hχ') → Prop}
    (hP : P _ (fun i j => congrArg (algebraMap R S) (hχ i j)) (halfMap S χ hχ)) : P χ' hχ' ρ := by
  obtain rfl : χ' = fun i j => algebraMap R S (χ i j) := funext₂ hχχ'
  obtain rfl : ρ = halfMap S χ hχ :=
    half_algHom_ext_generators χ hχ fun i => by rw [hρ, halfMap_generator]
  exact hP

variable (hχχ' : ∀ i j, χ' i j = algebraMap R S (χ i j))
  (hρ : ∀ i, ρ (halfGenerator χ hχ i) = halfGenerator χ' hχ' i)

include hχχ' hρ

/-- An algebra map of half algebras which preserves the generators commutes with `Rᵢ`. -/
theorem halfRemoveRight_map_of_generator (i : I) (x : Half χ hχ) :
    halfRemoveRight χ' hχ' i (ρ x) = ρ (halfRemoveRight χ hχ i x) :=
  eq_halfMap hχχ' hρ (P := fun χ' hχ' ρ =>
    halfRemoveRight χ' hχ' i (ρ x) = ρ (halfRemoveRight χ hχ i x)) (halfRemoveRight_halfMap ..)

/-- An algebra map of half algebras which preserves the generators commutes with `Lᵢ`. -/
theorem halfRemove_map_of_generator (i : I) (x : Half χ hχ) :
    halfRemove χ' hχ' i (ρ x) = ρ (halfRemove χ hχ i x) :=
  eq_halfMap hχχ' hρ (P := fun χ' hχ' ρ =>
    halfRemove χ' hχ' i (ρ x) = ρ (halfRemove χ hχ i x)) (halfRemove_halfMap ..)

omit hχχ' in
/-- An algebra map of half algebras which preserves the generators commutes with diagonal
scalings. -/
theorem halfScale_map_of_generator {c : I → R} {c' : I → S}
    (hc : ∀ i, c' i = algebraMap R S (c i)) (x : Half χ hχ) :
    halfScale χ' hχ' c' (ρ x) = ρ (halfScale χ hχ c x) :=
  DFunLike.congr_fun (half_algHom_ext_generators χ hχ
    (f := ((halfScale χ' hχ' c').restrictScalars R).comp ρ) (g := ρ.comp (halfScale χ hχ c))
    fun i => by simp [hρ, hc, algebraMap_smul]) x

omit hχχ' in
/-- An algebra map of half algebras which preserves the generators commutes with the reversal. -/
theorem halfReverse_map_of_generator (x : Half χ hχ) :
    halfReverse χ' hχ' (ρ x) = ρ (halfReverse χ hχ x) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (halfGenerator χ hχ)) := by
    rw [adjoin_range_halfGenerator]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; simp [hρ]
  | algebraMap c =>
    have h : ρ (c • 1) = algebraMap R S c • 1 := by rw [map_smul, map_one, algebraMap_smul]
    rw [Algebra.algebraMap_eq_smul_one, h, map_smul, map_smul, halfReverse_one, halfReverse_one, h]
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

/-- The map of kernels of `Rᵢ` induced by an algebra map of half algebras which preserves the
generators. -/
def halfRemoveRightKerMap (i : I) :
    halfRemoveRightKer χ hχ i →ₐ[R] halfRemoveRightKer χ' hχ' i :=
  (ρ.comp (halfRemoveRightKer χ hχ i).val).codRestrict
    ((halfRemoveRightKer χ' hχ' i).restrictScalars R) fun x => by
      rw [Subalgebra.mem_restrictScalars, mem_halfRemoveRightKer, AlgHom.comp_apply,
        halfRemoveRight_map_of_generator hχχ' hρ, Subalgebra.val_apply,
        mem_halfRemoveRightKer.1 x.property, map_zero]

@[simp]
theorem coe_halfRemoveRightKerMap (i : I) (x : halfRemoveRightKer χ hχ i) :
    (halfRemoveRightKerMap hχχ' hρ i x : Half χ' hχ') = ρ x := (rfl)

/-- The map of kernels of `Lᵢ` induced by an algebra map of half algebras which preserves the
generators. -/
def halfRemoveKerMap (i : I) : halfRemoveKer χ hχ i →ₐ[R] halfRemoveKer χ' hχ' i :=
  (ρ.comp (halfRemoveKer χ hχ i).val).codRestrict
    ((halfRemoveKer χ' hχ' i).restrictScalars R) fun x => by
      rw [Subalgebra.mem_restrictScalars, mem_halfRemoveKer, AlgHom.comp_apply,
        halfRemove_map_of_generator hχχ' hρ, Subalgebra.val_apply,
        mem_halfRemoveKer.1 x.property, map_zero]

@[simp]
theorem coe_halfRemoveKerMap (i : I) (x : halfRemoveKer χ hχ i) :
    (halfRemoveKerMap hχχ' hρ i x : Half χ' hχ') = ρ x := (rfl)

private theorem coe_liftEquiv_halfRemoveRightKerMap_tmul (i : I) (s : S)
    (x : halfRemoveRightKer χ hχ i) :
    ((halfRemoveRightKerMap hχχ' hρ i).liftEquiv R S _ _ (s ⊗ₜ[R] x) : Half χ' hχ') = s • ρ x := by
  simp

/-- The kernel of `Rᵢ` over `S` is spanned over `S` by the image of the kernel over `R`. -/
private theorem surjective_liftEquiv_halfRemoveRightKerMap (i : I) :
    Function.Surjective ((halfRemoveRightKerMap hχχ' hρ i).liftEquiv R S _ _) := by
  let L := (halfRemoveRightKerMap hχχ' hρ i).liftEquiv R S _ _
  have hL : ∀ s x, (L (s ⊗ₜ[R] x) : Half χ' hχ') = s • ρ x :=
    coe_liftEquiv_halfRemoveRightKerMap_tmul hχχ' hρ i
  let A : Subalgebra S (Half χ' hχ') := ((halfRemoveRightKer χ' hχ' i).val.comp L).range
  have hmem : ∀ x : halfRemoveRightKer χ hχ i, ρ x ∈ A := fun x => ⟨1 ⊗ₜ x, by simp [hL]⟩
  have hskew : ∀ t, halfScale χ' hχ' (χ' i) (L t : Half χ' hχ') ∈ A ∧
      halfAd χ' hχ' i (L t : Half χ' hχ') ∈ A := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul s x =>
      have h1 := hmem ⟨_, halfScale_mem_halfRemoveRightKer (χ i) x.property⟩
      have h2 := hmem ⟨_, halfAd_mem_halfRemoveRightKer x.property⟩
      simp only [halfAd_apply, map_sub, map_mul, hρ,
        ← halfScale_map_of_generator hρ (hχχ' i)] at h1 h2
      simp only [hL, map_smul]
      exact ⟨A.smul_mem h1 s, A.smul_mem (by rwa [halfAd_apply]) s⟩
    | add x y hx hy =>
      simp only [map_add, Subalgebra.coe_add]
      exact ⟨A.add_mem hx.1 hy.1, A.add_mem hx.2 hy.2⟩
  have hA : A = halfRemoveRightKer χ' hχ' i := by
    refine eq_halfRemoveRightKer ?_ (fun j hj => ?_) fun x hx => ?_
    · rintro _ ⟨t, rfl⟩
      exact (L t).property
    · rw [← hρ]
      exact hmem ⟨halfGenerator χ hχ j, by simp [hj.symm]⟩
    · obtain ⟨t, rfl⟩ := (AlgHom.mem_range _).1 hx
      exact ⟨_, (hskew t).1, by
        simpa only [halfAd_apply, AlgHom.comp_apply, Subalgebra.val_apply] using (hskew t).2⟩
  intro y
  obtain ⟨t, ht⟩ := (AlgHom.mem_range _).1 (hA.symm ▸ y.property : (y : Half χ' hχ') ∈ A)
  exact ⟨t, Subtype.ext ht⟩

/-- If the half algebra over `S` is the scalar extension of the half algebra over `R`, and the
norms of the powers of `θᵢ` over `R` are not zero divisors, then the kernel of `Rᵢ` over `S` is the
scalar extension of the kernel of `Rᵢ` over `R`. -/
theorem isBaseChange_halfRemoveRightKerMap {i : I}
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n)))
    (hb : IsBaseChange S ρ.toLinearMap) :
    IsBaseChange S (halfRemoveRightKerMap hχχ' hρ i).toLinearMap := by
  refine IsBaseChange.iff_liftEquiv_bijective.2
    ⟨fun x y hxy => ?_, surjective_liftEquiv_halfRemoveRightKerMap hχχ' hρ i⟩
  obtain ⟨r, hr⟩ := exists_retraction_halfRemoveRightKer (hχ := hχ) h
  have hinj : Function.Injective
      ((halfRemoveRightKer χ hχ i).val.toLinearMap.baseChange S) := by
    refine Function.LeftInverse.injective (g := r.baseChange S) fun x => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    convert LinearMap.congr_fun LinearMap.baseChange_id x
    exact LinearMap.ext hr
  have hcomp : ∀ x, ((halfRemoveRightKerMap hχχ' hρ i).liftEquiv R S _ _ x : Half χ' hχ') =
      ρ.liftEquiv R S _ _ ((halfRemoveRightKer χ hχ i).val.toLinearMap.baseChange S x) :=
    fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul s x => simp
      | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]
  exact hinj ((IsBaseChange.iff_liftEquiv_bijective.1 hb).1 (by rw [← hcomp, ← hcomp, hxy]))

variable (χ hχ) in
omit hχχ' hρ in
/-- The reversal, as a linear equivalence from the kernel of `Rᵢ` to the kernel of `Lᵢ`. -/
private def halfRemoveRightKerEquiv (i : I) :
    halfRemoveRightKer χ hχ i ≃ₗ[R] halfRemoveKer χ hχ i :=
  (halfReverse χ hχ).ofSubmodules (Subalgebra.toSubmodule (halfRemoveRightKer χ hχ i))
    (Subalgebra.toSubmodule (halfRemoveKer χ hχ i)) <| by
      ext x
      rw [Submodule.mem_map_equiv, halfReverse_symm, Subalgebra.mem_toSubmodule,
        Subalgebra.mem_toSubmodule, halfReverse_mem_halfRemoveRightKer_iff]

omit hχχ' hρ in
@[simp]
private theorem coe_halfRemoveRightKerEquiv (i : I) (x : halfRemoveRightKer χ hχ i) :
    (halfRemoveRightKerEquiv χ hχ i x : Half χ hχ) = halfReverse χ hχ x := rfl

/-- If the half algebra over `S` is the scalar extension of the half algebra over `R`, and the
norms of the powers of `θᵢ` over `R` are not zero divisors, then the kernel of `Lᵢ` over `S` is the
scalar extension of the kernel of `Lᵢ` over `R`. -/
theorem isBaseChange_halfRemoveKerMap {i : I}
    (h : ∀ n : ℕ, IsLeftRegular (freePairing χ (ι R i ^ n) (ι R i ^ n)))
    (hb : IsBaseChange S ρ.toLinearMap) :
    IsBaseChange S (halfRemoveKerMap hχχ' hρ i).toLinearMap := by
  refine (IsBaseChange.iff_of_equiv_comm (halfRemoveRightKerEquiv χ hχ i)
    (halfRemoveRightKerEquiv χ' hχ' i) ?_).1 (isBaseChange_halfRemoveRightKerMap hχχ' hρ h hb)
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp [halfReverse_map_of_generator hρ]

end BaseChange

end TauCeti
