/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.NumberTheory.Height.Adelic.Tuple
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.FieldTheory.ConjugateMatrix
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import Mathlib.FieldTheory.Normal.Closure

/-!
# The height of a tuple of adeles under extension of the number field

Let `L / K` be an extension of number fields. The canonical map `𝔸_K → 𝔸_L` raises the height of a
tuple of adeles to the power `[L : K]`: at an infinite place the local height does not change and
the multiplicities of the places above `v` add up to `[L : K]` times that of `v`, and at a finite
place the local height is raised to the local degree.

Now let `E / F` be an extension of number fields, so that `𝔸_F ⊗[F] E ≃ 𝔸_E`. A tuple of elements
of `𝔸_F ⊗[F] E` has a height over `E`, as a tuple of adeles of `E`, and a height over `F`, that of
its coordinates in a basis of `E / F`. Each of the two is bounded by a constant times a power of the
other. The bound for the height over `E` is the formula above, as the coordinates determine the
adele of `E` linearly. For the other bound, extend scalars to a number field `M` containing all the
conjugates of `E / F`: there the coordinates are linear combinations of the images of the adele of
`E` under the maps `𝔸_E → 𝔸_M` given by the embeddings `E → M`.

## Main results

* `TauCeti.GlobalNumberFields.adelicTupleHeight_adeleExtension`: the height of the image in `𝔸_L` of
  a tuple over `𝔸_K` is the height of the tuple to the power `[L : K]`.
* `TauCeti.GlobalNumberFields.exists_adelicTupleHeight_adeleBaseChangeAlgEquiv_le`: the height over
  `E` is bounded by a constant times the power `[E : F]` of the height of the coordinates.
* `TauCeti.GlobalNumberFields.exists_adelicTupleHeight_tensorComponent_le`: the height of a family
  of `F`-linear functionals of the tuple is bounded by a constant times a power of the height over
  `E`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  §1.5, for the behaviour of heights under extension of the number field.
-/

public section

open Function IsDedekindDomain NumberField MvPolynomial Module
open scoped NumberField.AdeleRing TensorProduct AdicCompletionExtension

namespace TauCeti.GlobalNumberFields

section Extension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- At an infinite place `w` of `L`, the local height of the image of a tuple over `𝔸_K` is the
local height of the tuple at the place below `w`. -/
theorem euclideanLocalHeight_adeleExtension (x : ι → 𝔸[K]) (w : InfinitePlace L) :
    euclideanLocalHeight (fun i ↦ (adeleExtension (𝓞 K) K (𝓞 L) L (x i)).1 w) =
      euclideanLocalHeight fun i ↦ (x i).1 (w.comap (algebraMap K L)) := by
  simp only [euclideanLocalHeight_def, adeleExtension_fst, infiniteAdeleExtension_apply,
    AbsoluteValue.Completion.norm_map]

/-- The product of the local heights at the finite places is raised to the power `[L : K]` by the
canonical map from the finite adeles of `K` to those of `L`. -/
theorem finprod_supLocalHeight_finiteAdeleExtension (x : ι → 𝔸ᶠ[K]) :
    ∏ᶠ w : HeightOneSpectrum (𝓞 L),
        supLocalHeight (fun i ↦ finiteAdeleExtension (𝓞 K) K (𝓞 L) L (x i) w) =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), supLocalHeight fun i ↦ x i v) ^ finrank K L := by
  rw [finprod_pow (hasFiniteMulSupport_supLocalHeight x),
    ← TauCeti.finprod_fiberwise (HeightOneSpectrum.under (𝓞 K)) _
      (hasFiniteMulSupport_supLocalHeight _)]
  refine finprod_congr fun v ↦ ?_
  let e : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} ≃
      {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} :=
    Equiv.subtypeEquivRight fun w ↦ HeightOneSpectrum.under_eq_iff_liesOver
  let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} := .ofFinite _
  rw [← v.sum_finrank_adicCompletion_of_finite (K := K) (B := 𝓞 L) (L := L),
    ← Finset.prod_pow_eq_pow_sum, ← finprod_eq_prod_of_fintype, ← finprod_comp_equiv e]
  refine finprod_congr fun w ↦ supLocalHeight_eq_pow_of_norm_eq fun i ↦ ?_
  have : w.val.asIdeal.LiesOver v.asIdeal := (e w).property
  exact (congrArg _ (finiteAdeleExtension_apply_of_liesOver (x i) v w.val)).trans
    (HeightOneSpectrum.norm_adicCompletionExtension v w.val (x i v))

/-- **The height under extension of the number field.** The canonical map `𝔸_K → 𝔸_L` raises the
height of a tuple of adeles to the power `[L : K]`. -/
@[simp]
theorem adelicTupleHeight_adeleExtension (x : ι → 𝔸[K]) :
    adelicTupleHeight (fun i ↦ adeleExtension (𝓞 K) K (𝓞 L) L (x i)) =
      adelicTupleHeight x ^ finrank K L := by
  simp only [adelicTupleHeight_def, mul_pow, euclideanLocalHeight_adeleExtension,
    adeleExtension_snd, finprod_supLocalHeight_finiteAdeleExtension, ← Finset.prod_pow, ← pow_mul]
  rw [InfinitePlace.prod_comap_pow_mult fun v ↦ euclideanLocalHeight fun i ↦ (x i).1 v]

end Extension

section BaseChange

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- **The height over `E` is bounded by the height of the coordinates.** Let `b` be a basis of
`E / F`. The height of a tuple `t` of elements of `𝔸_F ⊗[F] E ≃ 𝔸_E`, as a tuple of adeles of `E`,
is at most a constant times the power `[E : F]` of the height of the tuple of the coordinates in
`𝔸_F` of the members of `t`. -/
theorem exists_adelicTupleHeight_adeleBaseChangeAlgEquiv_le {ι : Type*} [Fintype ι]
    (b : Basis ι F E) (κ : Type*) [Fintype κ] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : κ → 𝔸[F] ⊗[F] E,
      adelicTupleHeight (fun k ↦ adeleBaseChangeAlgEquiv F E (t k)) ≤
        C * adelicTupleHeight (fun p : ι × κ ↦
          LinearMap.tensorComponent (b.coord p.1) (t p.2)) ^ finrank F E := by
  let p (k : κ) : MvPolynomial (ι × κ) E := ∑ i, C (b i) * X (i, k)
  have hp (k : κ) : (p k).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans (by simp)
  obtain ⟨C, hC, h⟩ := exists_adelicTupleHeight_aeval_le hp
  simp only [pow_one] at h
  refine ⟨C, hC, fun t ↦ ?_⟩
  rw [← adelicTupleHeight_adeleExtension (L := E)]
  refine (le_of_eq ?_).trans (h _)
  congr 1
  funext k
  conv_lhs => rw [← LinearMap.sum_tensorComponent_tmul b b.coord (fun x ↦ by simp) (t k)]
  simp [p, mul_comm]

-- An embedding `σ : E → M` over `F` extends to a map `𝔸_E → 𝔸_M` over `𝔸_F`, which raises heights
-- to at most the power `[M : F]`.
private theorem exists_ringHom_adelicTupleHeight_le {M : Type*} [Field M] [NumberField M]
    [Algebra F M] (σ : E →ₐ[F] M) (κ : Type*) [Fintype κ] :
    ∃ f : 𝔸[E] →+* 𝔸[M], (∀ a, f (adeleExtension (𝓞 F) F (𝓞 E) E a) =
        adeleExtension (𝓞 F) F (𝓞 M) M a) ∧
      (∀ x, f (algebraMap E 𝔸[E] x) = algebraMap M 𝔸[M] (σ x)) ∧
      ∀ x : κ → 𝔸[E], adelicTupleHeight (fun k ↦ f (x k)) ≤ adelicTupleHeight x ^ finrank F M := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower F E M := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  refine ⟨adeleExtension (𝓞 E) E (𝓞 M) M, fun a ↦ ?_, adeleExtension_algebraMap (𝓞 E) E (𝓞 M) M,
    fun x ↦ ?_⟩
  · exact RingHom.congr_fun (adeleExtension_comp (𝓞 F) F (𝓞 E) E (𝓞 M) M) a
  · rw [adelicTupleHeight_adeleExtension]
    exact pow_le_pow_right₀ (one_le_adelicTupleHeight x) <|
      finrank_mul_finrank F E M ▸ Nat.le_mul_of_pos_left _ finrank_pos

-- The coordinates are linear combinations of the images under the embeddings of `E` into `M`.
private theorem exists_adelicTupleHeight_tensorComponent_le_of_splits {M : Type*} [Field M]
    [NumberField M] [Algebra F M] (hM : ∀ x : E, ((minpoly F x).map (algebraMap F M)).Splits)
    {κ : Type*} [Fintype κ] (l : κ → Dual F E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ t : κ → 𝔸[F] ⊗[F] E,
      adelicTupleHeight (fun k ↦ LinearMap.tensorComponent (l k) (t k)) ≤
        C * adelicTupleHeight (fun k ↦ adeleBaseChangeAlgEquiv F E (t k)) ^ N := by
  choose c hc using fun k ↦ LinearMap.exists_forall_apply_eq_sum_mul_algHom hM
    ((Algebra.linearMap F M).comp (l k))
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hc
  choose f hf hfx hfT using fun σ : E →ₐ[F] M ↦ exists_ringHom_adelicTupleHeight_le σ κ
  let p (k : κ) : MvPolynomial ((E →ₐ[F] M) × κ) M := ∑ σ, C (c k σ) * X (σ, k)
  have hp (k : κ) : (p k).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans (by simp)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_adelicTupleHeight_aeval_le hp
  obtain ⟨C₂, hC₂, h₂⟩ := exists_adelicTupleHeight_uncurry_le M (E →ₐ[F] M) κ
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂,
    finrank F M * Fintype.card (E →ₐ[F] M), ?_, fun t ↦ ?_⟩
  · rw [AlgHom.card_of_splits F E M hM]
    exact Nat.mul_pos finrank_pos finrank_pos
  have key (k : κ) : adeleExtension (𝓞 F) F (𝓞 M) M (LinearMap.tensorComponent (l k) (t k)) =
      aeval (fun q : (E →ₐ[F] M) × κ ↦ f q.1 (adeleBaseChangeAlgEquiv F E (t q.2))) (p k) := by
    simp only [p, map_sum, map_mul, aeval_X, algHom_C]
    induction t k using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [LinearMap.tensorComponent_tmul, adeleBaseChangeAlgEquiv_tmul, map_mul, hf, hfx,
        Algebra.smul_def, adeleExtension_algebraMap, hc, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [mul_assoc, mul_comm (algebraMap M 𝔸[M] (σ x))]
    | add u v hu hv => simp only [map_add, hu, hv, mul_add, Finset.sum_add_distrib]
  calc _ ≤ adelicTupleHeight (fun k ↦ LinearMap.tensorComponent (l k) (t k)) ^ finrank F M :=
        le_self_pow₀ (one_le_adelicTupleHeight _) finrank_pos.ne'
    _ ≤ C₁ * (C₂ * ∏ σ, adelicTupleHeight fun k ↦ f σ (adeleBaseChangeAlgEquiv F E (t k))) := by
        rw [← adelicTupleHeight_adeleExtension (L := M)]
        simp only [key]
        refine (h₁ _).trans ?_
        rw [pow_one]
        gcongr
        exact h₂ fun σ k ↦ f σ (adeleBaseChangeAlgEquiv F E (t k))
    _ ≤ C₁ * (C₂ * ∏ _σ : E →ₐ[F] M,
          adelicTupleHeight (fun k ↦ adeleBaseChangeAlgEquiv F E (t k)) ^ finrank F M) := by
        gcongr with σ
        · exact fun σ _ ↦ (adelicTupleHeight_pos _).le
        · exact hfT σ _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_assoc]

/-- **The height of the coordinates is bounded by the height over `E`.** For `F`-linear functionals
`l k` on `E`, the height of the tuple of adeles `(id ⊗ l k) (t k)` of `F` is at most a constant
times a power of the height of `t`, as a tuple of adeles of `E`, for every tuple `t` of elements of
`𝔸_F ⊗[F] E ≃ 𝔸_E`. -/
theorem exists_adelicTupleHeight_tensorComponent_le {κ : Type*} [Fintype κ] (l : κ → Dual F E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ t : κ → 𝔸[F] ⊗[F] E,
      adelicTupleHeight (fun k ↦ LinearMap.tensorComponent (l k) (t k)) ≤
        C * adelicTupleHeight (fun k ↦ adeleBaseChangeAlgEquiv F E (t k)) ^ N := by
  let M := IntermediateField.normalClosure F E (AlgebraicClosure E)
  have : NumberField M := .of_module_finite F M
  have hM := (isNormalClosure_normalClosure F E (AlgebraicClosure E)).splits
  exact exists_adelicTupleHeight_tensorComponent_le_of_splits hM l

end BaseChange

end TauCeti.GlobalNumberFields
