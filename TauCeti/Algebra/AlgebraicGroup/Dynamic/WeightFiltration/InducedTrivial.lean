/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.TensorProduct

/-!
# Weights of a cocharacter on the functions on `P(λ)/Z(λ)`

Let `λ` be a cocharacter of an affine group `G` over a commutative ring `R`, with dynamic parabolic
`P(λ)` and dynamic Levi `Z(λ)`. Suppose that `G = P(λ)`, which is the case for the dynamic parabolic
of a cocharacter of a larger group. The comodule `O(G/Z(λ))` of functions on `G` which are invariant
under left translation by `Z(λ)` is the comodule induced from the trivial representation of
`Z(λ)`. The limit `lim λ(t) g λ(t)⁻¹` as `t → 0` exists for every point `g` of `G`, so conjugation
by `λ` has only nonnegative coefficients. A left invariant function of weight `n` under right
translation is multiplied by `t⁻ⁿ` under conjugation by `λ(t)`. This file deduces that `O(G/Z(λ))`
has no positive weights, and that its functions of weight zero are the constants.

It follows that if every weight of a representation `M` is at most `a`, then the vectors of
`M ⊗ O(G/Z(λ))` of weight at least `a` lie in the image of the embedding `m ↦ m ⊗ 1`.

The statements are for a morphism `f : H → D` of bialgebras whose kernel lies in the ideal of the
dynamic Levi, that is, for a subgroup of `G` which contains `Z(λ)`.

## Main results

* `BialgHom.conjugationCoeff_of_mem_cocharacterWeightSpace_self`: conjugation by `λ` on a function
  which has weight `n` under right translation and is invariant under left translation by `λ`.
* `BialgHom.weightFiltration_inducedTrivial_eq_bot`: `O(G/Z(λ))` has no positive weights.
* `BialgHom.weightFiltration_inducedTrivial_zero`: the functions of nonnegative weight on
  `G/Z(λ)` are the constants.
* `BialgHom.weightFiltration_tensor_inducedTrivial_le_range`: the vectors of highest weight in
  `M ⊗ O(G/Z(λ))` come from `M`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.4.8 and II.4.10.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.Comodule
open scoped TensorProduct

universe u v w

namespace BialgHom

section Conjugation

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- The counit of the weight-`n` component of a function `h` is the coefficient of `Tⁿ` in the
restriction of `h` to the cocharacter. -/
private theorem counit_comp_cocharacterWeightProj_self (n : ℤ) :
    Coalgebra.counit ∘ₗ l.cocharacterWeightProj H n =
      (FunLike.evalLinearMap R (ℤ →₀ R) n ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap) ∘ₗ l.toLinearMap := by
  ext h
  rw [LinearMap.comp_apply, cocharacterWeightProj_apply, LinearMap.tensorComponent_map,
    LinearMap.id_apply, ← coactComponent_apply, ← LinearMap.apply_matrixCoefficient,
    matrixCoefficient_counit_self]

/-- Let `h` be a function which has weight `n` under right translation and is invariant under left
translation by the cocharacter. Conjugation by the cocharacter multiplies `h` by `t⁻ⁿ`, so the only
nonzero coefficient of the conjugation family of `h` is the one of degree `-n`, which is `h`. -/
theorem conjugationCoeff_of_mem_cocharacterWeightSpace_self {n : ℤ} {h : H}
    (hh : h ∈ l.cocharacterWeightSpace H n)
    (hinv : l.toLinearMap.rTensor H (Coalgebra.comul h) = 1 ⊗ₜ[R] h) (j : ℤ) :
    conjugationCoeff l j h = if n + j = 0 then h else 0 := by
  have key := l.conjugationCoeff_matrixCoefficient_of_mem_cocharacterWeightSpace
    (Coalgebra.counit (R := R) (A := H)) hh j
  rw [matrixCoefficient_counit_self] at key
  rw [key, matrixCoefficient_def, counit_comp_cocharacterWeightProj_self, instSelf_coact,
    ← LinearMap.rTensor_def, LinearMap.rTensor_comp_apply, hinv]
  simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul]
  rw [AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, FunLike.evalLinearMap_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

variable [Module.Flat R H] {D : Type w} [Semiring D] [Bialgebra R D] (f : H →ₐc[R] D)

/-- A function which is invariant under left translation by a closed subgroup is invariant under
left translation by every cocharacter of that subgroup. -/
private theorem rTensor_comul_eq_one_tmul (hf : ∀ h, f h = 0 → l h = 0) {h : H}
    (hh : (f.toCoalgHom : H →ₗ[R] D).rTensor H (Coalgebra.comul h) = 1 ⊗ₜ[R] h) :
    l.toLinearMap.rTensor H (Coalgebra.comul h) = 1 ⊗ₜ[R] h := by
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
  let g : H →ₗ[R] D := f.toCoalgHom
  have hex := Module.Flat.rTensor_exact H (LinearMap.exact_subtype_ker_map g)
  obtain ⟨y, hy⟩ := (hex (Coalgebra.comul h - 1 ⊗ₜ[R] h)).mp (by
    rw [map_sub, hh, LinearMap.rTensor_tmul, sub_eq_zero]
    simp [g])
  have h0 : l.toLinearMap ∘ₗ (LinearMap.ker g).subtype = 0 :=
    LinearMap.ext fun x ↦ hf x (LinearMap.mem_ker.mp x.property)
  have := congrArg (l.toLinearMap.rTensor H) hy
  rw [← LinearMap.rTensor_comp_apply, h0, map_sub, LinearMap.rTensor_zero,
    LinearMap.zero_apply, LinearMap.rTensor_tmul, eq_comm, sub_eq_zero] at this
  simpa using this

end Conjugation

section InducedTrivial

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  (l : H →ₐc[R] LaurentPolynomial R) {D : Type w} [Semiring D] [Bialgebra R D]
  (f : H →ₐc[R] D)

/-- A vector of nonnegative weight `n` in `O(G/Z(λ))` is constant, and it is zero if `n > 0`. -/
private theorem eq_of_mem_cocharacterWeightSpace_inducedTrivial
    (hP : parabolicDefiningHopfIdeal l = ⊥)
    (hf : ∀ h, f h = 0 → h ∈ leviDefiningHopfIdeal l) {n : ℤ} (hn : 0 ≤ n)
    {t : inducedTrivial f} (ht : t ∈ l.cocharacterWeightSpace (inducedTrivial f) n) :
    (0 < n → t = 0) ∧ ∃ r : R, trivialToInducedTrivial f r = t := by
  let e := inducedGroupLikeHom f.toCoalgHom (1 : GroupLike R D)
  let h : H := e t
  have hw : h ∈ l.cocharacterWeightSpace H n := by
    have := l.map_mem_cocharacterWeightSpace ((Subcomodule.subtype _).comp e) ht
    rwa [Hom.comp_apply, Subcomodule.subtype_apply] at this
  have hinv := GroupLike.mem_leftWeightSubcomodule.mp (e t).property
  have hl : ∀ h, f h = 0 → l h = 0 := fun h hh ↦
    l.leviDefiningHopfIdeal_le_ker (HopfIdeal.mem_toIdeal.mpr (hf h hh))
  have hc := l.conjugationCoeff_of_mem_cocharacterWeightSpace_self hw
    (l.rTensor_comul_eq_one_tmul f hl hinv) (-n)
  rw [add_neg_cancel, ite_eq_left rfl] at hc
  have hth : (t : R ⊗[R] H) = 1 ⊗ₜ[R] h := by
    rw [← coe_inducedGroupLikeInv_apply, inducedGroupLikeInv_inducedGroupLikeHom]
  have hbot : ∀ x ∈ parabolicDefiningHopfIdeal l, x = 0 := fun x hx ↦ by
    rwa [hP, HopfIdeal.mem_bot] at hx
  rcases hn.eq_or_lt with rfl | hn
  · have h1 : f h = f (algebraMap R H (Coalgebra.counit h)) := by
      have := GroupLike.apply_eq_counit_smul_of_mem_leftWeightSubcomodule (e t).property
      rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
      simpa using this
    have h2 : f (h - algebraMap R H (Coalgebra.counit h)) = 0 := by
      let : AddCommGroup D := Module.addCommMonoidToAddCommGroup R
      exact (map_sub (f.toCoalgHom : H →ₗ[R] D) _ _).trans (sub_eq_zero.mpr h1)
    have h3 := hbot _ (coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal l (hf _ h2))
    rw [map_sub, AlgHom.commutes, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero,
      ← conjugationCoeff_apply, ← neg_zero, hc] at h3
    refine ⟨fun h ↦ (lt_irrefl _ h).elim, Coalgebra.counit h, Subtype.ext ?_⟩
    rw [coe_trivialToInducedTrivial_apply, hth, h3]
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  · have : t = 0 := Subtype.ext (by
      rw [hth, ← hc, conjugationCoeff_apply, hbot _
        (coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal l h (neg_lt_zero.mpr hn)),
        TensorProduct.tmul_zero]
      rfl)
    exact ⟨fun _ ↦ this, 0, by rw [map_zero, this]⟩

/-- **The functions on `P(λ)/Z(λ)` have no positive weights.** If `P(λ)` is the whole group and the
subgroup defined by `f` contains the dynamic Levi `Z(λ)`, then every weight of `λ` on the comodule
induced from the trivial representation of that subgroup is at most `0`. -/
theorem weightFiltration_inducedTrivial_eq_bot (hP : parabolicDefiningHopfIdeal l = ⊥)
    (hf : ∀ h, f h = 0 → h ∈ leviDefiningHopfIdeal l) {a : ℤ} (ha : 0 < a) :
    l.weightFiltration (inducedTrivial f) a = ⊥ := by
  rw [weightFiltration_def, iSup₂_eq_bot]
  exact fun n hn ↦ (Submodule.eq_bot_iff _).mpr fun t ht ↦
    (l.eq_of_mem_cocharacterWeightSpace_inducedTrivial f hP hf (ha.le.trans hn) ht).1
      (ha.trans_le hn)

/-- **The functions of nonnegative weight on `P(λ)/Z(λ)` are the constants.** Here `P(λ)` is the
whole group and the subgroup defined by `f` contains the dynamic Levi `Z(λ)`. -/
theorem weightFiltration_inducedTrivial_zero (hP : parabolicDefiningHopfIdeal l = ⊥)
    (hf : ∀ h, f h = 0 → h ∈ leviDefiningHopfIdeal l) :
    l.weightFiltration (inducedTrivial f) 0 =
      letI : Comodule R H R := trivial
      LinearMap.range (trivialToInducedTrivial f).toLinearMap := by
  let : Comodule R H R := trivial
  apply le_antisymm
  · rw [weightFiltration_def]
    exact iSup₂_le fun n hn t ht ↦
      (l.eq_of_mem_cocharacterWeightSpace_inducedTrivial f hP hf hn ht).2
  · rintro _ ⟨r, rfl⟩
    exact l.map_mem_weightFiltration (trivialToInducedTrivial f) (by simp)

attribute [local instance] Comodule.tensor

/-- If every weight of `M` is at most `a`, then every vector of `M ⊗ O(P(λ)/Z(λ))` in the step `Fᵃ`
is of the form `m ⊗ 1`. The embedding `m ↦ m ⊗ 1` is written here as the morphism that corresponds
to the identity of `M` under Frobenius reciprocity; see
`TauCeti.Comodule.tensorInducedTrivialLift_id_apply`. -/
theorem weightFiltration_tensor_inducedTrivial_le_range (hP : parabolicDefiningHopfIdeal l = ⊥)
    (hf : ∀ h, f h = 0 → h ∈ leviDefiningHopfIdeal l) (M : Type*) [AddCommMonoid M] [Module R M]
    [Comodule R H M] [Module.Flat R M] {a : ℤ} (hM : l.weightFiltration M (a + 1) = ⊥) :
    l.weightFiltration (M ⊗[R] inducedTrivial f) a ≤
      letI := Corestrict (M := M) f.toCoalgHom
      LinearMap.range (tensorInducedTrivialLift f (Hom.id R D M)).toLinearMap := by
  let := Corestrict (M := M) f.toCoalgHom
  let : Comodule R H R := trivial
  rw [weightFiltration_tensor_eq_iSup]
  refine iSup_le fun i ↦ Submodule.map₂_le.mpr fun m hm t ht ↦ ?_
  rcases le_or_gt i a with hi | hi
  · have ht' := l.weightFiltration_antitone _ (sub_nonneg.mpr hi) ht
    rw [l.weightFiltration_inducedTrivial_zero f hP hf] at ht'
    obtain ⟨r, rfl⟩ := ht'
    refine ⟨r • m, ?_⟩
    rw [Hom.coe_toLinearMap, tensorInducedTrivialLift_id_apply, TensorProduct.smul_tmul, ← map_smul,
      smul_eq_mul, mul_one]
    rfl
  · have hm' := l.weightFiltration_antitone _ (Int.add_one_le_iff.mpr hi) hm
    rw [hM, Submodule.mem_bot] at hm'
    rw [hm', map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

end InducedTrivial

end BialgHom
