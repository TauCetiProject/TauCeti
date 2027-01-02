/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Bialgebra.Coconnected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected

/-!
# The dynamic unipotent subgroup is unipotent

Let `λ` be a cocharacter of an affine group `G` over a commutative ring `R`. Conjugation by `λ`
grades the functions on the dynamic subgroup `U_G(λ)`: the component of degree `n` of a function is
the `n`-th coefficient of its universal conjugate. The components of negative degree vanish, that of
degree `0` is the value at the identity, and the comultiplication is compatible with the degrees. So
the functions of degree at most `n` form a filtration which shows that the coordinate bialgebra of
`U_G(λ)` is coconnected. Over a field it follows that `U_G(λ)` is unipotent. Neither smoothness nor
finite type is needed.

## Main results

* `BialgHom.isCoconnected_quotient_unipotentDefiningHopfIdeal`: the coordinate bialgebra of
  `U_G(λ)` is coconnected.
* `BialgHom.unipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal`: over a field,
  `U_G(λ)` is unipotent.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 14.5.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv
open scoped TensorProduct

namespace BialgHom

section CommRing

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- On a closed subgroup of the dynamic parabolic, the comultiplication of the component of degree
`n` of a function is a sum of tensors of components whose degrees add up to `n`. -/
private theorem comul_conjugationCoeff {A : Type*} [CommRing A] [HopfAlgebra R A]
    {l : H →ₐc[R] LaurentPolynomial R} {q : H →ₐc[R] A}
    (hq : ∀ x ∈ parabolicDefiningHopfIdeal l, q x = 0) (n : ℕ) {h : H} {ι : Type*}
    (r : Coalgebra.Repr R h ι) :
    Coalgebra.comul (R := R) (q (conjugationCoeff l n h)) =
      ∑ i ∈ r.index, ∑ x ∈ Finset.antidiagonal n,
        q (conjugationCoeff l x.1 (r.left i)) ⊗ₜ[R] q (conjugationCoeff l x.2 (r.right i)) := by
  -- The comultiplication is the product of the two universal points.
  let g₁ : parabolic (A ⊗[R] A) l :=
    ⟨toConv (Algebra.TensorProduct.includeLeft.comp (q : H →ₐ[R] A)),
      (l.mem_parabolic_iff_toIdeal_le_ker _).mpr fun x hx ↦ by simp [hq x hx]⟩
  let g₂ : parabolic (A ⊗[R] A) l :=
    ⟨toConv (Algebra.TensorProduct.includeRight.comp (q : H →ₐ[R] A)),
      (l.mem_parabolic_iff_toIdeal_le_ker _).mpr fun x hx ↦ by simp [hq x hx]⟩
  have hmul (x : H) : Coalgebra.comul (R := R) (q x) = (g₁ * g₂).val.ofConv x := by
    rw [Subgroup.coe_mul, AlgHom.convMul_apply, ← CoalgHomClass.map_comp_comul_apply,
      ← (Coalgebra.Repr.arbitrary R x).eq]
    simp [g₁, g₂]
  rw [hmul, ← coeff_extend, map_mul, AlgHom.convMul_apply, ← r.eq, map_sum,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.lift_tmul, Polynomial.coeff_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [g₁, g₂]

/-- **The coordinate bialgebra of the dynamic unipotent subgroup is coconnected**, over any base
ring: it is filtered by the degree for the conjugation action of the cocharacter. -/
theorem isCoconnected_quotient_unipotentDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    Bialgebra.IsCoconnected R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) := by
  let q := Bialgebra.Quotient.mkBialgHom (R := R) l.unipotentDefiningHopfIdeal.toIdeal
  let F (n : ℕ) : Submodule R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) :=
    ⨆ i ≤ n, ((q : H →ₗ[R] _) ∘ₗ conjugationCoeff l (i : ℤ)).range
  have hF {i n : ℕ} (hi : i ≤ n) (h : H) : q (conjugationCoeff l i h) ∈ F n :=
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨h, rfl⟩)
  have hq (x : H) (hx : x ∈ parabolicDefiningHopfIdeal l) : q x = 0 := by
    rw [Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l hx
  have hzero (h : H) : q ((conjugationAlgHom l h).coeff 0) =
      algebraMap R _ (Coalgebra.counit (R := R) h) := by
    rw [← AlgHomClass.commutes q, Bialgebra.Quotient.mkBialgHom_apply,
      Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq]
    exact coeff_conjugationAlgHom_sub_counit_mem_unipotentDefiningHopfIdeal l h
  refine (Bialgebra.isCoconnected_iff R _).mpr ⟨F,
    fun a b hab ↦ biSup_mono fun i hi ↦ hi.trans hab, ?_, ?_, fun n ↦ ?_⟩
  · refine le_antisymm (iSup₂_le fun i hi ↦ ?_) ?_
    · rintro _ ⟨h, rfl⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      simpa using Submodule.mem_one.mpr ⟨_, (hzero h).symm⟩
    · have h1 := hF (Nat.le_refl 0) (1 : H)
      rw [conjugationCoeff_apply, Nat.cast_zero, hzero, Bialgebra.counit_one, map_one] at h1
      exact Submodule.one_le.mpr h1
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨h, rfl⟩ := Bialgebra.Quotient.mkBialgHom_surjective (R := R) _ x
    rw [← sum_coeff_conjugationAlgHom l h, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rcases lt_or_ge n 0 with hn | hn
    · rw [hq _ (coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal l h hn)]
      exact Submodule.zero_mem _
    · lift n to ℕ using hn
      rw [← conjugationCoeff_apply]
      exact Submodule.mem_iSup_of_mem n (hF le_rfl h)
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun i hi ↦ ?_
    rintro _ ⟨h, rfl⟩
    rw [Submodule.mem_comap, LinearMap.comp_apply]
    refine (comul_conjugationCoeff hq i (Coalgebra.Repr.arbitrary R h)).symm ▸ ?_
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun x hx ↦
      tmul_mem_tensorFiltration ((Finset.mem_antidiagonal.mp hx).trans_le hi)
        (hF le_rfl _) (hF le_rfl _)

end CommRing

/-- **The dynamic unipotent subgroup is unipotent**, for a cocharacter of any affine group over a
field. -/
theorem unipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal {k : Type*} [Field k]
    {H : Type*} [CommRing H] [HopfAlgebra k H] (l : H →ₐc[k] LaurentPolynomial k) :
    unipotentCommHopfAlgProperty k
      (CommHopfAlgCat.of k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) :=
  unipotentCommHopfAlgProperty_of_isCoconnected
    (isCoconnected_quotient_unipotentDefiningHopfIdeal l)

end BialgHom
