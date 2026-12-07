/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Components
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Diagonal
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Ungraded
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.ForgetGrading
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.LinearAlgebra.Multilinear.Flip

/-!
# Forgetting the grading of an `A∞` bimodule in characteristic two

Tau Ceti's `A∞` bimodules (`TauCeti.AInfinityBimodule`) are `ℤ`-graded, stored as square-zero
coderivations of the cofree bar bicomodule `Tᶜ(sA) ⊗ sM ⊗ Tᶜ(sB)` with Koszul signs. Bordered
Heegaard Floer homology works instead over `𝔽₂` with algebras which carry no `ℤ`-grading, and its
type `AA` bimodules are the ungraded `A∞` bimodules `TauCeti.UngradedAInfinityBimodule`, whose
relations have no signs. This file compares the two: over a ring of characteristic two, a
`ℤ`-graded `A∞` bimodule over nonunital DG algebras `(A, dA)` and `(B, dB)` is an ungraded `A∞`
bimodule over `(A, dA)` and `(B, dB)` with the same operations
(`TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule`). This is the two-sided counterpart of
`TauCeti.AInfinityRightModule.toUngradedAInfinityRightModule`.

The comparison reads the square-zero law of the bar differential on pure words. In characteristic
two every Koszul twist is the identity (`TauCeti.InternalGrading.koszulTwist_eq_id_of_charTwo`), so
the suspended operations are the unsuspended ones, and no homogeneity of the inputs is needed.

* The Taylor map composed with the coderivation it generates, on `a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ`
  (`TauCeti.AInfinityBimodule.gradedCoderiv_tmul_subword`,
  `TauCeti.AInfinityBimodule.leftTaylor_tmul_subword`), splits into the composite terms, which
  are those of the ungraded relation (`TauCeti.ungradedBimoduleComp_eq_sum_sum_subword`), and the
  terms in which the bar differential of `A` acts on the left word or the bar differential of `B`
  acts on the right word.
* Over a DG algebra the bar differential of a pure word replaces one letter by its differential or
  two adjacent letters by their product
  (`TauCeti.IsNonUnitalDGAlgebra.apply_coaugmentedBarDifferential_of_tprod_of_charTwo`): these are
  the differential and product terms of the ungraded relation
  (`TauCeti.IsNonUnitalDGAlgebra.sum_apply_counit_smul_tmul_subword_of_charTwo` and
  `TauCeti.IsNonUnitalDGAlgebra.apply_tmul_coaugmentedBarDifferential_subword_of_charTwo`).

These three readings on pure words hold for any linear maps out of the bar bicomodule which agree on
pure words with given families of multilinear maps. Together they read the bar differential of the
bimodule on pure words through any such map
(`TauCeti.AInfinityBimodule.apply_barDifferential_tmul_of_tprod_of_charTwo`). Morphisms of
bimodules and their homotopies forget their gradings in the same way
(`TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.ForgetGrading`).

The diagonal bimodule of a DG algebra forgets to the identity type `AA` bimodule
(`TauCeti.IsNonUnitalDGAlgebra.toUngradedAInfinityBimodule_toBimodule`).

## Main definitions

* `TauCeti.AInfinityBimodule.ungradedAct`: the operations `m_{i,1,j}` of an `A∞` bimodule as
  multilinear maps in the left and in the right inputs with values in the endomorphisms of the
  bimodule.
* `TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule`: in characteristic two, an `A∞` bimodule
  over nonunital DG algebras as an ungraded `A∞` bimodule.

## Main results

* `TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule_act`: the operations of the ungraded
  bimodule are those of the graded bimodule.
* `TauCeti.AInfinityBimodule.taylor_tmul_of_tprod_of_charTwo`: in characteristic two, the Taylor map
  on pure words is the unsuspended operation.
* `TauCeti.ungradedBimoduleComp_eq_sum_sum_subword`: the composite terms of two families are a
  composite of linear maps on the bar bicomodules read on pure words.
* `TauCeti.IsNonUnitalDGAlgebra.sum_apply_counit_smul_tmul_subword_of_charTwo` and
  `TauCeti.IsNonUnitalDGAlgebra.apply_tmul_coaugmentedBarDifferential_subword_of_charTwo`: the bar
  differentials of DG algebras on pure words give the differential and product terms.
* `TauCeti.AInfinityBimodule.apply_barDifferential_tmul_of_tprod_of_charTwo`: a linear map given on
  pure words by a family, applied after the bar differential of a bimodule over DG algebras, gives
  the composite terms of the family after the operations and its differential and product terms.
* `TauCeti.IsNonUnitalDGAlgebra.toUngradedAInfinityBimodule_toBimodule`: the diagonal bimodule of
  a DG algebra forgets to the algebra as a differential bimodule over itself.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂`).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Sections 4–5 (`A∞` modules and bimodules and their bar constructions).
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

namespace AInfinityBimodule

/-! ### The operations as multilinear maps in the algebra inputs -/

section UngradedAct

variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B} (MM : AInfinityBimodule AA BB M)

/-- The operation `m_{i,1,j}` of an `A∞` bimodule, with its `i` left inputs first and its `j`
right inputs second: a multilinear map in the left inputs with values in the multilinear maps in
the right inputs with values in the linear endomorphisms of the bimodule. This is the form of the
operations of an ungraded `A∞` bimodule (`TauCeti.UngradedAInfinityBimodule`). -/
noncomputable def ungradedAct (i j : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => B) (M →ₗ[R] M)) :=
  (MM.m i j).flipMultilinear₂

@[simp]
theorem ungradedAct_apply (i j : ℕ) (a : Fin i → A) (b : Fin j → B) (x : M) :
    MM.ungradedAct i j a b x = MM.m i j x a b :=
  (MM.m i j).flipMultilinear₂_apply_apply_apply a b x

/-- In characteristic two, the Taylor map on pure words is the operation `m_{i,1,j}`: the Koszul
twists of the suspension are the identity. -/
theorem taylor_tmul_of_tprod_of_charTwo [CharP R 2] (i j : ℕ) (a : Fin i → A) (x : M)
    (b : Fin j → B) :
    MM.taylor ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) = MM.ungradedAct i j a b x := by
  simp only [taylor_tmul_of_tprod, InternalGrading.koszulTwist_eq_id_of_charTwo,
    LinearMap.id_apply, ungradedAct_apply]

end UngradedAct

end AInfinityBimodule

/- The ungraded relations (`TauCeti.UngradedAInfinityBimodule`) are stated over algebras, so from
here on the carriers are rings. -/
variable [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-! ### Linear maps on the bar bicomodule read on pure words -/

section PureWords

variable {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- **The composite terms on pure words.** Let `T₁` and `T₂` be linear maps out of bar bicomodules
which on pure words `a₁ ⋯ aᵢ ⊗ y ⊗ b₁ ⋯ bⱼ` are the families `φ` and `ψ`. Then the composite terms
`TauCeti.ungradedBimoduleComp φ ψ` are `T₁` applied after `T₂` along the deconcatenations of the
left and right words of `a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ`, `T₂` taking the inner blocks. Without signs, this
is how the composite terms of an ungraded relation arise from a composite of bar maps. -/
theorem ungradedBimoduleComp_eq_sum_sum_subword
    {φ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => B) (N →ₗ[R] P))}
    {ψ : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => B) (M →ₗ[R] N))}
    {T₁ : (TensorWords R A ⊗[R] N) ⊗[R] TensorWords R B →ₗ[R] P}
    {T₂ : (TensorWords R A ⊗[R] M) ⊗[R] TensorWords R B →ₗ[R] N}
    (hT₁ : ∀ i j (a : Fin i → A) (b : Fin j → B) (y : N),
      T₁ ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ y) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) = φ i j a b y)
    (hT₂ : ∀ i j (a : Fin i → A) (b : Fin j → B) (x : M),
      T₂ ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) = ψ i j a b x)
    (i j : ℕ) (a : Fin i → A) (b : Fin j → B) (x : M) :
    ungradedBimoduleComp φ ψ i j a b x =
      ∑ q ∈ range (j + 1), ∑ p ∈ range (i + 1),
        T₁ ((TensorWords.subword R a 0 p ⊗ₜ
            T₂ ((TensorWords.subword R a p (i - p) ⊗ₜ x) ⊗ₜ TensorWords.subword R b 0 q)) ⊗ₜ
          TensorWords.subword R b q (j - q)) := by
  symm
  rw [ungradedBimoduleComp_def, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hp := p.isLt
  have hq := q.isLt
  rw [TensorWords.subword_eq_of_tprod R _ (by omega : 0 + (p : ℕ) ≤ i),
    TensorWords.subword_eq_of_tprod R _ (by omega : (p : ℕ) + (i - p) ≤ i),
    TensorWords.subword_eq_of_tprod R _ (by omega : 0 + (q : ℕ) ≤ j),
    TensorWords.subword_eq_of_tprod R _ (by omega : (q : ℕ) + (j - q) ≤ j), hT₂, hT₁]
  simp only [zero_add]

end PureWords

namespace IsNonUnitalDGAlgebra

variable {N : Type*} [AddCommGroup N] [Module R N]
  {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜] {dA : A →ₗ[R] A}
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ] {dB : B →ₗ[R] B}
  {F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => A)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => B) (M →ₗ[R] N))}
  {T : (TensorWords R A ⊗[R] M) ⊗[R] TensorWords R B →ₗ[R] N}

/-- **The bar differential of the left DG algebra on pure words**, in characteristic two. Let `T` be
a linear map out of the bar bicomodule which on pure words `a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ` is the family
`F`. Apply the bar differential of `A` to the left word of `a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ` after removing a
prefix of the right word by the counit: only the empty prefix survives, and the result read through
`T` is the sum of the differential and product terms of the ungraded relations in the left inputs,
those of the family `TauCeti.ungradedBimoduleLeftFamily F j b`. -/
theorem sum_apply_counit_smul_tmul_subword_of_charTwo [CharP R 2]
    (hA : IsNonUnitalDGAlgebra 𝒜 dA)
    (hT : ∀ i j (a : Fin i → A) (b : Fin j → B) (x : M),
      T ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) = F i j a b x)
    (i j : ℕ) (a : ℕ → A) (b : Fin j → B) (x : M) :
    ∑ q ∈ range (j + 1),
        T ((Coalgebra.counit (R := R) (TensorWords.subword R b 0 q) •
            hA.toAInfinityAlgebra.coaugmentedBarDifferential
              (TensorWords.subword R (fun l : Fin i ↦ a l) 0 i) ⊗ₜ x) ⊗ₜ
          TensorWords.subword R b q (j - q)) =
      ungradedStasheffDiff (ungradedBimoduleLeftFamily F j b) dA i (fun l : Fin i ↦ a l) x +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F j b) i (fun l : Fin i ↦ a l) x := by
  -- Only the empty prefix of the right word survives the counit.
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun q _ ↦ by
    rw [TensorWords.counit_eq_counit, TensorWords.counit_subword_of_pos R _ (by omega),
      zero_smul, TensorProduct.zero_tmul, map_zero], zero_add,
    TensorWords.subword_length_zero R _ (by omega), Nat.sub_zero, TensorWords.counit_eq_counit,
    TensorWords.counit_one, one_smul, ← TensorWords.of_tprod_eq_subword,
    ← TensorWords.of_tprod_eq_subword]
  set Φ := T ∘ₗ (TensorProduct.mk R _ (TensorWords R B)).flip
      (TensorWords.of R B j (PiTensorProduct.tprod R b)) ∘ₗ
    (TensorProduct.mk R (TensorWords R A) M).flip x
  have hF (k : ℕ) (a' : Fin k → A) : ungradedBimoduleLeftFamily F j b k a' x =
      (Φ.compMultilinearMap ((TensorWords.of R A k).compMultilinearMap
        (PiTensorProduct.tprod R))) a' := by
    simp only [Φ, ungradedBimoduleLeftFamily_apply, ← hT, LinearMap.compMultilinearMap_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  have hΦ := hA.apply_coaugmentedBarDifferential_of_tprod_of_charTwo Φ i a
  simp only [Φ, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hΦ
  rw [hΦ]
  congr 1
  · exact (ungradedStasheffDiff_apply_eq_of_apply_eq _ _ hF _ _ _).symm
  · exact (ungradedStasheffMul_apply_eq_of_apply_eq _ _ hF _ _).symm

/-- **The bar differential of the right DG algebra on pure words**, in characteristic two. Let `T`
be a linear map out of the bar bicomodule which on pure words `a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ` is the family
`F`. Apply the bar differential of `B` to the right word of `a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ`: read through
`T`, the result is the sum of the differential and product terms of the ungraded relations in the
right inputs, those of the family `n ↦ F i n a`. -/
theorem apply_tmul_coaugmentedBarDifferential_subword_of_charTwo [CharP R 2]
    (hB : IsNonUnitalDGAlgebra ℬ dB)
    (hT : ∀ i j (a : Fin i → A) (b : Fin j → B) (x : M),
      T ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) = F i j a b x)
    (i j : ℕ) (a : Fin i → A) (b : ℕ → B) (x : M) :
    T ((TensorWords.subword R a 0 i ⊗ₜ x) ⊗ₜ
        hB.toAInfinityAlgebra.coaugmentedBarDifferential
          (TensorWords.subword R (fun l : Fin j ↦ b l) 0 j)) =
      ungradedStasheffDiff (fun n ↦ F i n a) dB j (fun l : Fin j ↦ b l) x +
        ungradedStasheffMul (fun n ↦ F i n a) j (fun l : Fin j ↦ b l) x := by
  rw [← TensorWords.of_tprod_eq_subword, ← TensorWords.of_tprod_eq_subword]
  set Φ := T ∘ₗ TensorProduct.mk R _ (TensorWords R B)
    (TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x)
  have hF (k : ℕ) (b' : Fin k → B) : F i k a b' x =
      (Φ.compMultilinearMap ((TensorWords.of R B k).compMultilinearMap
        (PiTensorProduct.tprod R))) b' := by
    simp only [Φ, ← hT, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply]
  have hΦ := hB.apply_coaugmentedBarDifferential_of_tprod_of_charTwo Φ j b
  simp only [Φ, LinearMap.comp_apply, TensorProduct.mk_apply] at hΦ
  rw [hΦ]
  congr 1
  · exact (ungradedStasheffDiff_apply_eq_of_apply_eq _ _ hF _ _ _).symm
  · exact (ungradedStasheffMul_apply_eq_of_apply_eq _ _ hF _ _).symm

end IsNonUnitalDGAlgebra

namespace AInfinityBimodule

/-! ### The Stasheff relations in characteristic two -/

section DG

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {dA : A →ₗ[R] A} {hA : IsNonUnitalDGAlgebra 𝒜 dA}
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dB : B →ₗ[R] B} {hB : IsNonUnitalDGAlgebra ℬ dB}
  (MM : AInfinityBimodule hA.toAInfinityAlgebra hB.toAInfinityAlgebra M)

/-- **The bar differential of an `A∞` bimodule over DG algebras on pure words**, in characteristic
two. Let `T` be a linear map out of the bar bicomodule of `M` which on pure words
`a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ` is the family `F`. Read through `T`, the bar differential of `MM` on
`a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ` is the sum of the composite terms of `F` after the operations of `MM` and
the differential and product terms of `F` in the left and in the right inputs. -/
theorem apply_barDifferential_tmul_of_tprod_of_charTwo [CharP R 2] {N : Type*} [AddCommGroup N]
    [Module R N] {F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => B) (M →ₗ[R] N))}
    {T : (TensorWords R A ⊗[R] M) ⊗[R] TensorWords R B →ₗ[R] N}
    (hT : ∀ i j (a : Fin i → A) (b : Fin j → B) (x : M),
      T ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) = F i j a b x)
    (i j : ℕ) (a : Fin i → A) (b : Fin j → B) (x : M) :
    T (MM.barDifferential ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b))) =
      ungradedBimoduleComp F MM.ungradedAct i j a b x +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F j b) dA i a x +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F j b) i a x +
        ungradedStasheffDiff (fun n => F i n a) dB j b x +
        ungradedStasheffMul (fun n => F i n a) j b x := by
  -- Extend the tuples to families indexed by the naturals, the form taken by the bar differential
  -- of a DG algebra.
  obtain ⟨a, rfl⟩ : ∃ a' : ℕ → A, (fun l : Fin i ↦ a' l) = a :=
    Fin.val_injective.surjective_comp_right a
  obtain ⟨b, rfl⟩ : ∃ b' : ℕ → B, (fun l : Fin j ↦ b' l) = b :=
    Fin.val_injective.surjective_comp_right b
  rw [barDifferential_eq, TensorWords.of_tprod_eq_subword, TensorWords.of_tprod_eq_subword,
    gradedCoderiv_tmul_subword]
  simp only [InternalGrading.twistedTuple_eq_self_of_charTwo,
    InternalGrading.koszulTwist_eq_id_of_charTwo, LinearMap.id_apply, leftTaylor_tmul_subword,
    TensorProduct.add_tmul, TensorProduct.sum_tmul, map_add, map_sum, Finset.sum_add_distrib,
    zero_add]
  have hM := fun i j a b x ↦ MM.taylor_tmul_of_tprod_of_charTwo i j a x b
  rw [← ungradedBimoduleComp_eq_sum_sum_subword hT hM,
    hA.sum_apply_counit_smul_tmul_subword_of_charTwo hT,
    hB.apply_tmul_coaugmentedBarDifferential_subword_of_charTwo hT]
  abel

/-- In characteristic two, the operations of an `A∞` bimodule over DG algebras satisfy the ungraded
`A∞` bimodule relation: it is the Taylor component of the square of the bar differential on a pure
word. -/
private theorem stasheff_ungradedAct [CharP R 2] (i j : ℕ) (a : Fin i → A) (b : Fin j → B)
    (x : M) :
    ungradedBimoduleComp MM.ungradedAct MM.ungradedAct i j a b x +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily MM.ungradedAct j b) dA i a x +
        ungradedStasheffMul (ungradedBimoduleLeftFamily MM.ungradedAct j b) i a x +
        ungradedStasheffDiff (fun n => MM.ungradedAct i n a) dB j b x +
        ungradedStasheffMul (fun n => MM.ungradedAct i n a) j b x = 0 := by
  have h := LinearMap.congr_fun MM.taylor_comp_barDifferential
    ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
      TensorWords.of R B j (PiTensorProduct.tprod R b))
  rwa [LinearMap.comp_apply, LinearMap.zero_apply, MM.apply_barDifferential_tmul_of_tprod_of_charTwo
    (fun i j a b x ↦ MM.taylor_tmul_of_tprod_of_charTwo i j a x b)] at h

/-! ### The ungraded bimodule -/

/-- **Forgetting the grading of an `A∞` bimodule in characteristic two.** Over a ring of
characteristic two, a `ℤ`-graded `A∞` bimodule over nonunital DG algebras `(A, dA)` on the left and
`(B, dB)` on the right is an ungraded `A∞` bimodule over `(A, dA)` and `(B, dB)` with the same
operations: `m_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` is `MM.m i j x a b`
(`TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule_act`). Its relations are the components of
the square-zero law of the bimodule bar differential: in characteristic two the Koszul twists of
the suspension are the identity, so on pure words the Taylor map is the operation `m_{i,1,j}`, and
the bar differentials of the DG algebras replace a letter by its differential or two adjacent
letters by their product. No homogeneity is needed. -/
noncomputable def toUngradedAInfinityBimodule [CharP R 2] : UngradedAInfinityBimodule dA dB M where
  act := MM.ungradedAct
  stasheff := MM.stasheff_ungradedAct

/-- The operation `m_{i,1,j}` of the ungraded bimodule is the operation `m_{i,1,j}` of the graded
bimodule. -/
@[simp]
theorem toUngradedAInfinityBimodule_act [CharP R 2] (i j : ℕ) (a : Fin i → A) (b : Fin j → B)
    (x : M) : MM.toUngradedAInfinityBimodule.act i j a b x = MM.m i j x a b :=
  MM.ungradedAct_apply i j a b x

/-- The operations of the ungraded bimodule are the operations
`TauCeti.AInfinityBimodule.ungradedAct` of the graded bimodule, as multilinear maps. -/
theorem toUngradedAInfinityBimodule_act_eq [CharP R 2] :
    MM.toUngradedAInfinityBimodule.act = MM.ungradedAct :=
  (rfl)

end DG

end AInfinityBimodule

/-! ### The diagonal bimodule -/

namespace IsNonUnitalDGAlgebra

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A}

/-- **The diagonal bimodule of a DG algebra forgets to the identity type `AA` bimodule.** In
characteristic two, the ungraded bimodule of the diagonal `A∞` bimodule of a nonunital DG algebra
`(A, d)` is `A` with `m_{0,1,0} = d`, `m_{1,1,0}(a, x) = a * x`, `m_{0,1,1}(x, b) = x * b` and no
other operations: the differential bimodule of the ungraded DG algebra `(A, d)` over itself. -/
theorem toUngradedAInfinityBimodule_toBimodule [CharP R 2] (h : IsNonUnitalDGAlgebra 𝒜 d) :
    h.toAInfinityAlgebra.toBimodule.toUngradedAInfinityBimodule =
      h.isUngradedDGAlgebra.toUngradedAInfinityBimodule := by
  ext i j a b x
  rw [AInfinityBimodule.toUngradedAInfinityBimodule_act, ← AInfinityBimodule.ungradedAct_apply,
    ← AInfinityBimodule.taylor_tmul_of_tprod_of_charTwo,
    AInfinityAlgebra.toBimodule_taylor_of_tprod, AInfinityAlgebra.taylor_of_tprod]
  simp only [InternalGrading.koszulTwist_eq_id_of_charTwo, LinearMap.id_apply]
  match i, j with
  | 0, 0 =>
    rw [toAInfinityAlgebra_m_one_apply,
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_zero]
    simp only [Fin.append_left_nil a _ rfl, Fin.cast_refl, Function.comp_apply, id_eq,
      Fin.cons_zero]
  | 1, 0 =>
    rw [toAInfinityAlgebra_m_two_apply,
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_one_zero, smul_eq_mul]
    simp only [Fin.append_left_eq_cons a, Fin.cast_refl, Function.comp_apply, id_eq,
      Fin.cons_zero, Fin.cons_one]
  | 0, 1 =>
    rw [toAInfinityAlgebra_m_two_apply,
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_one,
      op_smul_eq_mul]
    simp only [Fin.append_left_nil a _ rfl, Fin.cast_refl, Function.comp_apply, id_eq,
      Fin.cons_zero, Fin.cons_one]
  | i + 2, j =>
    rw [toAInfinityAlgebra_m_of_three_le h (by omega),
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_add_two]
    simp only [_root_.zero_apply, LinearMap.zero_apply]
  | 1, j + 1 =>
    rw [toAInfinityAlgebra_m_of_three_le h (by omega),
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_one_add_one]
    simp only [_root_.zero_apply, LinearMap.zero_apply]
  | 0, j + 2 =>
    rw [toAInfinityAlgebra_m_of_three_le h (by omega),
      IsUngradedDGRightModule.toUngradedAInfinityBimodule_act_zero_add_two]
    simp only [_root_.zero_apply, LinearMap.zero_apply]

end IsNonUnitalDGAlgebra

end TauCeti
