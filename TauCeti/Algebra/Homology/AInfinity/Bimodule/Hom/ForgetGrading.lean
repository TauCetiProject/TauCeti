/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.ForgetGrading
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Cohomology
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Ungraded
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.LinearAlgebra.Multilinear.Flip

/-!
# Forgetting the grading of a morphism of `A∞` bimodules in characteristic two

Over a ring of characteristic two, a `ℤ`-graded `A∞` bimodule over nonunital DG algebras `(A, dA)`
and `(B, dB)` is an ungraded `A∞` bimodule with the same operations
(`TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule`), a type `AA` bimodule of bordered
Heegaard Floer homology. This file does the same for morphisms: a morphism `f : M → N` of graded
`A∞` bimodules (`TauCeti.AInfinityBimoduleHom`) is a morphism of the ungraded bimodules
(`TauCeti.UngradedAInfinityBimoduleHom`) whose component `f_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` is
the unsuspended component `f.component i j x a b`
(`TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom`). This is the two-sided counterpart
of `TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom`.

The relations of the ungraded morphism are the components of the equation
`NN.taylor ∘ f.barMap = f.taylor ∘ MM.barDifferential` on pure words
`a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ`, as for the bimodules themselves:

* the bar map deconcatenates both words and applies the Taylor map of `f` to the inner pieces
  (`TauCeti.AInfinityBimoduleHom.barMap_tmul_subword`), so the left side gives the composite terms
  of the operations of `N` after `f`;
* the bar differential of `M` gives the composite terms of `f` after the operations of `M`, and the
  terms in which the bar differentials of the DG algebras act on the left or the right word: the
  differential and product terms of the ungraded relation.

In characteristic two every Koszul twist is the identity, so on pure words the Taylor maps are the
unsuspended components, and no homogeneity of the inputs is needed. Forgetting the grading sends
the identity morphism to the identity morphism
(`TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_id`) and composites to composites
(`TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_comp`): the Taylor map of `g ∘ f` is
that of `g` after the bar map of `f`, which on a pure word gives the composite terms of the
unsuspended components.

## Main definitions

* `TauCeti.AInfinityBimoduleHom.ungradedMap`: the unsuspended components of a morphism as
  multilinear maps in the left and in the right inputs with values in linear maps.
* `TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom`: in characteristic two, a morphism
  of `A∞` bimodules over nonunital DG algebras as a morphism of the ungraded bimodules.

## Main results

* `TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_map`: the components of the
  ungraded morphism are the unsuspended components of the graded morphism.
* `TauCeti.AInfinityBimoduleHom.taylor_tmul_of_tprod_eq_toUngradedAInfinityBimoduleHom_map`: on a
  pure word, the Taylor map is a component of the ungraded morphism.
* `TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_id` and
  `TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_comp`: forgetting the grading
  preserves identities and composition.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂` and
  their morphisms).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Sections 4–5 (morphisms of `A∞` modules and bimodules).
-/

public section

open Finset

namespace TauCeti

variable {R A B M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

namespace AInfinityBimoduleHom

/-! ### The components as multilinear maps in the algebra inputs -/

section UngradedMap

variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B} {MM : AInfinityBimodule AA BB M}
  {NN : AInfinityBimodule AA BB N} (f : AInfinityBimoduleHom MM NN)

/-- The unsuspended component `f_{i,1,j}` of a morphism of `A∞` bimodules, with its `i` left inputs
first and its `j` right inputs second: a multilinear map in the left inputs with values in the
multilinear maps in the right inputs with values in the linear maps between the bimodules. This is
the form of the components of a morphism of ungraded `A∞` bimodules
(`TauCeti.UngradedAInfinityBimoduleHom`). -/
noncomputable def ungradedMap (i j : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => B) (M →ₗ[R] N)) :=
  (f.component i j).flipMultilinear₂

@[simp]
theorem ungradedMap_apply (i j : ℕ) (a : Fin i → A) (b : Fin j → B) (x : M) :
    f.ungradedMap i j a b x = f.component i j x a b :=
  (f.component i j).flipMultilinear₂_apply_apply_apply a b x

/-- In characteristic two, the Taylor map of a morphism on pure words is its unsuspended component:
the Koszul twists of the suspension are the identity. -/
theorem taylor_tmul_of_tprod_of_charTwo [CharP R 2] (i j : ℕ) (a : Fin i → A) (x : M)
    (b : Fin j → B) :
    f.taylor ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) = f.ungradedMap i j a b x := by
  simp only [taylor_tmul_of_tprod, InternalGrading.koszulTwist_eq_id_of_charTwo,
    LinearMap.id_apply, ungradedMap_apply]

end UngradedMap

/-! ### The ungraded morphism -/

variable [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {dA : A →ₗ[R] A} {hA : IsNonUnitalDGAlgebra 𝒜 dA}
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dB : B →ₗ[R] B} {hB : IsNonUnitalDGAlgebra ℬ dB}
  {MM : AInfinityBimodule hA.toAInfinityAlgebra hB.toAInfinityAlgebra M}
  {NN : AInfinityBimodule hA.toAInfinityAlgebra hB.toAInfinityAlgebra N}

/-- In characteristic two, the unsuspended components of a morphism of `A∞` bimodules over DG
algebras satisfy the relations of a morphism of ungraded `A∞` bimodules: they are the Taylor
component of the equation `NN.taylor ∘ f.barMap = f.taylor ∘ MM.barDifferential` on a pure word,
each term of which occurs twice. -/
private theorem stasheff_ungradedMap [CharP R 2] (f : AInfinityBimoduleHom MM NN) (i j : ℕ)
    (a : Fin i → A) (b : Fin j → B) (x : M) :
    ungradedBimoduleComp f.ungradedMap MM.ungradedAct i j a b x +
        ungradedBimoduleComp NN.ungradedAct f.ungradedMap i j a b x +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily f.ungradedMap j b) dA i a x +
        ungradedStasheffMul (ungradedBimoduleLeftFamily f.ungradedMap j b) i a x +
        ungradedStasheffDiff (fun n => f.ungradedMap i n a) dB j b x +
        ungradedStasheffMul (fun n => f.ungradedMap i n a) j b x = 0 := by
  -- Extend the tuples to families indexed by the naturals, the form taken by the bar differential
  -- of a DG algebra.
  obtain ⟨a, rfl⟩ : ∃ a' : ℕ → A, (fun l : Fin i ↦ a' l) = a :=
    Fin.val_injective.surjective_comp_right a
  obtain ⟨b, rfl⟩ : ∃ b' : ℕ → B, (fun l : Fin j ↦ b' l) = b :=
    Fin.val_injective.surjective_comp_right b
  have h := LinearMap.congr_fun f.taylor_comp_barMap
    ((TensorWords.of R A i (PiTensorProduct.tprod R fun l : Fin i ↦ a l) ⊗ₜ x) ⊗ₜ
      TensorWords.of R B j (PiTensorProduct.tprod R fun l : Fin j ↦ b l))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorWords.of_tprod_eq_subword,
    TensorWords.of_tprod_eq_subword, barMap_tmul_subword, AInfinityBimodule.barDifferential_eq,
    AInfinityBimodule.gradedCoderiv_tmul_subword] at h
  simp only [InternalGrading.twistedTuple_eq_self_of_charTwo,
    InternalGrading.koszulTwist_eq_id_of_charTwo, LinearMap.id_apply,
    AInfinityBimodule.leftTaylor_tmul_subword, TensorProduct.add_tmul, TensorProduct.sum_tmul,
    map_add, map_sum, Finset.sum_add_distrib, zero_add] at h
  have hM := fun i j a b x ↦ MM.taylor_tmul_of_tprod_of_charTwo i j a x b
  have hN := fun i j a b x ↦ NN.taylor_tmul_of_tprod_of_charTwo i j a x b
  have hf := fun i j a b x ↦ f.taylor_tmul_of_tprod_of_charTwo i j a x b
  rw [← ungradedBimoduleComp_eq_sum_sum_subword hN hf,
    ← ungradedBimoduleComp_eq_sum_sum_subword hf hM,
    hA.sum_apply_counit_smul_tmul_subword_of_charTwo hf,
    hB.apply_tmul_coaugmentedBarDifferential_subword_of_charTwo hf] at h
  rw [h]
  -- Each remaining term appears twice.
  set C := ungradedBimoduleComp f.ungradedMap MM.ungradedAct i j (fun l : Fin i ↦ a l)
    (fun l : Fin j ↦ b l) x
  set DA := ungradedStasheffDiff (ungradedBimoduleLeftFamily f.ungradedMap j fun l : Fin j ↦ b l)
    dA i (fun l : Fin i ↦ a l) x
  set MA := ungradedStasheffMul (ungradedBimoduleLeftFamily f.ungradedMap j fun l : Fin j ↦ b l)
    i (fun l : Fin i ↦ a l) x
  set DB := ungradedStasheffDiff (fun n ↦ f.ungradedMap i n fun l : Fin i ↦ a l) dB j
    (fun l : Fin j ↦ b l) x
  set MB := ungradedStasheffMul (fun n ↦ f.ungradedMap i n fun l : Fin i ↦ a l) j
    (fun l : Fin j ↦ b l) x
  calc C + (C + (DA + MA) + (DB + MB)) + DA + MA + DB + MB =
      (C + C) + ((DA + DA) + (MA + MA) + ((DB + DB) + (MB + MB))) := by abel
    _ = 0 := by simp only [add_self_eq_zero_of_charTwo R]

/-- **Forgetting the grading of a morphism of `A∞` bimodules in characteristic two.** Over a ring
of characteristic two, a morphism `f` of `ℤ`-graded `A∞` bimodules over nonunital DG algebras
`(A, dA)` on the left and `(B, dB)` on the right is a morphism of the ungraded `A∞` bimodules
(`TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule`) with the same components:
`f_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` is `f.component i j x a b`
(`TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_map`). Its relations are the
components of the equation `NN.taylor ∘ f.barMap = f.taylor ∘ MM.barDifferential` on pure words:
in characteristic two the Koszul twists of the suspension are the identity, and the bar
differentials of the DG algebras replace a letter by its differential or two adjacent letters by
their product. No homogeneity is needed. -/
noncomputable def toUngradedAInfinityBimoduleHom [CharP R 2] (f : AInfinityBimoduleHom MM NN) :
    UngradedAInfinityBimoduleHom MM.toUngradedAInfinityBimodule
      NN.toUngradedAInfinityBimodule where
  map := f.ungradedMap
  stasheff i j a b x := by
    rw [AInfinityBimodule.toUngradedAInfinityBimodule_act_eq,
      AInfinityBimodule.toUngradedAInfinityBimodule_act_eq]
    exact f.stasheff_ungradedMap i j a b x

/-- The component `f_{i,1,j}` of the ungraded morphism is the unsuspended component of `f` with `i`
left and `j` right inputs. -/
@[simp]
theorem toUngradedAInfinityBimoduleHom_map [CharP R 2] (f : AInfinityBimoduleHom MM NN) (i j : ℕ)
    (a : Fin i → A) (b : Fin j → B) (x : M) :
    f.toUngradedAInfinityBimoduleHom.map i j a b x = f.component i j x a b :=
  f.ungradedMap_apply i j a b x

/-- The component of the ungraded morphism with no algebra inputs is the linear part of `f`. -/
theorem toUngradedAInfinityBimoduleHom_map_zero_zero [CharP R 2] (f : AInfinityBimoduleHom MM NN)
    (a : Fin 0 → A) (b : Fin 0 → B) (x : M) :
    f.toUngradedAInfinityBimoduleHom.map 0 0 a b x = f.linearPart x := by
  rw [toUngradedAInfinityBimoduleHom_map, component_zero_zero_apply, taylor_one_tmul_tmul_one]

/-- In characteristic two, the Taylor map of `f` on a pure word `a₁ ⋯ aᵢ ⊗ x ⊗ b₁ ⋯ bⱼ` is the
component `f_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` of the ungraded morphism. -/
theorem taylor_tmul_of_tprod_eq_toUngradedAInfinityBimoduleHom_map [CharP R 2]
    (f : AInfinityBimoduleHom MM NN) (i j : ℕ) (a : Fin i → A) (b : Fin j → B) (x : M) :
    f.taylor ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
        TensorWords.of R B j (PiTensorProduct.tprod R b)) =
      f.toUngradedAInfinityBimoduleHom.map i j a b x := by
  rw [taylor_tmul_of_tprod_of_charTwo, ungradedMap_apply, toUngradedAInfinityBimoduleHom_map]

/-- **Forgetting the grading preserves identities.** -/
@[simp]
theorem toUngradedAInfinityBimoduleHom_id [CharP R 2] :
    (AInfinityBimoduleHom.id MM).toUngradedAInfinityBimoduleHom =
      UngradedAInfinityBimoduleHom.id MM.toUngradedAInfinityBimodule := by
  ext i j a b x
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    rw [toUngradedAInfinityBimoduleHom_map_zero_zero, linearPart_id,
      UngradedAInfinityBimoduleHom.id_map_zero_zero, LinearMap.id_apply]
  · rw [toUngradedAInfinityBimoduleHom_map, component_id_of_pos MM (by omega),
      UngradedAInfinityBimoduleHom.id_map_eq_zero h]
    simp only [zero_apply, LinearMap.zero_apply]

/-- **Forgetting the grading preserves composition**, over a ring of characteristic two. -/
@[simp]
theorem toUngradedAInfinityBimoduleHom_comp [CharP R 2] {P : Type*} [AddCommGroup P] [Module R P]
    {PP : AInfinityBimodule hA.toAInfinityAlgebra hB.toAInfinityAlgebra P}
    (g : AInfinityBimoduleHom NN PP) (f : AInfinityBimoduleHom MM NN) :
    (g.comp f).toUngradedAInfinityBimoduleHom =
      g.toUngradedAInfinityBimoduleHom.comp f.toUngradedAInfinityBimoduleHom := by
  ext i j a b x
  -- On a pure word, the Taylor map of `g ∘ f` is the Taylor map of `g` after the bar map of `f`,
  -- which deconcatenates both words and applies the Taylor map of `f` to the inner pieces: these
  -- are the composite terms of the components.
  rw [UngradedAInfinityBimoduleHom.comp_map_apply, ungradedBimoduleComp_eq_sum_sum_subword
      g.taylor_tmul_of_tprod_eq_toUngradedAInfinityBimoduleHom_map
      f.taylor_tmul_of_tprod_eq_toUngradedAInfinityBimoduleHom_map,
    ← taylor_tmul_of_tprod_eq_toUngradedAInfinityBimoduleHom_map, taylor_comp,
    LinearMap.comp_apply, TensorWords.of_tprod_eq_subword, TensorWords.of_tprod_eq_subword,
    barMap_tmul_subword]
  simp only [map_sum, zero_add]

end AInfinityBimoduleHom

end TauCeti
