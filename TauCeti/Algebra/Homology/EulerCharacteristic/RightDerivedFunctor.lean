/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
public import TauCeti.Algebra.Homology.EulerCharacteristic.HomologicalFunctor
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Comp.Basic
import TauCeti.Algebra.Homology.EulerCharacteristic.DerivedCategory

/-!
# Euler characteristics of right derived functors

Let `G : D ⥤ R-Mod` be an additive functor on an abelian category. For an object `Y` with
`RᵖG(Y)` of finite length for all `p` and zero for large `p`, consider the Euler characteristic
`∑ₚ (-1)ᵖ ℓ_R(RᵖG(Y))`. It is the Euler characteristic of `Y[0]` for the homological functor
`H⁰ ∘ RG` on the bounded below derived category
(`CategoryTheory.Functor.lengthEulerChar_singleFunctor_obj`).

The main result concerns a composite `F ⋙ G` for which `F : C ⥤ D` sends injective objects to right
acyclic objects for the left exact functor `G`, as in the Grothendieck spectral sequence
`RᵖG(RᵠF(X)) ⇒ Rᵖ⁺ᵠ(F ⋙ G)(X)`. If `RᵠF(X)` vanishes for large `q`, and each `RᵠF(X)` satisfies the
above finiteness condition for `G`, then so does `X` for `F ⋙ G`, and

`∑ₙ (-1)ⁿ ℓ_R(Rⁿ(F ⋙ G)(X)) = ∑_q (-1)ᵠ ∑ₚ (-1)ᵖ ℓ_R(RᵖG(RᵠF(X)))`

(`CategoryTheory.Functor.finsum_length_rightDerived_comp`). For cohomology and direct images of
sheaves this is the Euler characteristic form of the Leray spectral sequence.

## References

* [Stacks Project, Lemma 13.22.2 (Tag 015N)](https://stacks.math.columbia.edu/tag/015N), the
  Grothendieck spectral sequence of a composite functor.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Limits

universe w w' w'' v v' v'' u u' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [EnoughInjectives D] [HasDerivedCategory.{w'} D]
  {R : Type u''} [Ring R] [HasDerivedCategory.{w''} (ModuleCat.{v''} R)]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ ModuleCat.{v''} R) [G.Additive]

section Single

/-- In natural degrees the cohomology of `Y[0]` for `H⁰ ∘ RG` is `RⁿG(Y)`. The `n`th shift of
`H⁰ ∘ RG` for the composite shift sequence is `RG ⋙ Plus.homologyFunctor _ n` by definition. -/
private def shiftSingleIso (Y : D) (n : ℕ) :
    ((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0).shift (n : ℤ)).obj
      ((Plus.singleFunctor D 0).obj Y) ≅ (G.rightDerived n).obj Y :=
  (G.rightDerivedFunctorPlusHomologyIso n).app Y

/-- In negative degrees the cohomology of `Y[0]` for `H⁰ ∘ RG` vanishes. -/
private lemma subsingleton_shift_of_notMem_range (Y : D) {n : ℤ}
    (hn : n ∉ Set.range ((↑) : ℕ → ℤ)) :
    Subsingleton (((G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0).shift n).obj
      ((Plus.singleFunctor D 0).obj Y)) :=
  ModuleCat.subsingleton_of_isZero ((Plus.ι.obj (G.rightDerivedFunctorPlus.obj
    ((Plus.singleFunctor D 0).obj Y))).isZero_of_isGE 0 n
    (not_le.1 fun h ↦ hn ⟨n.toNat, Int.toNat_of_nonneg h⟩))

variable {G} in
/-- If the modules `RⁿG(Y)` have finite length and vanish in large degrees, then `Y[0]` has finite
length cohomology for the homological functor `H⁰ ∘ RG`. -/
theorem hasFiniteLengthCohomology_singleFunctor_obj {Y : D}
    (h : ∀ n, IsFiniteLength R ((G.rightDerived n).obj Y)) {N : ℕ}
    (hN : ∀ n, N ≤ n → IsZero ((G.rightDerived n).obj Y)) :
    (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0).HasFiniteLengthCohomology
      ((Plus.singleFunctor D 0).obj Y) where
  isFiniteLength n := by
    by_cases hn : n ∈ Set.range ((↑) : ℕ → ℤ)
    · obtain ⟨n, rfl⟩ := hn
      exact (G.shiftSingleIso Y n).symm.toLinearEquiv.isFiniteLength (h n)
    · have := G.subsingleton_shift_of_notMem_range Y hn
      exact .of_subsingleton
  finite_nontrivial := by
    refine ((Set.finite_Iio N).image ((↑) : ℕ → ℤ)).subset fun n (hn : Nontrivial _) ↦ ?_
    obtain ⟨n, rfl⟩ : n ∈ Set.range ((↑) : ℕ → ℤ) := by
      by_contra hn'
      exact not_subsingleton _ (G.subsingleton_shift_of_notMem_range Y hn')
    refine ⟨n, Set.mem_Iio.2 (not_le.1 fun hNn ↦ ?_), rfl⟩
    exact not_subsingleton _ (ModuleCat.subsingleton_of_isZero
      ((hN n hNn).of_iso (G.shiftSingleIso Y n)))

/-- The Euler characteristic of `Y[0]` for the homological functor `H⁰ ∘ RG` is the alternating sum
of the lengths of the modules `RⁿG(Y)`. -/
theorem lengthEulerChar_singleFunctor_obj (Y : D) :
    (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0).lengthEulerChar
      ((Plus.singleFunctor D 0).obj Y) =
      ∑ᶠ n : ℕ, (-1) ^ n * ((Module.length R ((G.rightDerived n).obj Y)).toNat : ℤ) := by
  rw [lengthEulerChar_def,
    ← TauCeti.finsum_comp_eq_of_injective (Nat.cast_injective (R := ℤ)) _ fun n hn ↦ ?_]
  · exact finsum_congr fun n ↦ by
      rw [(G.shiftSingleIso Y n).toLinearEquiv.length_eq, Int.coe_negOnePow_natCast]
  · have := G.subsingleton_shift_of_notMem_range Y hn
    simp [Module.length_eq_zero]

end Single

section Comp

variable {X : C} (h : ∀ p q, IsFiniteLength R ((G.rightDerived p).obj ((F.rightDerived q).obj X)))
  (hp : ∀ q, ∃ N, ∀ p, N ≤ p → IsZero ((G.rightDerived p).obj ((F.rightDerived q).obj X))) {N : ℕ}
  (hq : ∀ q, N ≤ q → IsZero ((F.rightDerived q).obj X))

omit [EnoughInjectives D] in
/-- The complex `RF(X[0])` has cohomology in degrees `≥ 0`. -/
private lemma isGE_rightDerivedFunctorPlus_obj (X : C) :
    (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)).IsGE 0 :=
  (Plus.isGE_ι_obj_iff _ 0).1 inferInstance

omit [EnoughInjectives D] in
include hq in
/-- The complex `RF(X[0])` has cohomology in degrees `≤ N`. -/
private lemma isLE_rightDerivedFunctorPlus_obj :
    (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)).IsLE N :=
  (Plus.isLE_ι_obj_iff _ _).1 <| (isLE_iff _ _).2 fun q hq' ↦ by
    lift q to ℕ using by omega
    exact (hq q (by omega)).of_iso ((F.rightDerivedFunctorPlusHomologyIso q).app X)

include hp h in
/-- The cohomology objects of `RF(X[0])` have finite length cohomology for `H⁰ ∘ RG`. -/
private lemma hasFiniteLengthCohomology_homology (q : ℤ) :
    (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0).HasFiniteLengthCohomology
      ((Plus.singleFunctor D 0).obj ((Plus.homologyFunctor D q).obj
        (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)))) := by
  obtain hq' | hq' := lt_or_ge q 0
  · -- In negative degrees the cohomology object is zero.
    have := F.isGE_rightDerivedFunctorPlus_obj X
    have h1 (n : ℕ) := (G.rightDerived n).map_isZero (Plus.isZero_homology_of_isGE
      (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)) 0 q hq')
    exact hasFiniteLengthCohomology_singleFunctor_obj (N := 0)
      (fun n ↦ have := ModuleCat.subsingleton_of_isZero (h1 n); .of_subsingleton) fun n _ ↦ h1 n
  · lift q to ℕ using hq'
    obtain ⟨N, hN⟩ := hp q
    exact (hasFiniteLengthCohomology_singleFunctor_obj (h · q) hN).of_iso
      ((Plus.singleFunctor D 0).mapIso ((F.rightDerivedFunctorPlusHomologyIso q).app X)).symm

variable [PreservesFiniteLimits G] (hF : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I))

include hF h hp hq

/-- Suppose that `F` sends injective objects to right acyclic objects for the left exact functor
`G`, that `RᵠF(X) = 0` for large `q`, and that for every `q` the modules `RᵖG(RᵠF(X))` have finite
length and vanish for large `p`. Then the modules `Rⁿ(F ⋙ G)(X)` have finite length. -/
theorem isFiniteLength_rightDerived_comp_obj (n : ℕ) :
    IsFiniteLength R (((F ⋙ G).rightDerived n).obj X) := by
  have := F.isGE_rightDerivedFunctorPlus_obj X
  have := F.isLE_rightDerivedFunctorPlus_obj hq
  have hK := HasFiniteLengthCohomology.of_homology _ 0 N
    (F.hasFiniteLengthCohomology_homology G h hp)
  exact LinearEquiv.isFiniteLength (((Plus.homologyFunctor _ n).mapIso
    ((F.rightDerivedFunctorPlusCompIso G hF).app ((Plus.singleFunctor C 0).obj X))).symm ≪≫
      ((F ⋙ G).rightDerivedFunctorPlusHomologyIso n).app X).toLinearEquiv (hK.isFiniteLength n)

/-- **The Euler characteristic of a composite of right derived functors.** Suppose that `F` sends
injective objects to right acyclic objects for the left exact functor `G`, that `RᵠF(X) = 0` for
large `q`, and that for every `q` the modules `RᵖG(RᵠF(X))` have finite length and vanish for large
`p`. Then `∑ₙ (-1)ⁿ ℓ_R(Rⁿ(F ⋙ G)(X)) = ∑_q (-1)ᵠ ∑ₚ (-1)ᵖ ℓ_R(RᵖG(RᵠF(X)))`. -/
theorem finsum_length_rightDerived_comp :
    ∑ᶠ n : ℕ, (-1) ^ n * ((Module.length R (((F ⋙ G).rightDerived n).obj X)).toNat : ℤ) =
      ∑ᶠ q : ℕ, (-1) ^ q * ∑ᶠ p : ℕ, (-1) ^ p *
        ((Module.length R ((G.rightDerived p).obj ((F.rightDerived q).obj X))).toNat : ℤ) := by
  have := F.isGE_rightDerivedFunctorPlus_obj X
  have := F.isLE_rightDerivedFunctorPlus_obj hq
  let K := F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj X)
  have hK := lengthEulerChar_eq_finsum_homology
    (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0) K 0 N
    (F.hasFiniteLengthCohomology_homology G h hp)
  have hχ : ((F ⋙ G).rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0).lengthEulerChar
      ((Plus.singleFunctor C 0).obj X) =
        (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0).lengthEulerChar K := by
    rw [lengthEulerChar_def, lengthEulerChar_def]
    -- For the composite shift sequences, the shifts are the composites with
    -- `Plus.homologyFunctor _ n`.
    exact finsum_congr fun n ↦ congrArg (fun l : ℕ∞ ↦ (n.negOnePow : ℤ) * (l.toNat : ℤ))
      ((Plus.homologyFunctor _ n).mapIso ((F.rightDerivedFunctorPlusCompIso G hF).app
        ((Plus.singleFunctor C 0).obj X))).toLinearEquiv.length_eq
  rw [← lengthEulerChar_singleFunctor_obj, hχ, hK,
    ← TauCeti.finsum_comp_eq_of_injective (Nat.cast_injective (R := ℤ)) _ fun q hq' ↦ ?_]
  · refine finsum_congr fun q ↦ ?_
    rw [Int.coe_negOnePow_natCast, ← lengthEulerChar_singleFunctor_obj]
    exact congrArg _ (lengthEulerChar_congr _
      ((Plus.singleFunctor D 0).mapIso ((F.rightDerivedFunctorPlusHomologyIso q).app X)))
  · rw [lengthEulerChar_singleFunctor_obj, finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_, mul_zero]
    have := ModuleCat.subsingleton_of_isZero ((G.rightDerived n).map_isZero
      (K.isZero_homology_of_isGE 0 q (not_le.1 fun h ↦ hq' ⟨q.toNat, Int.toNat_of_nonneg h⟩)))
    simp [Module.length_eq_zero]

end Comp

end CategoryTheory.Functor
