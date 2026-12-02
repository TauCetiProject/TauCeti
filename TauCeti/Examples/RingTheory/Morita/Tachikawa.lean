/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Generator.Cogenerator
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Morita.Matrix
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Category.ModuleCat.End

/-!
# Tests: generator-cogenerators and the Morita-Tachikawa correspondence

This file checks the statements of the Morita-Tachikawa correspondence on small examples.

* For an Artin algebra `A`, `A ⊕ D A` is a generator-cogenerator of `mod A`.
* The Artin hypothesis of the description of generator-cogenerators through indecomposable
  objects (`TauCeti.isGeneratorCogenerator_iff_forall_indecomposable`) is needed. In `mod ℤ` every
  indecomposable projective object is isomorphic to `ℤ`, and there is no nonzero injective object:
  an injective object of `mod ℤ` is divisible, hence torsion-free (it is Noetherian) and free, and
  a free divisible group is zero. But `ℤ` is not a cogenerator of `mod ℤ`.
* The pairs `(k, k)` and `(k, k²)` are different classes for the correspondence, although
  `add k = add k² = mod k`: their endomorphism algebras `k` and `Mat₂(k)` have dimensions `1`
  and `4`.
* The pairs `(k, k)` and `(Mat₂(k), k²)` are the same class: the Morita equivalence
  `mod k ≌ mod Mat₂(k)` carries `k` to the simple module `k²`, whose endomorphism algebra is `k`.

## References

* B. J. Müller, *The classification of algebras by dominant dimension*, Canad. J. Math. 20
  (1968), 398–409, Theorem 2.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u

section Artin

variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {f : R ⧸ Ring.jacobson R →ₗ[R] E} {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]

/-- *isGeneratorCogenerator_regular_biprod_dual*: for an Artin algebra `A`, the module
`A ⊕ D A` is a generator-cogenerator of `mod A`. -/
example (hf : IsInjectiveEnvelope f) :
    IsGeneratorCogenerator (FGModuleCat.of A A ⊞ hf.fgModuleCatMatlisDualRegular (A := A)) :=
  hf.isGeneratorCogenerator_regular_biprod_fgModuleCatMatlisDualRegular

end Artin

section Int

/-- An injective object of `mod ℤ` is divisible: an element `x` is the image of `n` under a map
`ℤ ⟶ I` extending `1 ↦ x` along multiplication by `n`. -/
private theorem exists_lsmul_eq_of_injective_int (I : FGModuleCat.{0} ℤ) [Injective I] {n : ℤ}
    (hn : n ≠ 0) (x : I) : ∃ y : I, LinearMap.lsmul ℤ I n y = x := by
  let m : FGModuleCat.of ℤ ℤ ⟶ FGModuleCat.of ℤ ℤ := FGModuleCat.ofHom (LinearMap.lsmul ℤ ℤ n)
  have : Mono m := (ObjectProperty.ι _).mono_of_mono_map ((ModuleCat.mono_iff_injective _).2
    fun a b h ↦ mul_left_cancel₀ (M₀ := ℤ) hn h)
  let g : FGModuleCat.of ℤ ℤ ⟶ I := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℤ I x)
  refine ⟨(Injective.factorThru g m).hom.hom 1, ?_⟩
  rw [LinearMap.lsmul_apply, ← LinearMap.map_smul]
  exact congr(($(Injective.comp_factorThru g m)).hom.hom 1).trans
    (LinearMap.toSpanSingleton_apply_one ℤ I x)

/-- **`mod ℤ` has no nonzero injective object.** Multiplication by a nonzero integer is
surjective on an injective object `I`, hence injective as `I` is Noetherian, so `I` is torsion-free
and therefore free. A basis vector would be twice an element, so its coordinate would be even. -/
theorem FGModuleCat.subsingleton_of_injective_int (I : FGModuleCat.{0} ℤ) [Injective I] :
    Subsingleton I := by
  have hinj (n : ℤ) (hn : n ≠ 0) : Function.Injective (LinearMap.lsmul ℤ I n) :=
    IsNoetherian.injective_of_surjective_endomorphism _ (exists_lsmul_eq_of_injective_int I hn)
  have : Module.IsTorsionFree ℤ I := ⟨fun r hr _ _ h ↦ hinj r hr.ne_zero h⟩
  let b := Module.Free.chooseBasis ℤ I
  have : IsEmpty (Module.Free.ChooseBasisIndex ℤ I) := ⟨fun i ↦ by
    obtain ⟨y, hy⟩ := exists_lsmul_eq_of_injective_int I two_ne_zero (b i)
    have h := congrArg (b.coord i) hy
    rw [LinearMap.lsmul_apply, LinearMap.map_smul, Module.Basis.coord_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul] at h
    omega⟩
  exact b.repr.toEquiv.subsingleton

/-- **An indecomposable projective object of `mod ℤ` is a direct summand of `ℤ`.** It is a finitely
generated torsion-free group, hence free, and a basis vector spans a direct summand isomorphic to
`ℤ`, which is everything by indecomposability. -/
theorem FGModuleCat.nonempty_retract_int_of_projective (P : FGModuleCat.{0} ℤ) [Projective P]
    (hP : Indecomposable P) : Nonempty (Retract P (FGModuleCat.of ℤ ℤ)) := by
  have := FGModuleCat.moduleProjective_of_projective P
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective ℤ P›
  have := Function.Injective.moduleIsTorsionFree s
    (Function.LeftInverse.injective (g := Finsupp.linearCombination ℤ id) (LinearMap.congr_fun hs))
    (LinearMap.map_smul s)
  let b := Module.Free.chooseBasis ℤ P
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ P) := by
    by_contra h
    have : IsEmpty (Module.Free.ChooseBasisIndex ℤ P) := not_nonempty_iff.1 h
    exact hP.1 (FGModuleCat.isZero_iff_subsingleton.2 b.repr.toEquiv.subsingleton)
  let j : FGModuleCat.of ℤ ℤ ⟶ P := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℤ P (b i))
  let ρ : P ⟶ FGModuleCat.of ℤ ℤ := FGModuleCat.ofHom (b.coord i)
  have hjρ : j ≫ ρ = 𝟙 _ := FGModuleCat.hom_ext (LinearMap.ext fun n ↦ by
    change b.coord i (LinearMap.toSpanSingleton ℤ P (b i) n) = n
    rw [LinearMap.toSpanSingleton_apply, LinearMap.map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one])
  have : IsIso (j ≫ ρ) := hjρ ▸ inferInstance
  have := isIso_of_isIso_comp
    (fun (h : 𝟙 (FGModuleCat.of ℤ ℤ) = 0) ↦ one_ne_zero congr(($h).hom.hom (1 : ℤ)))
    (fun _ he ↦ idempotent_eq_zero_or_id_of_indecomposable hP he) j ρ this
  exact ⟨Retract.ofIso (asIso j).symm⟩

/-- *isGeneratorCogenerator_iff_forall_indecomposable_int*: the Artin hypothesis of
`TauCeti.isGeneratorCogenerator_iff_forall_indecomposable` is needed. Every indecomposable
projective and every indecomposable injective object of `mod ℤ` is a direct summand of `ℤ` (there
is no nonzero injective object), but `ℤ` is not a generator-cogenerator of `mod ℤ`. -/
example : (∀ P : FGModuleCat.{0} ℤ, Projective P → Indecomposable P.obj →
      Nonempty (Retract P (FGModuleCat.of ℤ ℤ))) ∧
    (∀ I : FGModuleCat.{0} ℤ, Injective I → Indecomposable I.obj →
      Nonempty (Retract I (FGModuleCat.of ℤ ℤ))) ∧
    ¬ IsGeneratorCogenerator (FGModuleCat.of ℤ ℤ) := by
  refine ⟨fun P _ hP ↦ FGModuleCat.nonempty_retract_int_of_projective P
    ((FGModuleCat.indecomposable_obj_iff P).1 hP), fun I _ hI ↦ ?_,
    fun h ↦ FGModuleCat.not_isCoseparator_int h.isCoseparator⟩
  have := FGModuleCat.subsingleton_of_injective_int I
  exact absurd (FGModuleCat.isZero_iff_subsingleton.2 this)
    ((FGModuleCat.indecomposable_obj_iff I).1 hI).1

end Int

section Field

variable (k : Type u) [Field k]

/-- *finrank_end_field_ne_finrank_end_sq*: the pairs `(k, k)` and `(k, k²)` are different classes
of the Morita-Tachikawa correspondence: their endomorphism algebras `k` and `Mat₂(k)` have
dimensions `1` and `4`, so they are not isomorphic. -/
example : Module.finrank k (Module.End k k) = 1 ∧
    Module.finrank k (Module.End k (Fin 2 → k)) = 4 ∧
    IsEmpty (Module.End k k ≃ₐ[k] Module.End k (Fin 2 → k)) := by
  have h₁ : Module.finrank k (Module.End k k) = 1 := by simp
  have h₄ : Module.finrank k (Module.End k (Fin 2 → k)) = 4 := by simp [Module.finrank_linearMap]
  exact ⟨h₁, h₄, ⟨fun e ↦ by simpa [h₁, h₄] using e.toLinearEquiv.finrank_eq⟩⟩

open Matrix.Module in
open scoped ModuleCat.Algebra in
/-- *matrixEquivalence_obj_field*: the pairs `(k, k)` and `(Mat₂(k), k²)` are the same class of
the Morita-Tachikawa correspondence. The Morita equivalence `mod k ≌ mod Mat₂(k)` carries `k` to
the column module `k²`, and the endomorphism algebra of `k²` over `Mat₂(k)` is `k`. -/
example : (moritaEquivalenceMatrix k k (0 : Fin 2)).eqv.functor.obj (ModuleCat.of k k) =
      ModuleCat.of (Matrix (Fin 2) (Fin 2) k) (Fin 2 → k) ∧
    Nonempty (Module.End (Matrix (Fin 2) (Fin 2) k) (Fin 2 → k) ≃+* k) := by
  let e := moritaEquivalenceMatrix k k (0 : Fin 2)
  have := e.linear
  refine ⟨rfl, ⟨?_⟩⟩
  exact (((e.eqv.fullyFaithfulFunctor.moduleEndAlgEquiv k (ModuleCat.of k k)).symm.trans
    (AlgEquiv.moduleEndSelf (R := k) (A := k)).symm).trans
      (AlgEquiv.toOpposite k k).symm).toRingEquiv

end Field

end TauCeti
