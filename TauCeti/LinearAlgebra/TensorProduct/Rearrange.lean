/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Rearranging iterated tensor products over several semirings

Let `R → S` be a surjective map of commutative semirings, `L` an `R`-module and `M`, `A` two
`S`-modules. Tensor products of `S`-modules over `R` and over `S` agree, so
`(L ⊗[R] M) ⊗[R] A = A ⊗[S] ((S ⊗[R] L) ⊗[S] M)`.

* `TensorProduct.rearrangeOfSurjective`: this isomorphism of `R`-modules.
* `TensorProduct.rearrangeOfSurjective_tmul`: it sends `(l ⊗ m) ⊗ a` to `a ⊗ ((1 ⊗ l) ⊗ m)`, and
  `TensorProduct.rearrangeOfSurjective_symm_tmul`: its inverse sends `a ⊗ ((1 ⊗ l) ⊗ m)` to
  `(l ⊗ m) ⊗ a`.

Let `A` and `B` be commutative `R`-algebras and `C` a possibly noncommutative algebra over both. The
extensions of scalars of an `R`-module `M` to `C` through `A` and through `B` agree.

* `TensorProduct.AlgebraTensorModule.baseChangeBaseChangeComm`: the isomorphism
  `C ⊗[A] (A ⊗[R] M) ≃ C ⊗[B] (B ⊗[R] M)` of `C`-modules.
* `TensorProduct.AlgebraTensorModule.baseChangeBaseChangeComm_tmul`: it sends `c ⊗ (a ⊗ m)` to
  `(a • c) ⊗ (1 ⊗ m)`, and `TensorProduct.AlgebraTensorModule.baseChangeBaseChangeComm_symm`: its
  inverse is the same isomorphism with `A` and `B` exchanged.

If `C` is commutative, isomorphisms between extensions of scalars extend to `C` in the same way.

* `LinearEquiv.baseChangeBaseChangeComm`: an isomorphism `B ⊗ M ≃ B ⊗ N`, extended to `C`, as an
  isomorphism `C ⊗[A] (A ⊗[R] M) ≃ C ⊗[A] (A ⊗[R] N)`.
* `LinearEquiv.baseChangeBaseChangeComm_comp_mem_span`: if composition with an isomorphism over `B`
  maps a space of linear maps into the span of another one, the same holds for this extension.

If the `B`-module `N` is the extension of scalars of `M`, by a map `f : M → N`, its extension of
scalars to a commutative `C` is that of `M` through `A`.

* `IsBaseChange.baseChangeBaseChangeEquiv`: the isomorphism `C ⊗[A] (A ⊗[R] M) ≃ C ⊗[B] N`, which
  sends `c ⊗ (a ⊗ m)` to `(a • c) ⊗ f m` (`IsBaseChange.baseChangeBaseChangeEquiv_tmul`).
* `IsBaseChange.baseChangeBaseChangeEquiv_baseChange`: it is natural in `f`.

The associator can be linear over an algebra acting on the first factor.

* `TensorProduct.AlgebraTensorModule.assoc_apply`: as a function, it is the usual associator.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  (hs : Function.Surjective (algebraMap R S))
  (L M A : Type*) [AddCommMonoid L] [Module R L]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid A] [Module R A] [Module S A] [IsScalarTower R S A]

/-- For a surjection `R → S`, an `R`-module `L` and `S`-modules `M` and `A`, the isomorphism
`(L ⊗[R] M) ⊗[R] A ≃ A ⊗[S] ((S ⊗[R] L) ⊗[S] M)` that sends `(l ⊗ m) ⊗ a` to
`a ⊗ ((1 ⊗ l) ⊗ m)`. -/
noncomputable def rearrangeOfSurjective :
    (L ⊗[R] M) ⊗[R] A ≃ₗ[R] A ⊗[S] ((S ⊗[R] L) ⊗[S] M) :=
  have : CompatibleSMul R S (S ⊗[R] L) M := .of_algebraMap_surjective _ _ hs
  TensorProduct.comm _ _ _ ≪≫ₗ
    ((AlgebraTensorModule.cancelBaseChange R S S A (L ⊗[R] M)).symm.restrictScalars R) ≪≫ₗ
    (AlgebraTensorModule.congr (LinearEquiv.refl S A)
      ((AlgebraTensorModule.assoc R R S S L M).symm ≪≫ₗ
        (equivOfCompatibleSMul R S S (S ⊗[R] L) M).symm)).restrictScalars R

/-- `rearrangeOfSurjective` sends `(l ⊗ m) ⊗ a` to `a ⊗ ((1 ⊗ l) ⊗ m)`. -/
@[simp]
theorem rearrangeOfSurjective_tmul (l : L) (m : M) (a : A) :
    rearrangeOfSurjective hs L M A ((l ⊗ₜ m) ⊗ₜ a) = a ⊗ₜ[S] ((1 ⊗ₜ[R] l) ⊗ₜ[S] m) :=
  -- Every factor of the composite is given on pure tensors by its defining formula.
  (rfl)

/-- The inverse of `rearrangeOfSurjective` sends `a ⊗ ((1 ⊗ l) ⊗ m)` to `(l ⊗ m) ⊗ a`. -/
@[simp]
theorem rearrangeOfSurjective_symm_tmul (l : L) (m : M) (a : A) :
    (rearrangeOfSurjective hs L M A).symm (a ⊗ₜ[S] ((1 ⊗ₜ[R] l) ⊗ₜ[S] m)) = (l ⊗ₜ m) ⊗ₜ a :=
  (LinearEquiv.symm_apply_eq _).2 (rearrangeOfSurjective_tmul hs L M A l m a).symm

namespace AlgebraTensorModule

/-- The associator which is linear over an algebra `B` acting on the first factor is, as a function,
the usual associator. The case `B = R` is Mathlib's
`TensorProduct.AlgebraTensorModule.assoc_eq`. -/
theorem assoc_apply {R B M P Q : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] (x : (M ⊗[R] P) ⊗[R] Q) :
    AlgebraTensorModule.assoc R R B M P Q x = TensorProduct.assoc R M P Q x := by
  induction x with
  | tmul x q =>
    induction x with
    | tmul m p => simp
    | add x y hx hy => rw [add_tmul, map_add, map_add, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (R A B C M : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B] [Semiring C] [Algebra R C] [Algebra A C] [IsScalarTower R A C] [Algebra B C]
  [IsScalarTower R B C] [AddCommMonoid M] [Module R M]

/-- The extensions of scalars of an `R`-module `M` to `C` through the `R`-algebras `A` and `B`
agree. -/
noncomputable def baseChangeBaseChangeComm : C ⊗[A] (A ⊗[R] M) ≃ₗ[C] C ⊗[B] (B ⊗[R] M) :=
  cancelBaseChange R A C C M ≪≫ₗ (cancelBaseChange R B C C M).symm

variable {R A B C M}

/-- `baseChangeBaseChangeComm` sends `c ⊗ (a ⊗ m)` to `(a • c) ⊗ (1 ⊗ m)`. -/
@[simp]
theorem baseChangeBaseChangeComm_tmul (c : C) (a : A) (m : M) :
    baseChangeBaseChangeComm R A B C M (c ⊗ₜ[A] (a ⊗ₜ[R] m)) = (a • c) ⊗ₜ[B] (1 ⊗ₜ[R] m) := by
  simp [baseChangeBaseChangeComm]

/-- The inverse of `baseChangeBaseChangeComm` is the same isomorphism with `A` and `B`
exchanged. -/
@[simp]
theorem baseChangeBaseChangeComm_symm :
    (baseChangeBaseChangeComm R A B C M).symm = baseChangeBaseChangeComm R B A C M :=
  LinearEquiv.ext fun x ↦ by simp [baseChangeBaseChangeComm]

end AlgebraTensorModule

end TensorProduct

namespace LinearEquiv

open TensorProduct

variable {R B M N : Type*} (A C : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
  [Algebra B C] [IsScalarTower R B C] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The extension to `C` of a `B`-linear isomorphism `φ : B ⊗ M ≃ B ⊗ N`, as an isomorphism between
the extensions of scalars of `A ⊗ M` and `A ⊗ N`. -/
noncomputable def baseChangeBaseChangeComm (φ : B ⊗[R] M ≃ₗ[B] B ⊗[R] N) :
    C ⊗[A] (A ⊗[R] M) ≃ₗ[C] C ⊗[A] (A ⊗[R] N) :=
  AlgebraTensorModule.baseChangeBaseChangeComm R A B C M ≪≫ₗ φ.baseChange B C _ _ ≪≫ₗ
    AlgebraTensorModule.baseChangeBaseChangeComm R B A C N

/-- The extension of `φ` sends `c ⊗ (a ⊗ m)` to the element of `C ⊗[A] (A ⊗[R] N)` which corresponds
to `(a • c) ⊗ φ (1 ⊗ m)`. -/
@[simp]
theorem baseChangeBaseChangeComm_tmul (φ : B ⊗[R] M ≃ₗ[B] B ⊗[R] N) (c : C) (a : A) (m : M) :
    φ.baseChangeBaseChangeComm A C (c ⊗ₜ[A] (a ⊗ₜ[R] m)) =
      AlgebraTensorModule.baseChangeBaseChangeComm R B A C N ((a • c) ⊗ₜ[B] φ (1 ⊗ₜ[R] m)) := by
  simp [baseChangeBaseChangeComm]

/-- The inverse of the extension of `φ` is the extension of the inverse of `φ`. -/
@[simp]
theorem baseChangeBaseChangeComm_symm (φ : B ⊗[R] M ≃ₗ[B] B ⊗[R] N) :
    (φ.baseChangeBaseChangeComm A C).symm = φ.symm.baseChangeBaseChangeComm A C := by
  refine LinearEquiv.ext fun x ↦ ?_
  simp only [baseChangeBaseChangeComm, trans_symm,
    AlgebraTensorModule.baseChangeBaseChangeComm_symm, baseChange_symm, trans_apply]

/-- Let `U` and `U'` be spaces of linear maps from `P` to `M` and to `N`. If composition with
`φ : B ⊗ M ≃ B ⊗ N` maps the extensions of scalars of the maps in `U` into the span over `B` of
those of the maps in `U'`, then composition with the extension of `φ` to `C` maps the extensions of
scalars of the maps in the span of `U` over `A` into the span over `C` of those of the maps in the
span of `U'` over `A`. -/
theorem baseChangeBaseChangeComm_comp_mem_span {P : Type*} [AddCommMonoid P] [Module R P]
    {U : Set (P →ₗ[R] M)} {U' : Set (P →ₗ[R] N)} (φ : B ⊗[R] M ≃ₗ[B] B ⊗[R] N)
    (h : ∀ u ∈ U, φ.toLinearMap ∘ₗ u.baseChange B ∈
      Submodule.span B (LinearMap.baseChangeHom R B P N '' U'))
    {u : A ⊗[R] P →ₗ[A] A ⊗[R] M}
    (hu : u ∈ Submodule.span A (LinearMap.baseChangeHom R A P M '' U)) :
    (φ.baseChangeBaseChangeComm A C).toLinearMap ∘ₗ u.baseChange C ∈
      Submodule.span C (LinearMap.baseChangeHom A C (A ⊗[R] P) (A ⊗[R] N) ''
        Submodule.span A (LinearMap.baseChangeHom R A P N '' U')) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨u, hu, rfl⟩ := hu
    have key : (φ.baseChangeBaseChangeComm A C).toLinearMap ∘ₗ (u.baseChange A).baseChange C =
        (AlgebraTensorModule.baseChangeBaseChangeComm R B A C N).toLinearMap ∘ₗ
          (φ.toLinearMap ∘ₗ u.baseChange B).baseChange C ∘ₗ
            (AlgebraTensorModule.baseChangeBaseChangeComm R A B C P).toLinearMap := by
      ext x
      simp
    rw [LinearMap.baseChangeHom_apply, key]
    generalize φ.toLinearMap ∘ₗ u.baseChange B = x, h u hu = hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      refine Submodule.subset_span ⟨_, Submodule.subset_span ⟨u, hu, rfl⟩, ?_⟩
      ext w
      simp
    | zero => simp
    | add x y _ _ hx hy =>
      rw [LinearMap.baseChange_add, LinearMap.add_comp, LinearMap.comp_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [LinearMap.baseChange_smul, ← algebraMap_smul C c, LinearMap.smul_comp,
        LinearMap.comp_smul]
      exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.baseChange_add, LinearMap.comp_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [LinearMap.baseChange_smul, LinearMap.comp_smul, ← algebraMap_smul C c]
    exact Submodule.smul_mem _ _ hx

end LinearEquiv

namespace IsBaseChange

open TensorProduct

variable {R B M N : Type*} (A C : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
  [Algebra B C] [IsScalarTower R B C] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [Module B N] [IsScalarTower R B N] {f : M →ₗ[R] N}

/-- **Extending scalars through another ring.** If `f : M → N` exhibits the `B`-module `N` as the
extension of scalars of the `R`-module `M`, and `C` is an algebra over `A` and `B`, the extension of
scalars of `A ⊗ M` to `C` is that of `N`. No map between `A` and `B` is needed. -/
noncomputable def baseChangeBaseChangeEquiv (hf : IsBaseChange B f) :
    C ⊗[A] (A ⊗[R] M) ≃ₗ[C] C ⊗[B] N :=
  AlgebraTensorModule.baseChangeBaseChangeComm R A B C M ≪≫ₗ hf.equiv.baseChange B C _ _

variable {A C}

/-- `baseChangeBaseChangeEquiv` sends `c ⊗ (a ⊗ m)` to `(a • c) ⊗ f m`. -/
@[simp]
theorem baseChangeBaseChangeEquiv_tmul (hf : IsBaseChange B f) (c : C) (a : A) (m : M) :
    hf.baseChangeBaseChangeEquiv A C (c ⊗ₜ (a ⊗ₜ m)) = (a • c) ⊗ₜ f m := by
  simp [baseChangeBaseChangeEquiv, equiv_tmul]

/-- The inverse of `baseChangeBaseChangeEquiv` sends `c ⊗ f m` to `c ⊗ (1 ⊗ m)`. -/
@[simp]
theorem baseChangeBaseChangeEquiv_symm_tmul (hf : IsBaseChange B f) (c : C) (m : M) :
    (hf.baseChangeBaseChangeEquiv A C).symm (c ⊗ₜ f m) = c ⊗ₜ (1 ⊗ₜ m) := by
  rw [LinearEquiv.symm_apply_eq, baseChangeBaseChangeEquiv_tmul, one_smul]

/-- **Naturality.** If the `R`-linear map `φ` and the `B`-linear map `g` are compatible with the
base change maps `f` and `f'`, the isomorphisms `baseChangeBaseChangeEquiv` carry the extension of
`φ` to that of `g`. -/
theorem baseChangeBaseChangeEquiv_baseChange {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N'] {f' : M' →ₗ[R] N'}
    (hf : IsBaseChange B f) (hf' : IsBaseChange B f') (φ : M →ₗ[R] M') (g : N →ₗ[B] N')
    (h : ∀ m, f' (φ m) = g (f m)) (x : C ⊗[A] (A ⊗[R] M)) :
    hf'.baseChangeBaseChangeEquiv A C ((φ.baseChange A).baseChange C x) =
      g.baseChange C (hf.baseChangeBaseChangeEquiv A C x) := by
  suffices (hf'.baseChangeBaseChangeEquiv A C).toLinearMap ∘ₗ (φ.baseChange A).baseChange C =
      g.baseChange C ∘ₗ (hf.baseChangeBaseChangeEquiv A C).toLinearMap from
    LinearMap.congr_fun this x
  ext m
  simp [h]

end IsBaseChange
