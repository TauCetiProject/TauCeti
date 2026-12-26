/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.TensorAlgebra.BaseChange
public import TauCeti.LinearAlgebra.TensorAlgebra.Functoriality

/-!
# Mixed tensors: scalar extension and the action of automorphisms

For a module `V` over a commutative semiring `R`, the *mixed tensors* of `V` are the elements of
`TensorAlgebra R (V × Module.Dual R V)`: finite sums of tensor words whose letters are vectors of
`V` or linear functionals on `V`, in any order. The general linear group of `V` acts on them
without any choice of basis, and a reductive group over a field of characteristic zero is the
common stabilizer of finitely many of them in a faithful representation (Deligne).

To state such stabilizer conditions functorially, over every commutative coefficient algebra, this
file defines two maps:

* `TauCeti.mixedTensorBaseChange A`: a mixed tensor of `V` gives a mixed tensor of `A ⊗[R] V` over
  a commutative `R`-algebra `A`, by `v ↦ 1 ⊗ v` on vectors and by `Module.Dual.baseChange A` on
  functionals;
* `LinearEquiv.mixedTensorAction g`: an automorphism `g` of a module `W` acts on the mixed tensors
  of `W` by `g` on vectors and by precomposition with `g⁻¹` on functionals. This is an action:
  `LinearEquiv.mixedTensorAction_refl` and `LinearEquiv.mixedTensorAction_trans`.

For a finite projective module `V`, the generators themselves are compatible with scalar extension:
`TauCeti.mixedTensorGeneratorsBaseChangeEquiv` identifies `A ⊗[R] (V × Vᵛ)` with
`(A ⊗[R] V) × (A ⊗[R] V)ᵛ`. Through it, `mixedTensorBaseChange A` becomes the scalar extension
`TensorAlgebra.baseChange` of tensor algebras
(`TauCeti.mixedTensorBaseChange_eq_map_baseChange`).

## References

* P. Deligne, *Hodge cycles on abelian varieties* (notes by J. S. Milne), §3, pp. 22–23,
  <https://jmilne.org/math/Documents/Deligne82.pdf>.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- **Scalar extension of mixed tensors.** The `R`-algebra map from the mixed tensors of `V` to the
mixed tensors of `A ⊗[R] V` over `A`, sending a vector `v` to `1 ⊗ v` and a functional `φ` to its
base change `Module.Dual.baseChange A φ`. -/
noncomputable def mixedTensorBaseChange :
    TensorAlgebra R (V × Module.Dual R V) →ₐ[R]
      TensorAlgebra A ((A ⊗[R] V) × Module.Dual A (A ⊗[R] V)) :=
  TensorAlgebra.lift R <|
    ((TensorAlgebra.ι A).restrictScalars R).comp
      ((TensorProduct.mk R A V 1).prodMap (Module.Dual.baseChange A))

/-- `TauCeti.mixedTensorBaseChange` on a generator: the vector is extended to `1 ⊗ v` and the
functional to its base change. -/
@[simp]
theorem mixedTensorBaseChange_ι (x : V × Module.Dual R V) :
    mixedTensorBaseChange A (TensorAlgebra.ι R x) =
      TensorAlgebra.ι A (1 ⊗ₜ[R] x.1, Module.Dual.baseChange A x.2) := by
  simp [mixedTensorBaseChange]

section FiniteProjective

variable [Module.Finite R V] [Module.Projective R V]

variable (R V) in
/-- The identification `A ⊗[R] (V × Vᵛ) ≃ (A ⊗[R] V) × (A ⊗[R] V)ᵛ` of the scalar extension of the
generators of the mixed tensors of a finite projective module `V` with the generators of the mixed
tensors of `A ⊗[R] V`. -/
noncomputable def mixedTensorGeneratorsBaseChangeEquiv :
    A ⊗[R] (V × Module.Dual R V) ≃ₗ[A] (A ⊗[R] V) × Module.Dual A (A ⊗[R] V) :=
  (TensorProduct.prodRight R A A V (Module.Dual R V)).trans
    ((LinearEquiv.refl A (A ⊗[R] V)).prodCongr Module.Dual.baseChangeEvaluationEquiv)

/-- The components of `TauCeti.mixedTensorGeneratorsBaseChangeEquiv` are the scalar extensions of
the two projections, the second one followed by the evaluation pairing
`TauCeti.Module.Dual.baseChangeEvaluation`. -/
@[simp]
theorem mixedTensorGeneratorsBaseChangeEquiv_apply (z : A ⊗[R] (V × Module.Dual R V)) :
    mixedTensorGeneratorsBaseChangeEquiv R V A z =
      ((LinearMap.fst R V (Module.Dual R V)).baseChange A z,
        Module.Dual.baseChangeEvaluation
          ((LinearMap.snd R V (Module.Dual R V)).baseChange A z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp [mixedTensorGeneratorsBaseChangeEquiv]
  | add z w hz hw => simp only [map_add, hz, hw, Prod.mk_add_mk]

/-- Scalar extension of mixed tensors is the scalar extension `TensorAlgebra.baseChange` of the
tensor algebra on `V × Vᵛ`, followed by the identification
`TauCeti.mixedTensorGeneratorsBaseChangeEquiv` of the generators. -/
theorem mixedTensorBaseChange_eq_map_baseChange (t : TensorAlgebra R (V × Module.Dual R V)) :
    mixedTensorBaseChange A t =
      TensorAlgebra.map A (mixedTensorGeneratorsBaseChangeEquiv R V A).toLinearMap
        (TensorAlgebra.baseChange R (V × Module.Dual R V) A t) := by
  have h : mixedTensorBaseChange A =
      ((TensorAlgebra.map A
        (mixedTensorGeneratorsBaseChangeEquiv R V A).toLinearMap).restrictScalars R).comp
          (TensorAlgebra.baseChange R (V × Module.Dual R V) A) :=
    TensorAlgebra.hom_ext <| LinearMap.ext fun x ↦ by
      simp [Module.Dual.baseChangeEvaluation_tmul_eq_smul]
  exact DFunLike.congr_fun h t

end FiniteProjective

end TauCeti

namespace LinearEquiv

variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]

/-- **The action of an automorphism on mixed tensors.** The automorphism `g` of `W` acts on
`TensorAlgebra A (W × Module.Dual A W)` by `g` on vectors and by `φ ↦ φ ∘ g⁻¹` on functionals,
extended multiplicatively. -/
noncomputable def mixedTensorAction (g : W ≃ₗ[A] W) :
    TensorAlgebra A (W × Module.Dual A W) →ₐ[A] TensorAlgebra A (W × Module.Dual A W) :=
  TensorAlgebra.map A (g.toLinearMap.prodMap g.symm.toLinearMap.dualMap)

/-- `LinearEquiv.mixedTensorAction` on a generator: `g` acts on the vector and the functional is
precomposed with `g⁻¹`. -/
@[simp]
theorem mixedTensorAction_ι (g : W ≃ₗ[A] W) (x : W × Module.Dual A W) :
    g.mixedTensorAction (TensorAlgebra.ι A x) =
      TensorAlgebra.ι A (g x.1, x.2 ∘ₗ g.symm.toLinearMap) := by
  simp [mixedTensorAction, LinearMap.dualMap_apply']

/-- The identity acts trivially on mixed tensors. -/
@[simp]
theorem mixedTensorAction_refl :
    (LinearEquiv.refl A W).mixedTensorAction = AlgHom.id A _ :=
  TensorAlgebra.hom_ext <| LinearMap.ext fun x ↦ by simp

/-- **The action on mixed tensors is an action.** Acting by `g` and then by `h` is acting by the
composite `g.trans h`. -/
theorem mixedTensorAction_trans (g h : W ≃ₗ[A] W) :
    (g.trans h).mixedTensorAction = h.mixedTensorAction.comp g.mixedTensorAction :=
  TensorAlgebra.hom_ext <| LinearMap.ext fun x ↦ by simp [LinearMap.comp_assoc]

end LinearEquiv
