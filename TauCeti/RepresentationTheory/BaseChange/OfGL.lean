/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RepresentationTheory.BaseChange.DefinedOver
public import TauCeti.RepresentationTheory.BaseChange.Invariants
public import TauCeti.RepresentationTheory.BaseChange.Noetherian
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Scalar extension of a matrix representation

A homomorphism `ρ : G →* GL_n(R)` gives the representation `Representation.ofGL ρ` of `G` on
`R^n`. For a commutative `R`-algebra `A` there are two ways to obtain a representation over `A`:
extend the scalars of `Representation.ofGL ρ` to `A ⊗_R R^n` (`Representation.baseChange`), or map
the entries of the matrices `ρ g` to `A` and take the representation on `A^n`. The identification
`A ⊗_R R^n ≃ A^n` of `TensorProduct.piScalarRight` intertwines the two, so the general base-change
results for representations, such as the comparison of invariants, apply to matrix representations
with their entries mapped along `algebraMap R A`.

For representations `ρ` and `σ` on modules with bases, the scalar extensions to `A` are equivalent
exactly when an invertible matrix over `A` intertwines the matrices of `ρ` and `σ`.

## Main definitions

* `Representation.baseChangeOfGLEquiv`: the equivalence between the scalar extension of
  `Representation.ofGL ρ` and `Representation.ofGL` of `ρ` with its entries mapped to `A`.
* `Representation.ofGLInvariantsBaseChangeMap`: the comparison map from the scalar extension of the
  invariants of `Representation.ofGL ρ` to the invariants of `ρ` with its entries mapped to `A`.

## Main results

* `Representation.nonempty_equiv_baseChange_iff_exists_matrix`: in bases, an equivalence after
  scalar extension is an invertible matrix which intertwines the matrices of the representations.
  The case without scalar extension is `Representation.nonempty_equiv_iff_exists_matrix`.
* `Representation.isDefinedOver_ofGL_iff`: for a commutative algebra `L` over a field `k`, the
  representation of a homomorphism `ρ : G →* GL_n(L)` is defined over `k` exactly when `ρ` is
  conjugate to a homomorphism to `GL_n(k)`.
* `Representation.ofGLInvariantsBaseChangeMap_injective`,
  `Representation.ofGLInvariantsBaseChangeMap_bijective_of_isNoetherianRing`,
  `Representation.ofGLInvariantsBaseChangeMap_bijective_of_free`: the comparison map is injective
  for flat coefficient extensions, and bijective for flat extensions of a Noetherian ring and for
  free extensions, whatever the group. Without flatness it need not be surjective: for `R = ℤ`,
  `n = 1` and a generator acting by `-1` the invariants vanish, while after reduction modulo `2`
  they are everything.
-/

public section

open Matrix TensorProduct

namespace Representation

/-- In bases of `V` and `W`, an equivalence over `A` is an invertible matrix `P` over `A` with
`P ρ(g) = σ(g) P` for the matrices of the representations over `K`. -/
theorem nonempty_equiv_baseChange_iff_exists_matrix {K G V W ι : Type*} [CommSemiring K] [Monoid G]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (c : Module.Basis ι K W) (A : Type*) [CommSemiring A] [Algebra K A]
    (ρ : Representation K G V) (σ : Representation K G W) :
    Nonempty ((baseChange A ρ).Equiv (baseChange A σ)) ↔ ∃ P : GL ι A, ∀ g,
      P.val * (LinearMap.toMatrix b b (ρ g)).map (algebraMap K A) =
        (LinearMap.toMatrix c c (σ g)).map (algebraMap K A) * P.val := by
  simp only [nonempty_equiv_iff_exists_matrix (Algebra.TensorProduct.basis A b)
    (Algebra.TensorProduct.basis A c), baseChange_apply, LinearMap.toMatrix_baseChange]

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : Type*} [Fintype n]
  [DecidableEq n]

section Monoid

variable {G : Type*} [Monoid G]

/-- **Scalar extension of a matrix representation maps its entries.** For `ρ : G →* GL_n(R)`, the
identification `A ⊗_R R^n ≃ A^n` (`TensorProduct.piScalarRight`) is an equivalence between the
scalar extension of `Representation.ofGL ρ` and the representation of `ρ` with its entries mapped
to `A`. -/
noncomputable def baseChangeOfGLEquiv (ρ : G →* GL n R) :
    (baseChange A (ofGL ρ)).Equiv (ofGL ((GeneralLinearGroup.map (algebraMap R A)).comp ρ)) :=
  .mk (piScalarRight R A A n) fun g ↦ by
    refine LinearMap.ext fun x ↦ ?_
    induction x with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a v =>
      funext i
      simp [mulVec, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_comm, mul_left_comm]

/-- The identification `A ⊗_R R^n ≃ A^n` sends `a ⊗ v` to the vector with entries `v i • a`. -/
@[simp]
theorem baseChangeOfGLEquiv_tmul (ρ : G →* GL n R) (a : A) (v : n → R) :
    baseChangeOfGLEquiv ρ (a ⊗ₜ v) = fun i ↦ v i • a := by
  simp [baseChangeOfGLEquiv]

end Monoid

/-- **Rationality of a matrix representation.** For a commutative algebra `L` over a field `k` and a
homomorphism `ρ : G →* GL_n(L)` from a monoid, the representation on `L ^ n` is defined over `k`
exactly when `ρ` is conjugate to a homomorphism with values in `GL_n(k)`. -/
theorem isDefinedOver_ofGL_iff {k L G n : Type*} [Field k] [CommRing L] [Algebra k L] [Monoid G]
    [Fintype n] [DecidableEq n] {ρ : G →* GL n L} :
    (ofGL ρ).IsDefinedOver k ↔ ∃ (ρ₀ : G →* GL n k) (P : GL n L),
      ∀ g, P * (ρ₀ g).map (algebraMap k L) * P⁻¹ = ρ g := by
  refine ⟨fun h ↦ ?_, fun ⟨ρ₀, P, hP⟩ ↦ isDefinedOver_of_equiv (ofGL ρ₀) <|
    (baseChangeOfGLEquiv ρ₀).trans (P.ofGLIntertwiner fun g ↦ by simp [← hP])⟩
  rcases subsingleton_or_nontrivial L with _ | _
  · exact ⟨1, 1, fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨W, hW⟩ := isDefinedOver_iff.1 h
  let ε := W.baseChangeEquivOfIsBaseChange hW
  have : Module.Finite k W.toSubmodule := .of_isBaseChange_of_faithfullyFlat hW
  have hn : Module.finrank k W.toSubmodule = Fintype.card n := by
    simpa using ε.toLinearEquiv.finrank_eq
  -- The matrices of the `k`-form `W` in a basis.
  let b := (Module.finBasisOfFinrankEq k W.toSubmodule hn).reindex (Fintype.equivFin n).symm
  -- The operators of `W` are invertible, because those of `L ⊗ W` are.
  have hu (g : G) : IsUnit (W.toRepresentation g) := by
    have hg : IsUnit (ofGL ρ g) := by simp
    refine (LinearMap.isUnit_baseChange_iff k W.toSubmodule (A := L)).1 ?_
    rw [← baseChange_apply, ← ε.symm.conj_apply_self, LinearEquiv.conj_apply,
      LinearMap.comp_assoc, ← LinearEquiv.conjAlgEquiv_apply (R := L)]
    exact hg.map _
  let ρ₀ := IsUnit.liftRight ((LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp
    W.toRepresentation) fun g ↦ (hu g).map (LinearMap.toMatrixAlgEquiv b)
  let e : W.toRepresentation.Equiv (ofGL ρ₀) := .mk b.equivFun fun g ↦ b.ext fun i ↦ by
    ext j
    simp [ρ₀, Finsupp.coe_single, IsUnit.coe_liftRight, LinearMap.toMatrixAlgEquiv_apply]
  exact ⟨ρ₀, (((ε.symm.trans (e.baseChange L)).trans (baseChangeOfGLEquiv ρ₀)).exists_conj_ofGL).imp
    fun _ h g ↦ (h g).symm⟩

section Invariants

variable {G : Type*} [Group G] (A)

/-- The **coefficient-change comparison map** of the invariants of a matrix representation: for
`ρ : G →* GL_n(R)` and an `R`-algebra `A`, the `A`-linear map from the scalar extension
`A ⊗_R (R^n)^G` of the invariants of `Representation.ofGL ρ` to the invariants of `ρ` with its
entries mapped to `A`, sending `a ⊗ v` to the vector with entries `v i • a`
(`Representation.coe_ofGLInvariantsBaseChangeMap_tmul`). It is
`Representation.invariantsBaseChangeMap` read through `Representation.baseChangeOfGLEquiv`. -/
noncomputable def ofGLInvariantsBaseChangeMap (ρ : G →* GL n R) :
    A ⊗[R] (ofGL ρ).invariants →ₗ[A]
      (ofGL ((GeneralLinearGroup.map (algebraMap R A)).comp ρ)).invariants :=
  (baseChangeOfGLEquiv ρ).invariantsLinearEquiv.toLinearMap ∘ₗ (ofGL ρ).invariantsBaseChangeMap

/-- The comparison map sends `a ⊗ v` to the vector with entries `v i • a`. -/
@[simp]
theorem coe_ofGLInvariantsBaseChangeMap_tmul (ρ : G →* GL n R) (a : A) (v : (ofGL ρ).invariants) :
    (ofGLInvariantsBaseChangeMap A ρ (a ⊗ₜ v) : n → A) = fun i ↦ (v : n → R) i • a := by
  simp [ofGLInvariantsBaseChangeMap]

/-- The comparison map is bijective exactly when `Representation.invariantsBaseChangeMap` is. -/
private theorem ofGLInvariantsBaseChangeMap_bijective_iff (ρ : G →* GL n R) :
    Function.Bijective (ofGLInvariantsBaseChangeMap A ρ) ↔
      Function.Bijective ((ofGL ρ).invariantsBaseChangeMap (A := A)) := by
  simp only [ofGLInvariantsBaseChangeMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.bijective _).of_comp_iff' _

/-- **The comparison map is injective for flat coefficients.** -/
theorem ofGLInvariantsBaseChangeMap_injective [Module.Flat R A] (ρ : G →* GL n R) :
    Function.Injective (ofGLInvariantsBaseChangeMap A ρ) := by
  simp only [ofGLInvariantsBaseChangeMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp (invariantsBaseChangeMap_injective _)

/-- **Invariants of a matrix representation commute with flat extension of a Noetherian
coefficient ring**, whatever the group (`Representation.exists_finset_mem_invariants_iff`). -/
theorem ofGLInvariantsBaseChangeMap_bijective_of_isNoetherianRing [IsNoetherianRing R]
    [Module.Flat R A] (ρ : G →* GL n R) : Function.Bijective (ofGLInvariantsBaseChangeMap A ρ) :=
  (ofGLInvariantsBaseChangeMap_bijective_iff A ρ).2
    (invariantsBaseChangeMap_bijective_of_isNoetherian _)

/-- **Invariants of a matrix representation commute with free coefficient extension**, with no
finiteness hypothesis on `R` or on the group. -/
theorem ofGLInvariantsBaseChangeMap_bijective_of_free [Module.Free R A] (ρ : G →* GL n R) :
    Function.Bijective (ofGLInvariantsBaseChangeMap A ρ) :=
  (ofGLInvariantsBaseChangeMap_bijective_iff A ρ).2 (invariantsBaseChangeMap_bijective_of_free _)

end Invariants

end Representation
