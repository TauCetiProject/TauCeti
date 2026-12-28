/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Base change of the centralizer of a set of endomorphisms

Let `V` be a module over a commutative ring `F`, let `S` be a set of endomorphisms of `V`, and let
`Z` be the centralizer of `S` in `Module.End F V`. Let `R` be a commutative `F`-algebra that is free
as an `F`-module, and let `Z_R` be the centralizer in `Module.End R (R ⊗[F] V)` of the base changes
of the elements of `S`. This file proves that `r ⊗ f ↦ r • (1 ⊗ f)` is an isomorphism
`R ⊗[F] Z ≃ₐ[R] Z_R` if `V` is finitely generated over `S`: there is a finite subset of `V` that
lies in no proper `S`-stable submodule. The module `V` need not be finite over `F`. For example, `V`
can be a finite-dimensional vector space over an infinite field extension of `F`, if `S` contains
the scalars of this extension.

The free monoid on `S` acts on `V`, and `Z` is the algebra of the endomorphisms of this
representation. So the result is a case of `Representation.intertwiningMapBaseChangeEquivOfFree`.

## Main definitions

* `Subalgebra.centralizerBaseChange`: the algebra homomorphism `R ⊗[F] Z →ₐ[R] Z_R`.
* `Subalgebra.centralizerBaseChangeEquiv`: it is an isomorphism if `R` is free over `F` and `V` is
  finitely generated over `S`.
-/

public section

open TensorProduct

open scoped MonoidAlgebra

namespace Subalgebra

variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V] (R : Type*) [CommRing R]
  [Algebra F R] (S : Set (Module.End F V))

/-- The homomorphism `r ⊗ f ↦ r • (1 ⊗ f)` from the base change of the centralizer of `S` to the
centralizer of the base change of `S`. -/
noncomputable def centralizerBaseChange :
    R ⊗[F] centralizer F S →ₐ[R] centralizer R (LinearMap.baseChange R '' S) :=
  ((LinearMap.tensorProductEnd F R V).comp
    (Algebra.TensorProduct.map (.id R R) (centralizer F S).val)).codRestrict _ fun t ↦ by
      rw [mem_centralizer_iff]
      rintro _ ⟨a, ha, rfl⟩
      induction t with
      | tmul r f =>
        have h := (mem_centralizer_iff F).1 f.property a ha
        simp [← LinearMap.baseChange_mul, h]
      | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]

variable {R S}

@[simp]
theorem coe_centralizerBaseChange_tmul (r : R) (f : centralizer F S) :
    (centralizerBaseChange R S (r ⊗ₜ f) : Module.End R (R ⊗[F] V)) =
      r • (f : Module.End F V).baseChange R := by
  simp [centralizerBaseChange]

variable [Module.Free F R]

private theorem centralizerBaseChange_bijective {s : Set V} (hs : s.Finite)
    (h : ∀ P : Submodule F V, s ⊆ P → (∀ a ∈ S, ∀ x ∈ P, a x ∈ P) → P = ⊤) :
    Function.Bijective (centralizerBaseChange R S) := by
  let ρ : Representation F (FreeMonoid S) V := FreeMonoid.lift (↑)
  have : Module.Finite F[FreeMonoid S] ρ.asModule :=
    Representation.finite_asModule_lift _ hs fun P hP hS ↦ h P hP fun a ha ↦ hS ⟨a, ha⟩
  have h₁ : Set.range (fun a : S ↦ ρ (.of a)) = S := by simp [ρ]
  have h₂ : Set.range (fun a : S ↦ ρ.baseChange R (.of a)) = LinearMap.baseChange R '' S := by
    ext
    simp [ρ]
  let e₁ := ρ.intertwiningMapEquivCentralizer.trans
    (equivOfEq _ _ (ρ.centralizer_range_asAlgebraHom.trans (congrArg (centralizer F) h₁)))
  let e₂ := (ρ.baseChange R).intertwiningMapEquivCentralizer.trans
    (equivOfEq _ _
      ((ρ.baseChange R).centralizer_range_asAlgebraHom.trans (congrArg (centralizer R) h₂)))
  let e := (e₁.symm.toLinearEquiv.baseChange F R _ _).trans
    ((ρ.intertwiningMapBaseChangeEquivOfFree ρ).trans e₂.toLinearEquiv)
  have he : (centralizerBaseChange R S).toLinearMap = e.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun r f ↦ Subtype.ext ?_
    simp [e, e₁, e₂]
  have he' : ⇑(centralizerBaseChange R S) = e := funext (DFunLike.congr_fun he)
  exact he' ▸ e.bijective

/-- **The centralizer commutes with base change.** Let `R` be free over `F`, and let a finite subset
`s` of `V` lie in no proper `S`-stable submodule. Then `r ⊗ f ↦ r • (1 ⊗ f)` is an isomorphism from
the base change of the centralizer of `S` to the centralizer of the base change of `S`. -/
noncomputable def centralizerBaseChangeEquiv {s : Set V} (hs : s.Finite)
    (h : ∀ P : Submodule F V, s ⊆ P → (∀ a ∈ S, ∀ x ∈ P, a x ∈ P) → P = ⊤) :
    R ⊗[F] centralizer F S ≃ₐ[R] centralizer R (LinearMap.baseChange R '' S) :=
  .ofBijective (centralizerBaseChange R S) (centralizerBaseChange_bijective hs h)

@[simp]
theorem centralizerBaseChangeEquiv_apply {s : Set V} (hs : s.Finite)
    (h : ∀ P : Submodule F V, s ⊆ P → (∀ a ∈ S, ∀ x ∈ P, a x ∈ P) → P = ⊤)
    (t : R ⊗[F] centralizer F S) :
    centralizerBaseChangeEquiv hs h t = centralizerBaseChange R S t :=
  (rfl)

@[simp]
theorem centralizerBaseChangeEquiv_symm_baseChange {s : Set V} (hs : s.Finite)
    (h : ∀ P : Submodule F V, s ⊆ P → (∀ a ∈ S, ∀ x ∈ P, a x ∈ P) → P = ⊤) (f : centralizer F S)
    (hf : (f : Module.End F V).baseChange R ∈ centralizer R (LinearMap.baseChange R '' S)) :
    (centralizerBaseChangeEquiv (R := R) hs h).symm ⟨(f : Module.End F V).baseChange R, hf⟩ =
      1 ⊗ₜ f :=
  (centralizerBaseChangeEquiv hs h).symm_apply_eq.2 (Subtype.ext (by simp))

end Subalgebra
