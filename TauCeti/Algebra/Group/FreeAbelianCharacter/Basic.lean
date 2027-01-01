/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.LinearAlgebra.Finsupp.Defs

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Algebra.Group.Subgroup.Closure

/-!
# Characters of a free abelian group

The free abelian group on an index type `σ` is modelled as `Multiplicative (σ →₀ ℤ)`: its
underlying additive group `σ →₀ ℤ` is the free `ℤ`-module on `σ`. This file records its
universal property in the form most useful for the functor of points of a split torus: a
homomorphism `Multiplicative (σ →₀ ℤ) →* M` to a commutative group `M` is the same data as a
family `σ → M`, naturally and multiplicatively.

The equivalence sends a homomorphism `χ` to its values `i ↦ χ (ofAdd (single i 1))` on the
standard generators, and a family `c : σ → M` to the unique homomorphism extending it. This is
the many-generator version of Mathlib's `zpowersHom : M ≃ (Multiplicative ℤ →* M)` (the case of
one generator).

More generally, a family `c : σ → G` of pairwise commuting elements of an arbitrary group extends
uniquely to a homomorphism `Multiplicative (σ →₀ ℤ) →* G`, since the `c i` generate a commutative
subgroup.

## Main definitions

* `TauCeti.freeAbelianPiCharEquiv`: the character equivalence for integer tuples on a
  finite index type.
* `TauCeti.freeAbelianCharEquiv`: the multiplicative equivalence
  `(Multiplicative (σ →₀ ℤ) →* M) ≃* (σ → M)`.
* `TauCeti.freeAbelianLift`: the homomorphism `Multiplicative (σ →₀ ℤ) →* G` extending a family
  of pairwise commuting elements of a group `G`.

## Main results

* `TauCeti.closure_range_ofAdd_single`, `TauCeti.induction_on_ofAdd_single`: the standard
  generators `ofAdd (single i 1)` generate `Multiplicative (σ →₀ ℤ)`.
* `TauCeti.eq_one_of_forall_monoidHom_finsupp_eq_one_iff`: homomorphisms to a group `G` detect
  the trivial element of `Multiplicative (σ →₀ ℤ)` exactly when `σ` is empty or `G` has exponent
  zero.
* `TauCeti.finrank_additive_multiplicative_finsupp`: for finite `σ` the free abelian group
  `Multiplicative (σ →₀ ℤ)` has rank the cardinality of `σ`.
* `TauCeti.freeAbelianLift_ofAdd_single`, `TauCeti.freeAbelianLift_unique`: the lift of a
  commuting family sends `a` times the generator indexed by `i` to `c i ^ a`, and is the unique
  such extension.
* `TauCeti.comp_freeAbelianLift`, `TauCeti.freeAbelianLift_eq_freeAbelianCharEquiv_symm`: the
  lift is natural in the target group, and into a commutative group it is the inverse of
  `TauCeti.freeAbelianCharEquiv`.

## References

The construction reuses Mathlib's group-algebra-free toolkit: the `Finsupp.liftAddHom`
universal property of `σ →₀ ℤ`, the `ℤ`-power homomorphism `zmultiplesHom`, and the type-tag
adjunction `AddMonoidHom.toMultiplicativeLeft` from `Mathlib.Algebra.Group.TypeTags.Hom`.

The additive shadow of this equivalence is the `R = ℤ` case of Mathlib's
`Finsupp.lift : (σ → M) ≃+ ((σ →₀ ℤ) →ₗ[ℤ] M)`, transported across `addMonoidHomLequivInt` and
the `Multiplicative`/`Additive` type-tag adjunctions. We build it directly from the same
underlying pieces (`Finsupp.liftAddHom` and `zmultiplesHom`) rather than transporting that
chain of isomorphisms so that the forward map is *definitionally* generator evaluation
`χ ↦ fun i => χ (ofAdd (single i 1))`. That keeps `freeAbelianCharEquiv_apply`, `map_mul'`, and
`freeAbelianCharEquiv_comp` true by `rfl`; a transported equivalence would route every
evaluation through the composite transport maps and lose that defeq.
-/

public section

namespace MonoidHom

variable {σ : Type*}

/-- A homomorphism from finitely supported integer exponents is determined by its values on the
standard generators. -/
@[ext]
theorem ext_finsupp_mint {N : Type*} [Monoid N] ⦃f g : Multiplicative (σ →₀ ℤ) →* N⦄
    (h : ∀ i, f (Multiplicative.ofAdd (Finsupp.single i 1)) =
      g (Multiplicative.ofAdd (Finsupp.single i 1))) : f = g :=
  Finsupp.mulHom_ext' fun i => MonoidHom.ext_mint (h i)

/-- Replace the value of a free abelian character on the generator indexed by `i` with `m`,
leaving its other generator values unchanged. -/
noncomputable def updateFinsuppGenerator {M : Type*} [CommGroup M]
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) (m : M) :
    Multiplicative (σ →₀ ℤ) →* M :=
  χ.comp (Finsupp.eraseAddHom i).toMultiplicative *
    (zpowersHom M m).comp (FunLike.evalAddMonoidHom (σ →₀ ℤ) i).toMultiplicative

/-- Evaluate the updated character by separating the exponent of the changed generator. -/
@[simp]
theorem updateFinsuppGenerator_apply {M : Type*} [CommGroup M]
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) (m : M) (a : σ →₀ ℤ) :
    χ.updateFinsuppGenerator i m (Multiplicative.ofAdd a) =
      χ (Multiplicative.ofAdd (a.erase i)) * m ^ a i := by
  simp [updateFinsuppGenerator, zpowersHom_apply, Finsupp.eraseAddHom, FunLike.evalAddMonoidHom]

end MonoidHom

namespace TauCeti

variable {σ : Type*} {M : Type*} [CommGroup M]

/-- The universal property of the free abelian group `Multiplicative (σ →₀ ℤ)`: a homomorphism
to a commutative group `M` is the same data as a family `σ → M`. The forward map reads off the
values on the standard generators `ofAdd (single i 1)`; the inverse extends a family to the
unique homomorphism through `Finsupp.liftAddHom` and the `ℤ`-power homomorphism. -/
noncomputable def freeAbelianCharEquiv : (Multiplicative (σ →₀ ℤ) →* M) ≃* (σ → M) where
  toFun χ i := χ (Multiplicative.ofAdd (Finsupp.single i 1))
  invFun c := AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun i => (zmultiplesHom (Additive M)) (Additive.ofMul (c i)))
  map_mul' _ _ := rfl
  right_inv c := by ext; simp
  left_inv χ := by ext; simp

/-- The forward direction of `freeAbelianCharEquiv` evaluates a character on the standard
generator indexed by `i`. -/
@[simp]
theorem freeAbelianCharEquiv_apply (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) :
    freeAbelianCharEquiv χ i = χ (Multiplicative.ofAdd (Finsupp.single i 1)) :=
  (rfl)

/-- The inverse of `freeAbelianCharEquiv` sends the standard generator indexed by `i` to the
chosen coordinate `c i`. -/
theorem freeAbelianCharEquiv_symm_apply_ofAdd_single (c : σ → M) (i : σ) :
    (freeAbelianCharEquiv (M := M)).symm c (Multiplicative.ofAdd (Finsupp.single i 1)) = c i := by
  rw [← freeAbelianCharEquiv_apply, MulEquiv.apply_symm_apply]

/-- The inverse of `freeAbelianCharEquiv` evaluates an arbitrary finitely supported integer
combination as the corresponding product of powers of the chosen coordinates. -/
@[simp]
theorem freeAbelianCharEquiv_symm_apply_ofAdd (c : σ → M) (m : σ →₀ ℤ) :
    (freeAbelianCharEquiv (M := M)).symm c (Multiplicative.ofAdd m) =
      m.prod fun i n => c i ^ n := by
  simp [freeAbelianCharEquiv, Finsupp.prod, Finsupp.sum]

/-- The characters of a finite integer coordinate lattice are determined by their values on
the standard generators. -/
noncomputable def freeAbelianPiCharEquiv [Finite σ] :
    (Multiplicative (σ → ℤ) →* M) ≃* (σ → M) :=
  let e := (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).symm.toAddEquiv.toMultiplicative
  e.monoidHomCongrLeft.trans freeAbelianCharEquiv

/-- Evaluation on a standard generator of the finite integer lattice. -/
@[simp] theorem freeAbelianPiCharEquiv_apply [Finite σ] [DecidableEq σ]
    (χ : Multiplicative (σ → ℤ) →* M) (i : σ) :
    freeAbelianPiCharEquiv χ i = χ (Multiplicative.ofAdd (Pi.single i 1)) := by
  simp [freeAbelianPiCharEquiv, Finsupp.linearEquivFunOnFinite_single]

/-- A character specified by generator values evaluates a tuple as a product of integer powers. -/
@[simp] theorem freeAbelianPiCharEquiv_symm_apply_ofAdd [Fintype σ]
    (t : σ → M) (x : σ → ℤ) :
    freeAbelianPiCharEquiv.symm t (Multiplicative.ofAdd x) = ∏ i, t i ^ x i := by
  simp [freeAbelianPiCharEquiv, Finsupp.prod_fintype]

/-- Reading off generator values is natural in the target group: post-composing with a
homomorphism `ψ : M →* N` commutes with `freeAbelianCharEquiv`. -/
theorem freeAbelianCharEquiv_comp {N : Type*} [CommGroup N] (ψ : M →* N)
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) :
    freeAbelianCharEquiv (ψ.comp χ) i = ψ (freeAbelianCharEquiv χ i) :=
  (rfl)

/-- Homomorphisms to a group `G`, not necessarily commutative, detect the trivial element of the
free abelian group `Multiplicative (σ →₀ ℤ)` exactly when `σ` is empty or no positive power kills
all of `G`. -/
theorem eq_one_of_forall_monoidHom_finsupp_eq_one_iff {G : Type*} [Group G] :
    (∀ x : Multiplicative (σ →₀ ℤ), (∀ χ : Multiplicative (σ →₀ ℤ) →* G, χ x = 1) → x = 1) ↔
      IsEmpty σ ∨ Monoid.exponent G = 0 := by
  constructor
  · refine fun h ↦ or_iff_not_imp_left.mpr fun hσ ↦ ?_
    obtain ⟨i⟩ := not_isEmpty_iff.mp hσ
    have hx := h (.ofAdd (Finsupp.single i (Monoid.exponent G : ℤ))) fun χ ↦ by
      rw [← Finsupp.smul_single_one, ofAdd_zsmul, map_zpow, zpow_natCast,
        Monoid.pow_exponent_eq_one]
    simpa using hx
  · rintro (_ | hM) x hx
    · exact Subsingleton.elim _ _
    refine Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ ?_)
    have h (u : G) : u ^ x.toAdd i = 1 := by
      simpa [zpowersHom_apply, FunLike.evalAddMonoidHom] using
        hx ((zpowersHom G u).comp (FunLike.evalAddMonoidHom (σ →₀ ℤ) i).toMultiplicative)
    simpa [hM] using Group.exponent_dvd_iff_forall_zpow_eq_one.mpr h

/-! ### Generation by the standard generators -/

/-- The standard generators `ofAdd (single i 1)` generate the free abelian group
`Multiplicative (σ →₀ ℤ)`. -/
theorem closure_range_ofAdd_single :
    Subgroup.closure (Set.range fun i : σ ↦ Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) =
      ⊤ := by
  apply (Subgroup.closure_range_ofAdd_comp_eq_top_iff (fun i : σ ↦ Finsupp.single i (1 : ℤ))).mpr
  have h := congrArg (·.toAddSubgroup) (Finsupp.basisSingleOne (R := ℤ) (ι := σ)).span_eq
  simpa [Submodule.span_int_eq_addSubgroupClosure] using h

/-- **Induction on the free abelian group** `Multiplicative (σ →₀ ℤ)`: a property of its elements
that holds for the standard generators and is stable under `1`, products and inverses holds
everywhere. -/
@[elab_as_elim]
theorem induction_on_ofAdd_single {p : Multiplicative (σ →₀ ℤ) → Prop}
    (a : Multiplicative (σ →₀ ℤ)) (single : ∀ i, p (.ofAdd (Finsupp.single i 1))) (one : p 1)
    (mul : ∀ a b, p a → p b → p (a * b)) (inv : ∀ a, p a → p a⁻¹) : p a := by
  have ha : a ∈ Subgroup.closure (Set.range fun i : σ ↦ .ofAdd (Finsupp.single i (1 : ℤ))) := by
    simp [closure_range_ofAdd_single]
  induction ha using Subgroup.closure_induction with
  | mem a ha => obtain ⟨i, rfl⟩ := ha; exact single i
  | one => exact one
  | mul a b _ _ ha hb => exact mul a b ha hb
  | inv a _ ha => exact inv a ha

/-- The free abelian group `Multiplicative (σ →₀ ℤ)` on a finite type `σ` has rank the cardinality
of `σ`. -/
@[simp]
theorem finrank_additive_multiplicative_finsupp (σ : Type*) [Fintype σ] :
    Module.finrank ℤ (Additive (Multiplicative (σ →₀ ℤ))) = Fintype.card σ :=
  (AddEquiv.additiveMultiplicative (σ →₀ ℤ)).toIntLinearEquiv.finrank_eq.trans
    (Module.finrank_finsupp_self ℤ)

/-! ### Lifting a commuting family -/

section lift

variable {G : Type*} [Group G]

open IsMulCommutative in
/-- The homomorphism from the free abelian group `Multiplicative (σ →₀ ℤ)` to a group `G` sending
the standard generator indexed by `i` to `c i`, for a family `c` of pairwise commuting elements
(`TauCeti.freeAbelianLift_ofAdd_single`); it is the unique such homomorphism
(`TauCeti.freeAbelianLift_unique`). The `c i` generate a commutative subgroup of `G`, into which
`TauCeti.freeAbelianCharEquiv` extends the family. -/
noncomputable def freeAbelianLift (c : σ → G) (hc : ∀ i j, Commute (c i) (c j)) :
    Multiplicative (σ →₀ ℤ) →* G :=
  letI S : Subgroup G := Subgroup.closure (Set.range c)
  haveI : IsMulCommutative S := Subgroup.isMulCommutative_closure <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hc i j
  S.subtype.comp <| freeAbelianCharEquiv.symm fun i ↦
    ⟨c i, Subgroup.subset_closure (Set.mem_range_self i)⟩

/-- The lift of a commuting family sends `a` times the standard generator indexed by `i` to
`c i ^ a`; in particular it sends the standard generator indexed by `i` to `c i`. -/
@[simp]
theorem freeAbelianLift_ofAdd_single (c : σ → G) (hc : ∀ i j, Commute (c i) (c j)) (i : σ)
    (a : ℤ) : freeAbelianLift c hc (.ofAdd (Finsupp.single i a)) = c i ^ a := by
  rw [← Finsupp.smul_single_one, ofAdd_zsmul, map_zpow]
  simp only [freeAbelianLift, MonoidHom.coe_comp, Function.comp_apply,
    freeAbelianCharEquiv_symm_apply_ofAdd_single, Subgroup.coe_subtype]

/-- A homomorphism sending the standard generator indexed by `i` to `c i` is the lift of `c`. -/
theorem freeAbelianLift_unique (c : σ → G) (hc : ∀ i j, Commute (c i) (c j))
    (χ : Multiplicative (σ →₀ ℤ) →* G) (h : ∀ i, χ (.ofAdd (Finsupp.single i 1)) = c i) :
    χ = freeAbelianLift c hc :=
  MonoidHom.ext_finsupp_mint fun i ↦ by rw [h, freeAbelianLift_ofAdd_single, zpow_one]

/-- Post-composing the lift of a commuting family with a homomorphism `ψ` gives the lift of the
image family `ψ ∘ c`. -/
theorem comp_freeAbelianLift {H : Type*} [Group H] (ψ : G →* H) (c : σ → G)
    (hc : ∀ i j, Commute (c i) (c j)) :
    ψ.comp (freeAbelianLift c hc) = freeAbelianLift (ψ ∘ c) fun i j ↦ (hc i j).map ψ :=
  freeAbelianLift_unique _ _ _ fun i ↦ by simp

/-- Into a commutative group, the lift of a family is its image under the inverse of
`TauCeti.freeAbelianCharEquiv`. -/
theorem freeAbelianLift_eq_freeAbelianCharEquiv_symm (c : σ → M)
    (hc : ∀ i j, Commute (c i) (c j)) :
    freeAbelianLift c hc = freeAbelianCharEquiv.symm c :=
  (freeAbelianLift_unique c hc _ (freeAbelianCharEquiv_symm_apply_ofAdd_single c)).symm

end lift

end TauCeti
