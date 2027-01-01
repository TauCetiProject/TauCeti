/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Algebra towers: restriction of scalars and reversing a tower

Restricting the scalars of an `S`-algebra homomorphism along `R → S` (`AlgHom.restrictScalars`)
commutes with composition. Mathlib records injectivity of `AlgHom.restrictScalars` and its
interaction with the underlying ring and linear maps, but not this composition law, which is what a
rewrite needs when a composite homomorphism is restricted and then fed to a construction that is
functorial in `R`-algebra homomorphisms.

When `algebraMap R S` has a right inverse `algebraMap S R`, for instance when it is bijective, a
tower `R → S → M` can be reversed to a tower `S → R → M`, so that invariants of `M` relative to
two isomorphic base rings can be compared through tower formulas in both directions.

An `R`-algebra structure on an `S`-algebra `A` is determined by the scalar tower condition: every
`R`-algebra structure with `IsScalarTower R S A` is the one obtained by restricting scalars along
`R → S`. This identifies a restricted-scalars structure, such as the real algebra structure on
operators over an `RCLike` field, with the structure an instance provides in a concrete case.

## Main results

* `LinearMap.restrictScalars_extendScalarsOfSurjective` and
  `LinearMap.extendScalarsOfSurjectiveEquiv_symm_apply` identify restriction of scalars
  as the inverse of extension along a surjective algebra map.
* `AlgEquiv.restrictScalars_smul` and `AlgEquiv.restrictScalarsHom_smul`: restricting the base
  ring preserves the action of an automorphism on the algebra.
* `AlgHom.restrictScalars_self` identifies `f.restrictScalars S` with `f` for an
  `S`-algebra homomorphism restricted along the identity.
* `AlgHom.restrictScalars_comp`: `(f.comp g).restrictScalars R = (f.restrictScalars R).comp
  (g.restrictScalars R)`.
* `TauCeti.IsScalarTower.toAlgHom_self`: the structure map from an algebra to itself is the
  identity as a homomorphism over the base.
* `IsScalarTower.toAlgHom_eq_ofId`: the structure map of the trivial tower `R → R → A` is
  `Algebra.ofId R A`.
* `IsScalarTower.restrictScalars_toAlgHom`: for a tower `R → S → A → B`, the structure map
  `A → B` over `S`, restricted to `R`, is the structure map over `R`.
* `IsScalarTower.of_algebraMap_rightInverse`: a tower `R → S → M` gives a tower `S → R → M` when
  `algebraMap S R` is a right inverse of `algebraMap R S`.
* `Algebra.restrictScalars_eq`: an `R`-algebra structure on `A` compatible with the `S`-algebra
  structure is `Algebra.restrictScalars R S A`.
* `Module.ext_of_isScalarTower`: two `R`-module structures on an `S`-module `M`, each forming a
  scalar tower `R → S → M`, are equal.
* `AlgEquiv.toRingEquiv_algebraMap_of_tower`: an `S`-algebra isomorphism fixes the image of `R`,
  stated as a compatibility of the underlying ring isomorphism along `RingEquiv.refl R`.
* `AlgHom.isScalarTower_compHom`: restricting a module action along an `R`-algebra homomorphism
  preserves the scalar tower with `R`.
* `AlgHom.lsmul_compHom`: for the module structure defined by a representation
  `φ : A →ₐ[R] Module.End R M`, the action `Algebra.lsmul R R M` is `φ`.
* `Subalgebra.lsmul_eq_val`: for an `R`-subalgebra `A` of `Module.End B N`, the scalar-action
  homomorphism `Algebra.lsmul R B N` is the inclusion `A.val`.
* `AlgHom.exists_linearEquiv_iff_nonempty_linearEquiv`: a linear equivalence intertwining two
  representations exists if and only if the modules they define are isomorphic.
* `IsScalarTower.linearMap_eq_restrictScalars_comp`: in a tower `R → S → A`, the structure map
  `R → A` is the composite of `R → S` and `S → A` as `R`-linear maps.
* `IsScalarTower.forall_algebraMap` and `IsScalarTower.algebraMap_eq_zero`: in a tower `R → S → A`,
  a property of the image of `S` in `A` holds on the image of `R`, and an element of `R` which
  vanishes in `S` vanishes in `A`.
* `Submodule.annihilator_restrictScalars_span`: extending an `A`-submodule `N` by an `A`-algebra
  `R` preserves its `A`-annihilator.
* `Module.IsTorsionBySet.span`: if `s ⊆ A` annihilates `N`, it also annihilates the `R`-span of
  `N`.
* `SMulCommClass.of_isScalarTower_of_isScalarTower`: consecutive scalar towers `R → S → N` and
  `S → K → N` with `K` a commutative monoid induce `SMulCommClass R K N`.
* `IsScalarTower.pow_smul_eq_algebraMap_add_of_le`: scaling an equation
  `r ^ j • z = algebraMap A B a + r ^ (j + m) • w` in a scalar tower `S → A → B` up to any
  exponent `k ≥ j`.
-/

public section

namespace LinearMap

variable {R S M N : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  (h : Function.Surjective (algebraMap R S))

/-- Restricting scalars after extension along a surjective algebra map recovers the
original linear map. -/
@[simp]
theorem restrictScalars_extendScalarsOfSurjective (f : M →ₗ[R] N) :
    (f.extendScalarsOfSurjective h).restrictScalars R = f := by
  ext x
  rw [restrictScalars_apply, extendScalarsOfSurjective_apply]

/-- The inverse of extension along a surjective algebra map is restriction of scalars. -/
@[simp]
theorem extendScalarsOfSurjectiveEquiv_symm_apply (f : M →ₗ[S] N) :
    (extendScalarsOfSurjectiveEquiv h).symm f = f.restrictScalars R := by
  apply (extendScalarsOfSurjectiveEquiv (M := M) (N := N) h).symm_apply_eq.mpr
  exact restrictScalars_injective R
    (restrictScalars_extendScalarsOfSurjective h (f.restrictScalars R)).symm

end LinearMap

/-- The structure map of an algebra to itself is the identity as a homomorphism over the base. -/
@[simp]
theorem TauCeti.IsScalarTower.toAlgHom_self (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] : IsScalarTower.toAlgHom R S S = AlgHom.id R S :=
  AlgHom.ext fun s ↦ Algebra.algebraMap_self_apply s

/-- For the trivial tower `R → R → A`, the structure map `IsScalarTower.toAlgHom R R A` is
`Algebra.ofId R A`. -/
-- Not `simp`: lemmas on the structure map of a tower `R → S → A` are stated for
-- `IsScalarTower.toAlgHom R S A`, and rewriting would keep them from applying when `S = R`.
theorem IsScalarTower.toAlgHom_eq_ofId (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    IsScalarTower.toAlgHom R R A = Algebra.ofId R A :=
  Subsingleton.elim _ _

/-- For a tower `R → S → A → B`, the structure map `A → B` as a homomorphism of `S`-algebras
restricts to the structure map as a homomorphism of `R`-algebras. -/
@[simp]
theorem IsScalarTower.restrictScalars_toAlgHom (R S A B : Type*) [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [Semiring B] [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S A]
    [Algebra S B] [Algebra A B] [IsScalarTower R S A] [IsScalarTower R S B] [IsScalarTower R A B]
    [IsScalarTower S A B] :
    (IsScalarTower.toAlgHom S A B).restrictScalars R = IsScalarTower.toAlgHom R A B :=
  AlgHom.ext fun a ↦ by
    rw [AlgHom.restrictScalars_apply, IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply]

variable {R S A B C : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Semiring C] [Algebra R S] [Algebra S A] [Algebra S B] [Algebra S C] [Algebra R A] [Algebra R B]
  [Algebra R C] [IsScalarTower R S A] [IsScalarTower R S B] [IsScalarTower R S C]

/-- Restricting the scalar ring preserves the action of an algebra automorphism. -/
@[simp]
theorem AlgEquiv.restrictScalars_smul (g : A ≃ₐ[S] A) (x : A) :
    g.restrictScalars R • x = g • x :=
  AlgEquiv.restrictScalars_apply R g x

/-- The restriction homomorphism acts on elements by the original automorphism. -/
-- `simp` already uses `restrictScalarsHom_apply` followed by `restrictScalars_smul`.
theorem AlgEquiv.restrictScalarsHom_smul (g : A ≃ₐ[S] A) (x : A) :
    AlgEquiv.restrictScalarsHom R g • x = g • x := by
  rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_smul]

/-- Restricting an `S`-algebra homomorphism along the identity of `S` leaves it unchanged. -/
@[simp]
theorem AlgHom.restrictScalars_self (f : A →ₐ[S] B) : f.restrictScalars S = f :=
  AlgHom.ext (AlgHom.restrictScalars_apply S f)

/-- Restricting scalars of a composite algebra homomorphism gives the composite of the restricted
algebra homomorphisms. -/
@[simp]
theorem AlgHom.restrictScalars_comp (f : B →ₐ[S] C) (g : A →ₐ[S] B) :
    (f.comp g).restrictScalars R = (f.restrictScalars R).comp (g.restrictScalars R) :=
  rfl

/-- A tower `R → S → M` gives a tower `S → R → M` when `algebraMap S R` is a right inverse of
`algebraMap R S`. Here `M` is any type with an action of `S` and a scalar multiplication by `R`,
for instance an `S`-algebra or an `S`-module; the tower makes `R` act through `algebraMap R S`. -/
theorem IsScalarTower.of_algebraMap_rightInverse {M : Type*} [SMul R M] [MulAction S M]
    [IsScalarTower R S M] [Algebra S R]
    (h : Function.RightInverse (algebraMap S R) (algebraMap R S)) : IsScalarTower S R M :=
  ⟨fun s r m ↦ by
    rw [← algebraMap_smul S (s • r) m, ← algebraMap_smul S r m, Algebra.smul_def, map_mul, h s,
      mul_smul]⟩

/-- An `R`-algebra structure on the `S`-algebra `A` forming a scalar tower `R → S → A` is the one
obtained by restricting scalars along `R → S`. -/
theorem Algebra.restrictScalars_eq : Algebra.restrictScalars R S A = ‹Algebra R A› :=
  Algebra.algebra_ext _ _ fun r ↦ (IsScalarTower.algebraMap_apply R S A r).symm

/-- **A scalar tower determines the module structure over the base.** Two `R`-module structures
on an `S`-module `M` that each form a scalar tower `R → S → M` are equal, since both make `r` act
as `algebraMap R S r`. The module analogue of `Algebra.restrictScalars_eq`. -/
theorem Module.ext_of_isScalarTower {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    [AddCommMonoid M] [Module S M] (i₁ i₂ : Module R M)
    (h₁ : letI := i₁; IsScalarTower R S M) (h₂ : letI := i₂; IsScalarTower R S M) :
    i₁ = i₂ :=
  Module.ext' _ _ fun r m ↦
    (letI := i₁; haveI := h₁; algebraMap_smul S r m).symm.trans
      (letI := i₂; haveI := h₂; algebraMap_smul S r m)

/-- **An isomorphism of `S`-algebras fixes the constants** of a scalar tower `R → S`, in the form
`τ (algebraMap R A c) = algebraMap R B (σ c)` with `τ = e.toRingEquiv` and `σ = RingEquiv.refl R`.
This is the compatibility hypothesis of semilinear transports such as
`TauCeti.Place.equivOfRingEquiv`, which `AlgEquiv.commutes` matches only up to unfolding. -/
theorem AlgEquiv.toRingEquiv_algebraMap_of_tower (e : A ≃ₐ[S] B) (c : R) :
    e.toRingEquiv (algebraMap R A c) = algebraMap R B (RingEquiv.refl R c) :=
  (e.restrictScalars R).commutes c

/-- Restricting a module action along an `R`-algebra homomorphism preserves the scalar tower with
`R`. -/
theorem AlgHom.isScalarTower_compHom {R A B M : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [AddCommMonoid M] [Module R M] [Module B M] [IsScalarTower R B M]
    (f : A →ₐ[R] B) :
    let : Module A M := Module.compHom M f.toRingHom
    IsScalarTower R A M := by
  let : Module A M := Module.compHom M f.toRingHom
  exact IsScalarTower.of_algebraMap_smul fun r m ↦ by
    simp [MulAction.compHom_smul_def, algebraMap_smul]

namespace AlgHom

variable {K : Type*} [Semiring K] [Algebra R K]

/-- The right `K`-module structure `a · k = a γ(k)` on `A`. -/
@[implicit_reducible]
def rightModule (γ : K →ₐ[R] A) : Module Kᵐᵒᵖ A :=
  Module.compHom A (AlgHom.op γ).toRingHom

/-- The right action along `γ` is right multiplication by its image. -/
@[simp]
theorem rightModule_op_smul (γ : K →ₐ[R] A) (k : K) (a : A) :
    letI := rightModule γ
    MulOpposite.op k • a = a * γ k := (rfl)

/-- The right action along `γ` respects the scalar tower. -/
theorem rightModule_isScalarTower (γ : K →ₐ[R] A) :
    letI := rightModule γ
    IsScalarTower R Kᵐᵒᵖ A :=
  (AlgHom.op γ).isScalarTower_compHom (M := A)

end AlgHom

/-- Making `M` an `A`-module through a representation `φ : A →ₐ[R] Module.End R M`, the action
`Algebra.lsmul R R M` of `A` on `M` is `φ` itself. -/
theorem AlgHom.lsmul_compHom {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (φ : A →ₐ[R] Module.End R M) :
    letI : Module A M := Module.compHom M φ.toRingHom
    haveI := φ.isScalarTower_compHom (M := M)
    Algebra.lsmul R R M = φ := by
  let : Module A M := Module.compHom M φ.toRingHom
  have := φ.isScalarTower_compHom (M := M)
  ext a x
  rw [Algebra.lsmul_coe]
  exact MulAction.compHom_smul_def _ _ _

/-- For an `R`-subalgebra `A` of `Module.End B N`, the scalar-action homomorphism
`Algebra.lsmul R B N` from `A` into `Module.End B N` is the subalgebra inclusion `A.val`. -/
@[simp]
theorem Subalgebra.lsmul_eq_val {R B N : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
    (A : Subalgebra R (Module.End B N)) :
    (Algebra.lsmul R B N : A →ₐ[R] Module.End B N) = A.val :=
  AlgHom.ext fun _ => LinearMap.ext fun _ => by
    rw [Algebra.lsmul_apply, Subalgebra.smul_def, Module.End.smul_def, Subalgebra.coe_val]

/-- An `R`-linear equivalence intertwining two representations `φ` and `ψ` of `A` exists if and
only if the `A`-modules they define through `Module.compHom` are isomorphic. -/
theorem AlgHom.exists_linearEquiv_iff_nonempty_linearEquiv {R A M N : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (φ : A →ₐ[R] Module.End R M) (ψ : A →ₐ[R] Module.End R N) :
    letI : Module A M := Module.compHom M φ.toRingHom
    letI : Module A N := Module.compHom N ψ.toRingHom
    (∃ f : M ≃ₗ[R] N, ∀ a x, f (φ a x) = ψ a (f x)) ↔ Nonempty (M ≃ₗ[A] N) := by
  let : Module A M := Module.compHom M φ.toRingHom
  let : Module A N := Module.compHom N ψ.toRingHom
  have := φ.isScalarTower_compHom (M := M)
  have := ψ.isScalarTower_compHom (M := N)
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨{ f with map_smul' := fun a x ↦ ?_ }⟩,
    fun ⟨e⟩ ↦ ⟨e.restrictScalars R, fun a x ↦ ?_⟩⟩
  · simpa [MulAction.compHom_smul_def] using hf a x
  · rw [LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_apply]
    simpa [MulAction.compHom_smul_def] using e.map_smul a x

variable (R S A) in
/-- In a tower `R → S → A`, the structure map `R → A` is the composite of `R → S` and `S → A`, as
`R`-linear maps. -/
theorem IsScalarTower.linearMap_eq_restrictScalars_comp :
    Algebra.linearMap R A = (Algebra.linearMap S A).restrictScalars R ∘ₗ Algebra.linearMap R S := by
  ext
  simp

/-- In a tower `R → S → A`, a property which holds on the image of `S` in `A` holds on the image of
`R`. -/
theorem IsScalarTower.forall_algebraMap {P : A → Prop} (h : ∀ s : S, P (algebraMap S A s)) (r : R) :
    P (algebraMap R A r) := by
  rw [IsScalarTower.algebraMap_apply R S A]
  exact h _

variable (S A) in
/-- In a tower `R → S → A`, an element of `R` which vanishes in `S` vanishes in `A`. -/
theorem IsScalarTower.algebraMap_eq_zero {r : R} (h : algebraMap R S r = 0) :
    algebraMap R A r = 0 := by
  rw [IsScalarTower.algebraMap_apply R S A, h, map_zero]

/-- Extending an `A`-submodule `N` to its `R`-span along an `A`-algebra `R` preserves its
`A`-annihilator. -/
@[simp]
theorem Submodule.annihilator_restrictScalars_span {A R M : Type*} [CommSemiring A] [Semiring R]
    [Algebra A R] [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower A R M]
    (N : Submodule A M) :
    ((Submodule.span R (N : Set M)).restrictScalars A).annihilator = N.annihilator := by
  refine le_antisymm (Submodule.annihilator_mono fun x hx ↦ Submodule.subset_span hx) ?_
  intro a ha
  rw [Submodule.mem_annihilator]
  intro x hx
  rw [Submodule.restrictScalars_mem] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.mem_annihilator.mp ha y hy
  | zero => exact smul_zero a
  | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
  | smul r y _ hy =>
    rw [← algebraMap_smul R a (r • y), smul_smul, Algebra.commutes, ← smul_smul,
      algebraMap_smul, hy, smul_zero]

/-- If a set `s ⊆ A` annihilates an `A`-submodule `N`, then it also annihilates the `R`-span of
`N` in any scalar tower `A → R → M`. -/
theorem Module.IsTorsionBySet.span {A R M : Type*} [CommSemiring A] [Semiring R] [Algebra A R]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower A R M]
    (N : Submodule A M) {s : Set A} (hs : Module.IsTorsionBySet A N s) :
    Module.IsTorsionBySet A (Submodule.span R (N : Set M)) s := by
  rw [Module.isTorsionBySet_iff_subset_annihilator] at hs ⊢
  intro a ha
  have ha' : a ∈ ((Submodule.span R (N : Set M)).restrictScalars A).annihilator := by
    rw [Submodule.annihilator_restrictScalars_span]
    exact hs ha
  rw [SetLike.mem_coe, Module.mem_annihilator]
  rintro ⟨x, hx⟩
  exact Subtype.ext (Submodule.mem_annihilator.mp ha' x hx)

/-- Consecutive scalar towers `R → S → N` and `S → K → N` with `S` a monoid and `K` a
commutative monoid induce `SMulCommClass R K N`. -/
theorem SMulCommClass.of_isScalarTower_of_isScalarTower {R : Type*} (S : Type*) {K N : Type*}
    [SMul R S] [SMul S K] [Monoid S] [CommMonoid K] [SMul R N] [MulAction S N] [MulAction K N]
    [IsScalarTower R S N] [IsScalarTower S K N] :
    SMulCommClass R K N where
  smul_comm r k n := by
    rw [← one_smul S (k • n), ← smul_assoc, ← one_smul K (k • n), ← smul_assoc, smul_comm,
      smul_assoc, one_smul, smul_assoc, one_smul]

/-- Scaling an equation `r ^ j • z = algebraMap A B a + r ^ (j + m) • w` in a scalar tower
`S → A → B` up to any exponent `k ≥ j`. -/
theorem IsScalarTower.pow_smul_eq_algebraMap_add_of_le {S A B : Type*} [CommSemiring S]
    [CommSemiring A] [Semiring B] [Algebra S A] [Algebra S B] [Algebra A B] [IsScalarTower S A B]
    {r : S} {z w : B} {a : A} {j k m : ℕ} (hj : j ≤ k)
    (hz : r ^ j • z = algebraMap A B a + r ^ (j + m) • w) :
    r ^ k • z = algebraMap A B (r ^ (k - j) • a) + r ^ (k + m) • w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hmap : algebraMap A B (r ^ d • a) = r ^ d • algebraMap A B a :=
    map_smul (IsScalarTower.toAlgHom S A B) (r ^ d) a
  simp only [add_tsub_cancel_left, hmap, pow_add, mul_comm (r ^ j), mul_smul, hz, smul_add,
    add_assoc]
