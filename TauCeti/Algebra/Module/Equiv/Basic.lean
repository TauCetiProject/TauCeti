/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Linear equivalences and their underlying maps

Mathlib's `LinearEquiv.smulOfUnit` packages multiplication by a unit `u` of the base ring as a
linear equivalence, but records no lemma evaluating it at a vector. This file supplies that
evaluation lemma, in the `simp`-normal form that rewrites an application of
`LinearEquiv.smulOfUnit` to a scalar multiplication, and identifies the linear map underlying
`LinearEquiv.smulOfNeZero` with a scalar multiple of the identity. It also records how a linear
automorphism, viewed as a permutation of the module through `MulAction.toPermHom`, moves the set
underlying a submodule.
Postcomposition with an isomorphism of targets also transports hom spaces over auxiliary
scalars, even when the ring defining the linear maps is noncommutative. Mathlib's precomposition
equivalence `LinearEquiv.congrLeft` gets evaluation lemmas in both directions.
For coordinate transport, forgetting linearity gives the corresponding additive word
equivalence, with the same direction on coordinates. A commutative square of linear maps with
isomorphisms on its vertical sides transports the ranges of precomposition on hom spaces.
Conjugating an endomorphism by a semilinear equivalence commutes with powers, moves its kernel
and its range by the equivalence, and preserves and reflects the square-zero property, the
conjugate being characterized by the equivalence intertwining the two endomorphisms. In the group
of linear automorphisms, the conjugate `e g e⁻¹` of `g` acts on `e x` and on images of submodules
under `e` through `g`.

## Main results

* `LinearEquiv.map_range_lcomp`: transport of precomposition ranges along an isomorphism
  of arrows, over a semiring and with any compatible hom-space scalars and target.
* `LinearEquiv.homCongrRight`: an isomorphism of targets induces an equivalence of hom spaces
  over the auxiliary scalar semiring.
* `LinearEquiv.congrLeft_apply_apply` and `LinearEquiv.congrLeft_symm_apply_apply`:
  `LinearEquiv.congrLeft M S e` and its inverse precompose with `e.symm` and with `e`.

* `LinearEquiv.map_ker_of_intertwine` and `LinearEquiv.map_range_of_intertwine`: transport of
  kernels and ranges across a pair of intertwining semilinear equivalences.
* `LinearEquiv.ker_arrowCongr` and `LinearEquiv.range_arrowCongr`: transporting `f` along linear
  equivalences `e₁` and `e₂` of its domain and codomain maps its kernel by `e₁` and its range
  by `e₂`.
* `LinearEquiv.conjRingEquiv_apply_eq_conj`: over commutative semirings, the ring isomorphism
  `LinearEquiv.conjRingEquiv` agrees with the semilinear equivalence `LinearEquiv.conj`.
* `LinearEquiv.conj_pow` and `LinearEquiv.ker_conj`: conjugation by a semilinear equivalence
  commutes with powers and transports kernels.
* `LinearEquiv.eq_conjRingEquiv_apply_iff`: the conjugate `f ∘ d ∘ f⁻¹` of an endomorphism
  by a semilinear equivalence is the unique endomorphism `e` with `e ∘ f = f ∘ d`; it squares
  to zero when `d` does (`LinearEquiv.conjRingEquiv_apply_comp_self`), and more generally an
  intertwining equivalence makes either endomorphism square to zero exactly when the other does
  (`LinearEquiv.comp_self_eq_zero_iff_of_comp_eq`).
* `LinearEquiv.mulAut_conj_apply_apply` and `LinearEquiv.map_map_mulAut_conj`: the conjugate
  `e g e⁻¹` of a linear automorphism sends `e x` to `e (g x)`, and the image under `e` of a
  submodule `p` to the image under `e` of `g p`.
* `LinearEquiv.toPermHom_smul_coe`: the permutation of the module underlying a linear
  automorphism moves the set underlying a submodule to the set underlying its image.
* `LinearEquiv.smulOfUnit_apply` and `LinearEquiv.smulOfUnit_symm_apply`:
  `LinearEquiv.smulOfUnit u` acts as multiplication by `u`, and its inverse as multiplication
  by `u⁻¹`.
* `LinearEquiv.toLinearMap_smulOfNeZero`: `LinearEquiv.smulOfNeZero K V c hc` is `c • id` as a
  linear map.
* `LinearEquiv.funCongrLeft_toAddMonoidHom`: forgetting linearity in coordinate transport
  gives additive coordinate transport.
* `LinearEquiv.piCongrRightₛₗ`: a family of semilinear equivalences induces a semilinear
  equivalence of dependent function spaces.
-/

public section

namespace LinearEquiv

section PiCongrRight

variable {R S : Type*} [Semiring R] [Semiring S] {ι : Type*} {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module S (N i)]
  {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]

/-- A family of semilinear equivalences induces a semilinear equivalence of dependent
function spaces. -/
def piCongrRightₛₗ (e : ∀ i, M i ≃ₛₗ[σ] N i) : (∀ i, M i) ≃ₛₗ[σ] (∀ i, N i) :=
  { AddEquiv.piCongrRight fun i => (e i).toAddEquiv with
    map_smul' := fun r x => by
      ext i
      simp only [AddEquiv.toFun_eq_coe, AddEquiv.piCongrRight_apply, coe_toAddEquiv,
        Pi.smul_apply]
      exact (e i).map_smulₛₗ r (x i) }

/-- Pointwise semilinear transport applies the corresponding equivalence at each coordinate. -/
@[simp]
theorem piCongrRightₛₗ_apply (e : ∀ i, M i ≃ₛₗ[σ] N i) (x : ∀ i, M i) (i : ι) :
    piCongrRightₛₗ e x i = e i (x i) := by
  rfl

/-- Inverse pointwise semilinear transport applies the inverse equivalence at each coordinate. -/
@[simp]
theorem piCongrRightₛₗ_symm_apply (e : ∀ i, M i ≃ₛₗ[σ] N i) (x : ∀ i, N i) (i : ι) :
    (piCongrRightₛₗ e).symm x i = (e i).symm (x i) := by
  rfl

end PiCongrRight

section Coordinates

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] {ι κ : Type*}

/-- The additive homomorphism underlying linear coordinate transport is the one underlying
`AddEquiv.arrowCongr`, with the coordinate equivalence reversed. -/
@[simp]
theorem funCongrLeft_toAddMonoidHom (e : κ ≃ ι) :
    ((funCongrLeft R M e : (ι → M) →ₗ[R] κ → M) : (ι → M) →+ κ → M) =
      (AddEquiv.arrowCongr e.symm (AddEquiv.refl M)) := by
  ext x i
  simp

end Coordinates

section HomCongrRight

variable (k : Type*) {A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
variable {S : Type*} [AddCommMonoid S] [Module A S]
variable {N : Type*} [AddCommMonoid N] [Module A N] [Module k N] [IsScalarTower k A N]
variable {P : Type*} [AddCommMonoid P] [Module A P] [Module k P] [IsScalarTower k A P]

/-- **Isomorphic targets give isomorphic hom spaces.**  An `A`-linear isomorphism `e : N ≃ₗ[A] P`
carries `S →ₗ[A] N` to `S →ₗ[A] P` by postcomposition, `k`-linearly.

This is `LinearEquiv.congrRight` with the auxiliary scalars `k` in place of a commutativity
assumption on `A`: since `A` is not assumed commutative the hom spaces are not `A`-modules, and
`k`, acting on the targets compatibly with `A`, supplies the linear structure instead.  The two
directions are `LinearMap.compRight`. -/
def homCongrRight (e : N ≃ₗ[A] P) : (S →ₗ[A] N) ≃ₗ[k] (S →ₗ[A] P) :=
  LinearEquiv.ofLinearMap (LinearMap.compRight (M := S) k (e : N →ₗ[A] P))
    (LinearMap.compRight (M := S) k (e.symm : P →ₗ[A] N))
    (by ext f s; simp) (by ext f s; simp)

@[simp]
theorem homCongrRight_apply (e : N ≃ₗ[A] P) (f : S →ₗ[A] N) (s : S) :
    homCongrRight k (S := S) e f s = e (f s) :=
  (rfl)

@[simp]
theorem homCongrRight_symm_apply (e : N ≃ₗ[A] P) (f : S →ₗ[A] P) (s : S) :
    (homCongrRight k (S := S) e).symm f s = e.symm (f s) :=
  (rfl)

end HomCongrRight

section CongrLeft

variable {R S M M₂ M₃ : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [Module R M] [Module S M] [SMulCommClass R S M] [Module R M₂] [Module R M₃]

/-- Mathlib's `LinearEquiv.congrLeft M S e` precomposes a linear map with `e.symm`. -/
theorem congrLeft_apply_apply (e : M₂ ≃ₗ[R] M₃) (f : M₂ →ₗ[R] M) (y : M₃) :
    congrLeft M S e f y = f (e.symm y) :=
  (rfl)

/-- The inverse of Mathlib's `LinearEquiv.congrLeft M S e` precomposes a linear map with `e`. -/
theorem congrLeft_symm_apply_apply (e : M₂ ≃ₗ[R] M₃) (f : M₃ →ₗ[R] M) (y : M₂) :
    (congrLeft M S e).symm f y = f (e y) :=
  (rfl)

end CongrLeft

section Precomposition

variable {R P₀ P₁ Q₀ Q₁ : Type*} [Semiring R]
  [AddCommMonoid P₀] [Module R P₀] [AddCommMonoid P₁] [Module R P₁]
  [AddCommMonoid Q₀] [Module R Q₀] [AddCommMonoid Q₁] [Module R Q₁]

/-- An isomorphism of arrows transports the range of precomposition on hom spaces.
The common target and its commuting scalar action are arbitrary; in particular, the target
may be `R` with scalars `Rᵐᵒᵖ`, as for opposite module duals. -/
theorem map_range_lcomp (e₀ : P₀ ≃ₗ[R] Q₀) (e₁ : P₁ ≃ₗ[R] Q₁)
    (S N : Type*) [Semiring S] [AddCommMonoid N] [Module R N] [Module S N]
    [SMulCommClass R S N] {p : P₁ →ₗ[R] P₀} {q : Q₁ →ₗ[R] Q₀}
    (hsquare : e₀.toLinearMap ∘ₗ p = q ∘ₗ e₁.toLinearMap) :
    (LinearMap.range (p.lcomp S N)).map (e₁.congrLeft N S).toLinearMap =
      LinearMap.range (q.lcomp S N) := by
  rw [← LinearMap.range_comp]
  have hcomp :
      (e₁.congrLeft N S).toLinearMap.comp (p.lcomp S N) =
        (q.lcomp S N).comp (e₀.congrLeft N S).toLinearMap := by
    ext φ x
    simp only [LinearMap.comp_apply, LinearMap.lcomp_apply]
    apply congrArg φ
    simpa using congrArg e₀.symm (LinearMap.congr_fun hsquare (e₁.symm x))
  rw [hcomp, LinearEquiv.range_comp]

end Precomposition

section Intertwining

variable {R S M M₂ N N₂ : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid M₂]
  [AddCommMonoid N] [AddCommMonoid N₂] [Module R M] [Module R M₂] [Module S N] [Module S N₂]
  {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- If semilinear equivalences `e : M ≃ N` and `e' : M₂ ≃ N₂` intertwine linear maps
`f : M → M₂` and `g : N → N₂` pointwise (`g (e d) = e' (f d)`), then `e` carries the kernel of
`f` onto the kernel of `g`. For endomorphisms, take `e' = e`. -/
theorem map_ker_of_intertwine
    (e : M ≃ₛₗ[σ] N) (e' : M₂ ≃ₛₗ[σ] N₂) (f : M →ₗ[R] M₂) (g : N →ₗ[S] N₂)
    (h : ∀ d, g (e d) = e' (f d)) :
    Submodule.map (e : M →ₛₗ[σ] N) (LinearMap.ker f) = LinearMap.ker g := by
  ext c
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [h d, hd, map_zero]
  · intro hc
    refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
    have : e' (f (e.symm c)) = 0 := by rw [← h, e.apply_symm_apply, hc]
    exact e'.map_eq_zero_iff.mp this

/-- If semilinear equivalences `e : M ≃ N` and `e' : M₂ ≃ N₂` intertwine linear maps
`f : M → M₂` and `g : N → N₂` pointwise (`g (e d) = e' (f d)`), then `e'` carries the range of
`f` onto the range of `g`. For endomorphisms, take `e' = e`. -/
theorem map_range_of_intertwine
    (e : M ≃ₛₗ[σ] N) (e' : M₂ ≃ₛₗ[σ] N₂) (f : M →ₗ[R] M₂) (g : N →ₗ[S] N₂)
    (h : ∀ d, g (e d) = e' (f d)) :
    Submodule.map (e' : M₂ →ₛₗ[σ] N₂) (LinearMap.range f) = LinearMap.range g := by
  ext c
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨d, ⟨b, rfl⟩, rfl⟩
    exact ⟨e b, h b⟩
  · rintro ⟨b, rfl⟩
    exact ⟨f (e.symm b), ⟨e.symm b, rfl⟩, by rw [← h, e.apply_symm_apply]⟩

/-- The kernel of `e₂ ∘ f ∘ e₁⁻¹` is the image under `e₁` of the kernel of `f`. -/
@[simp]
theorem ker_arrowCongr {S M₁ M₂ N₁ N₂ : Type*} [CommSemiring S] [AddCommMonoid M₁]
    [Module S M₁] [AddCommMonoid M₂] [Module S M₂] [AddCommMonoid N₁] [Module S N₁]
    [AddCommMonoid N₂] [Module S N₂] (e₁ : M₁ ≃ₗ[S] M₂) (e₂ : N₁ ≃ₗ[S] N₂) (f : M₁ →ₗ[S] N₁) :
    LinearMap.ker (e₁.arrowCongr e₂ f) = (LinearMap.ker f).map (e₁ : M₁ →ₗ[S] M₂) :=
  (map_ker_of_intertwine e₁ e₂ f (e₁.arrowCongr e₂ f) fun d ↦ by simp).symm

/-- The range of `e₂ ∘ f ∘ e₁⁻¹` is the image under `e₂` of the range of `f`. -/
@[simp]
theorem range_arrowCongr {S M₁ M₂ N₁ N₂ : Type*} [CommSemiring S] [AddCommMonoid M₁]
    [Module S M₁] [AddCommMonoid M₂] [Module S M₂] [AddCommMonoid N₁] [Module S N₁]
    [AddCommMonoid N₂] [Module S N₂] (e₁ : M₁ ≃ₗ[S] M₂) (e₂ : N₁ ≃ₗ[S] N₂) (f : M₁ →ₗ[S] N₁) :
    LinearMap.range (e₁.arrowCongr e₂ f) = (LinearMap.range f).map (e₂ : N₁ →ₗ[S] N₂) :=
  (map_range_of_intertwine e₁ e₂ f (e₁.arrowCongr e₂ f) fun d ↦ by simp).symm

end Intertwining

section ConjRingEquiv

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module S N] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ]

/-- A semilinear equivalence `f` is a chain map from an endomorphism `d` to its conjugate
`f ∘ d ∘ f⁻¹`. -/
theorem conjRingEquiv_apply_comp (f : M ≃ₛₗ[σ] N) (d : M →ₗ[R] M) :
    f.conjRingEquiv d ∘ₛₗ f.toLinearMap = f.toLinearMap ∘ₛₗ d := by
  ext x
  simp

/-- The conjugate `f ∘ d ∘ f⁻¹` is the unique endomorphism `e` for which the semilinear
equivalence `f` is a chain map from `d` to `e`. -/
theorem eq_conjRingEquiv_apply_iff (f : M ≃ₛₗ[σ] N) (d : M →ₗ[R] M) {e : N →ₗ[S] N} :
    e = f.conjRingEquiv d ↔ e ∘ₛₗ f.toLinearMap = f.toLinearMap ∘ₛₗ d :=
  f.eq_comp_toLinearMap_symm e (f.toLinearMap ∘ₛₗ d)

/-- The conjugate of a square-zero endomorphism by a semilinear equivalence squares to zero. -/
theorem conjRingEquiv_apply_comp_self (f : M ≃ₛₗ[σ] N) {d : M →ₗ[R] M} (hd : d ∘ₗ d = 0) :
    f.conjRingEquiv d ∘ₗ f.conjRingEquiv d = 0 := by
  rw [← Module.End.mul_eq_comp, ← map_mul, Module.End.mul_eq_comp, hd, map_zero]

/-- If a semilinear equivalence `f` intertwines endomorphisms `d` and `e` (`f ∘ d = e ∘ f`), then
`e` squares to zero exactly when `d` does. -/
theorem comp_self_eq_zero_iff_of_comp_eq (f : M ≃ₛₗ[σ] N) {d : M →ₗ[R] M} {e : N →ₗ[S] N}
    (hf : f.toLinearMap ∘ₛₗ d = e ∘ₛₗ f.toLinearMap) : e ∘ₗ e = 0 ↔ d ∘ₗ d = 0 := by
  rw [(f.eq_conjRingEquiv_apply_iff d).mpr hf.symm, ← Module.End.mul_eq_comp, ← map_mul,
    EmbeddingLike.map_eq_zero_iff, Module.End.mul_eq_comp]

/-- The `n`th iterate of conjugation fixes an endomorphism precisely when it commutes
with the `n`th iterate of the semilinear equivalence. -/
theorem conjRingEquiv_iterate_eq_self_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {σ τ : R →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] M)
    (n : ℕ) (f : Module.End R M) : e.conjRingEquiv^[n] f = f ↔ Function.Commute f (e^[n]) := by
  have heval : Function.Semiconj (fun p : Module.End R M × M ↦ p.1 p.2)
      (Prod.map e.conjRingEquiv e) e := fun p ↦ by simp
  have h (x : M) : (e.conjRingEquiv^[n] f) (e^[n] x) = e^[n] (f x) := by
    simpa only [Prod.map_iterate, Prod.map_apply] using heval.iterate_right n (f, x)
  constructor
  · intro hf x
    simpa only [hf] using h x
  · intro hf
    ext y
    obtain ⟨x, rfl⟩ := e.surjective.iterate n y
    exact (h x).trans (hf x).symm

end ConjRingEquiv

section Conj

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module S N] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ]

/-- Over commutative semirings, the ring isomorphism `LinearEquiv.conjRingEquiv` of endomorphism
rings induced by `e` is the semilinear equivalence `LinearEquiv.conj`. This transports results
stated for ring homomorphisms, such as `IsNilpotent.map_exp`, to `e.conj`. -/
theorem conjRingEquiv_apply_eq_conj (e : M ≃ₛₗ[σ] N) (f : Module.End R M) :
    e.conjRingEquiv f = e.conj f :=
  LinearMap.ext fun _ ↦ by simp only [conjRingEquiv_apply_apply, conj_apply_apply]

/-- Conjugation by a semilinear equivalence commutes with powers. -/
@[simp]
theorem conj_pow (e : M ≃ₛₗ[σ] N) (f : Module.End R M) (k : ℕ) :
    e.conj (f ^ k) = e.conj f ^ k :=
  map_pow e.conjRingEquiv f k

/-- Conjugation by a semilinear equivalence `e` carries the kernel of `f` to its image under `e`. -/
@[simp]
theorem ker_conj (e : M ≃ₛₗ[σ] N) (f : Module.End R M) :
    LinearMap.ker (e.conj f) = (LinearMap.ker f).map (e : M →ₛₗ[σ] N) :=
  (map_ker_of_intertwine e e f (e.conj f) fun d => by simp).symm

/-- Conjugation by a semilinear equivalence `e` carries the range of `f` to its image under `e`. -/
@[simp]
theorem range_conj (e : M ≃ₛₗ[σ] N) (f : Module.End R M) :
    LinearMap.range (e.conj f) = (LinearMap.range f).map (e : M →ₛₗ[σ] N) :=
  (map_range_of_intertwine e e f (e.conj f) fun d => by simp).symm

end Conj

section PermHom

open Pointwise

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The permutation of the module underlying a linear automorphism moves the set underlying a
submodule to the set underlying its image. -/
theorem toPermHom_smul_coe (g : M ≃ₗ[R] M) (p : Submodule R M) :
    MulAction.toPermHom (M ≃ₗ[R] M) M g • (p : Set M) = (p.map (g : M →ₗ[R] M) : Set M) := by
  ext x
  simp only [Set.mem_smul_set, SetLike.mem_coe, Submodule.mem_map, MulAction.toPermHom_apply,
    Equiv.Perm.smul_def, MulAction.toPerm_apply, LinearEquiv.smul_def, LinearEquiv.coe_toLinearMap]

end PermHom

section MulAutConj

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The conjugate `e g e⁻¹` of a linear automorphism `g` by a linear automorphism `e` sends
`e x` to `e (g x)`. -/
theorem mulAut_conj_apply_apply (e g : M ≃ₗ[R] M) (x : M) :
    MulAut.conj e g (e x) = e (g x) := by
  rw [MulAut.conj_apply, mul_apply_eq_comp, mul_apply_eq_comp, coe_inv, symm_apply_apply]

/-- The conjugate `e g e⁻¹` maps the image under `e` of a submodule `p` to the image under `e`
of `g p`. -/
theorem map_map_mulAut_conj (e g : M ≃ₗ[R] M) (p : Submodule R M) :
    (p.map (e : M →ₗ[R] M)).map (MulAut.conj e g : M →ₗ[R] M) =
      (p.map (g : M →ₗ[R] M)).map (e : M →ₗ[R] M) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun x ↦ mulAut_conj_apply_apply e g x

end MulAutConj

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Multiplication by a unit of the base ring, evaluated: `LinearEquiv.smulOfUnit u` sends `x` to
`u • x`. -/
@[simp]
theorem smulOfUnit_apply (u : Rˣ) (x : M) : (smulOfUnit u : M ≃ₗ[R] M) x = (u : R) • x :=
  (rfl)

/-- The inverse of multiplication by a unit `u` of the base ring is multiplication by `u⁻¹`. -/
@[simp]
theorem smulOfUnit_symm_apply (u : Rˣ) (x : M) :
    (smulOfUnit u : M ≃ₗ[R] M).symm x = ((u⁻¹ : Rˣ) : R) • x := by
  rw [smulOfUnit, DistribMulAction.toLinearEquiv_symm_apply, Units.smul_def]

/-- Multiplication by a nonzero scalar `c` of a field, as a linear map, is `c • id`. -/
@[simp]
theorem toLinearMap_smulOfNeZero (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (c : K)
    (hc : c ≠ 0) : (smulOfNeZero K V c hc).toLinearMap = c • LinearMap.id :=
  LinearMap.ext fun _ ↦ smulOfNeZero_apply _ _ _ _ _

end LinearEquiv

namespace DistribMulAction

/-- The linear map underlying the equivalence from a group action is the linear action map. -/
@[simp]
theorem toLinearEquiv_toLinearMap {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M] (a : G) :
    (toLinearEquiv R M a).toLinearMap = DistribSMul.toLinearMap R M a := rfl

end DistribMulAction
