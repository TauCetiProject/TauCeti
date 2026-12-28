/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Ring.Idempotent

/-!
# Algebra maps into and out of products

An algebra map `φ : A × C →ₐ[F] B` does not restrict to the first factor on the nose, because
`a ↦ (a, 0)` is not unital and so is not an algebra map.  It does restrict once `φ (1, 0) = 1`:
that hypothesis supplies exactly the missing unitality, and `a ↦ φ (a, 0)` is then an algebra map
`A →ₐ[F] B`.

This is why there is no `AlgHom.inl` upstream to compose with, and what
`AlgHom.prodFirst` provides instead. The file also records the apply lemmas of Mathlib's
`AlgHom.prodMap`.

Since `(1, 0)` and `(0, 1)` have product `0` and sum `1`, a ring homomorphism from a product
`E₁ × E₂` to a semiring without zero divisors sends one of them to `0` and the other to `1`, so it
factors through one of the two projections, and through only one when the target is nontrivial. So
finitely many homomorphisms out of each factor give finitely many out of the product.
Under the same hypothesis, the factorization of an algebra map respects scalars.
In particular, an `R`-algebra map out of `R × R` is a projection followed by the structure map.

In the other direction, when the structure maps of two `R`-algebras `A` and `B` make
`R → A × B` surjective, each structure map is surjective, and when `R → A × B` is bijective it is
an `R`-linear equivalence `R ≃ A × B`.

## Main declarations

* `AlgHom.map_eq_map_fst`: a `φ` with `φ (1, 0) = 1` ignores its second argument.
* `AlgHom.map_zero_one_eq_zero`: such a `φ` kills the second coordinate unit.
* `AlgHom.prodFirst`: the first-coordinate algebra map attached to such a `φ`.
* `AlgHom.prodFirst_comp_fst`: the coordinate map is a factorisation -- precomposing with the first
  projection returns `φ`.
* `AlgHom.prodFirst_surjective_iff`: it is surjective exactly when `φ` is.
* `AlgHom.coe_prodMap`, `AlgHom.prodMap_apply`: `f.prodMap g` acts as `Prod.map f g`.
* `AlgHom.prodEquivIsIdempotentElem`: `R`-algebra maps `R × R →ₐ[R] A` are the idempotents of
  `A`, via `φ ↦ φ (1, 0)`.
* `RingHom.exists_eq_comp_fst_or_snd`: a ring homomorphism out of `E₁ × E₂` factors through a
  projection.
* `RingHom.comp_fst_ne_comp_snd`, `RingHom.disjoint_image_comp_fst_image_comp_snd`,
  `RingHom.comp_fst_mem_union_iff`, `RingHom.comp_snd_mem_union_iff`: over a nontrivial target it
  factors through only one.
* `RingHom.instFiniteProd`: finitely many homomorphisms out of each factor give finitely many out of
  the product.
* `AlgHom.exists_eq_comp_fst_or_snd`: an algebra map out of a product factors through a
  projection when the target has no zero divisors.
* `AlgHom.eq_ofId_comp_fst_or_snd`: under the same hypothesis, an `R`-algebra map out of
  `R × R` is a projection followed by the structure map.
* `RingHom.map_algebraMap_of_forall_eq_swap`: a ring endomorphism of `A × A` acting as the swap
  fixes the image of the scalars.
* `Algebra.algebraMap_surjective_fst_of_surjective_prod` and
  `Algebra.algebraMap_surjective_snd_of_surjective_prod`: if `R → A × B` is surjective, so are
  `R → A` and `R → B`.
* `Algebra.linearEquivProdOfBijective`: if `R → A × B` is bijective, the `R`-linear equivalence
  `R ≃ A × B`.
-/

public section

namespace AlgHom

section Semiring

variable {F A C B : Type*} [CommSemiring F] [Semiring A] [Algebra F A] [Semiring C] [Algebra F C]
  [Semiring B] [Algebra F B]

/-- **`φ` ignores its second argument**, once `φ (1, 0) = 1`: right multiplication by `(1, 0)`
zeroes the second coordinate, and `φ` sends it to `1`. -/
theorem map_eq_map_fst (φ : (A × C) →ₐ[F] B) (hu : φ (1, 0) = 1) (p : A × C) :
    φ p = φ (p.1, 0) := by
  rw [← mul_one (φ p), ← hu, ← map_mul]
  simp [Prod.mul_def]

/-- **The second coordinate unit is killed**, once `φ (1, 0) = 1`. The two coordinate units
annihilate each other in the product, so this holds over an arbitrary semiring and needs no
additive cancellation. -/
@[simp]
theorem map_zero_one_eq_zero (φ : (A × C) →ₐ[F] B) (hu : φ (1, 0) = 1) : φ (0, 1) = 0 := by
  rw [map_eq_map_fst φ hu, Prod.mk_zero_zero, map_zero]

/-- The coordinate map `a ↦ φ (a, 0)` attached to an algebra map out of a product, packaged as an
algebra map once the image of `(1, 0)` is known to be the unit. It is multiplicative and linear for
every `φ`; unitality is exactly the hypothesis.

Note that `a ↦ (a, 0)` is not itself an algebra map -- it does not preserve `1` -- so this cannot
be obtained by composing `φ` with an inclusion. -/
def prodFirst (φ : (A × C) →ₐ[F] B) (hu : φ (1, 0) = 1) : A →ₐ[F] B where
  __ := φ.toNonUnitalAlgHom.comp (NonUnitalAlgHom.inl F A C)
  map_one' := hu
  commutes' r := by
    -- The inherited non-unital hom is `a ↦ φ (a, 0)` by definition; state it so that the
    -- rewrites below can act on `φ`.
    change φ (algebraMap F A r, 0) = algebraMap F B r
    rw [← φ.commutes, map_eq_map_fst φ hu (algebraMap F (A × C) r), Prod.algebraMap_apply]

/-- The first coordinate map is what its name says: `a ↦ φ (a, 0)`. -/
@[simp]
theorem prodFirst_apply (φ : (A × C) →ₐ[F] B) (hu : φ (1, 0) = 1) (a : A) :
    prodFirst φ hu a = φ (a, 0) := (rfl)

/-- **The first coordinate map really is a factorisation of `φ`**: precomposing it with the first
projection returns `φ`. -/
@[simp]
theorem prodFirst_comp_fst (φ : (A × C) →ₐ[F] B) (hu : φ (1, 0) = 1) :
    (prodFirst φ hu).comp (AlgHom.fst F A C) = φ :=
  AlgHom.ext fun p => (map_eq_map_fst φ hu p).symm

/-- **The first coordinate map is surjective exactly when `φ` is**, since `φ` factors through it
along the surjective first projection. -/
theorem prodFirst_surjective_iff (φ : (A × C) →ₐ[F] B) (hu : φ (1, 0) = 1) :
    Function.Surjective (prodFirst φ hu) ↔ Function.Surjective φ := by
  conv_rhs => rw [← prodFirst_comp_fst φ hu, AlgHom.coe_comp]
  exact (Function.Surjective.of_comp_iff _ Prod.fst_surjective).symm

/-- The product map `f.prodMap g` is `Prod.map f g` as a function. -/
@[simp]
theorem coe_prodMap {D : Type*} [Semiring D] [Algebra F D] (f : A →ₐ[F] B) (g : C →ₐ[F] D) :
    ⇑(f.prodMap g) = Prod.map f g :=
  (rfl)

/-- The product map `f.prodMap g` applies `f` and `g` coordinatewise. -/
theorem prodMap_apply {D : Type*} [Semiring D] [Algebra F D] (f : A →ₐ[F] B) (g : C →ₐ[F] D)
    (p : A × C) : f.prodMap g p = (f p.1, g p.2) :=
  (rfl)

end Semiring

section Idempotent

variable {R : Type*} [CommSemiring R] (A : Type*) [Ring A] [Algebra R A]

/-- **Algebra maps out of `R × R` are idempotents.** An `R`-algebra map `R × R →ₐ[R] A` is
determined by the idempotent image `e` of `(1, 0)`, and an idempotent `e` gives the algebra map
`(a, b) ↦ a e + b (1 - e)`. -/
noncomputable def prodEquivIsIdempotentElem : (R × R →ₐ[R] A) ≃ {e : A // IsIdempotentElem e} where
  toFun f := ⟨f (1, 0), by rw [IsIdempotentElem, ← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]⟩
  invFun e :=
    { toFun p := algebraMap R A p.1 * e + algebraMap R A p.2 * (1 - e)
      map_one' := by simp
      map_mul' p q := by
        -- The coefficients `algebraMap R A _` are central, and `e`, `1 - e` are orthogonal
        -- idempotents.
        have h₁ : (e : A) * (1 - e) = 0 := e.property.mul_one_sub_self
        have h₂ : (1 - e : A) * e = 0 := e.property.one_sub_mul_self
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, mul_assoc,
          Algebra.left_comm _ q.1, Algebra.left_comm _ q.2, e.property.eq,
          e.property.one_sub.eq, h₁, h₂, mul_zero, add_zero, zero_add]
      map_zero' := by simp
      map_add' p q := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
        exact add_add_add_comm _ _ _ _
      commutes' r := by
        simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        rw [← mul_add, add_sub_cancel, mul_one] }
  left_inv f := by
    ext ⟨a, b⟩
    have hp : ((a, b) : R × R) =
        algebraMap R (R × R) a * (1, 0) + algebraMap R (R × R) b * (0, 1) := by
      ext <;> simp
    have h01 : f (0, 1) = 1 - f (1, 0) := by
      rw [eq_sub_iff_add_eq, ← map_add, ← map_one f]
      congr 1
      ext <;> simp
    -- The round trip evaluates by the definition of the inverse map.
    change algebraMap R A a * f (1, 0) + algebraMap R A b * (1 - f (1, 0)) = f (a, b)
    rw [hp, map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, h01]
  right_inv e := by ext; simp

/-- `AlgHom.prodEquivIsIdempotentElem` sends an algebra map to the image of `(1, 0)`. -/
@[simp]
theorem prodEquivIsIdempotentElem_apply_coe (f : R × R →ₐ[R] A) :
    (prodEquivIsIdempotentElem A f : A) = f (1, 0) :=
  (rfl)

/-- The algebra map attached to an idempotent `e` sends `(a, b)` to `a e + b (1 - e)`. -/
@[simp]
theorem prodEquivIsIdempotentElem_symm_apply_apply (e : {e : A // IsIdempotentElem e}) (p : R × R) :
    (prodEquivIsIdempotentElem A).symm e p =
      algebraMap R A p.1 * e + algebraMap R A p.2 * (1 - e) :=
  (rfl)

end Idempotent

end AlgHom

namespace RingHom

variable {E₁ E₂ K : Type*} [Semiring E₁] [Semiring E₂] [Semiring K]

/-- Precomposition with the first projection is injective on ring homomorphisms. -/
theorem comp_fst_injective :
    Function.Injective fun ψ : E₁ →+* K ↦ ψ.comp (RingHom.fst E₁ E₂) :=
  fun _ _ h ↦ (RingHom.cancel_right Prod.fst_surjective).mp h

/-- Precomposition with the second projection is injective on ring homomorphisms. -/
theorem comp_snd_injective :
    Function.Injective fun ψ : E₂ →+* K ↦ ψ.comp (RingHom.snd E₁ E₂) :=
  fun _ _ h ↦ (RingHom.cancel_right Prod.snd_surjective).mp h

/-- No ring homomorphism from `E₁ × E₂` to a nontrivial semiring factors through both
projections. -/
theorem comp_fst_ne_comp_snd [Nontrivial K] (ψ₁ : E₁ →+* K) (ψ₂ : E₂ →+* K) :
    ψ₁.comp (RingHom.fst E₁ E₂) ≠ ψ₂.comp (RingHom.snd E₁ E₂) := fun h ↦ by
  simpa using congr($h (1, 0))

/-- Homomorphisms factoring through `fst` and homomorphisms factoring through `snd` form disjoint
sets of ring homomorphisms from `E₁ × E₂` to a nontrivial semiring. -/
theorem disjoint_image_comp_fst_image_comp_snd [Nontrivial K] (s₁ : Set (E₁ →+* K))
    (s₂ : Set (E₂ →+* K)) :
    Disjoint ((fun ψ : E₁ →+* K ↦ ψ.comp (RingHom.fst E₁ E₂)) '' s₁)
      ((fun ψ : E₂ →+* K ↦ ψ.comp (RingHom.snd E₁ E₂)) '' s₂) :=
  Set.disjoint_left.mpr fun _ ⟨ψ₁, _, h₁⟩ ⟨ψ₂, _, h₂⟩ ↦
    comp_fst_ne_comp_snd ψ₁ ψ₂ (h₁.trans h₂.symm)

/-- `ψ ∘ fst` lies in the union of the images of `s₁` under `· ∘ fst` and of `s₂` under `· ∘ snd`
exactly when `ψ ∈ s₁`. -/
theorem comp_fst_mem_union_iff [Nontrivial K] {s₁ : Set (E₁ →+* K)} {s₂ : Set (E₂ →+* K)}
    {ψ : E₁ →+* K} :
    ψ.comp (RingHom.fst E₁ E₂) ∈ (fun ψ : E₁ →+* K ↦ ψ.comp (RingHom.fst E₁ E₂)) '' s₁ ∪
      (fun ψ : E₂ →+* K ↦ ψ.comp (RingHom.snd E₁ E₂)) '' s₂ ↔ ψ ∈ s₁ := by
  simp only [Set.mem_union, Set.mem_image, comp_fst_injective.eq_iff, exists_eq_right]
  exact or_iff_left fun ⟨ψ₂, _, h⟩ ↦ comp_fst_ne_comp_snd ψ ψ₂ h.symm

/-- `ψ ∘ snd` lies in the union of the images of `s₁` under `· ∘ fst` and of `s₂` under `· ∘ snd`
exactly when `ψ ∈ s₂`. -/
theorem comp_snd_mem_union_iff [Nontrivial K] {s₁ : Set (E₁ →+* K)} {s₂ : Set (E₂ →+* K)}
    {ψ : E₂ →+* K} :
    ψ.comp (RingHom.snd E₁ E₂) ∈ (fun ψ : E₁ →+* K ↦ ψ.comp (RingHom.fst E₁ E₂)) '' s₁ ∪
      (fun ψ : E₂ →+* K ↦ ψ.comp (RingHom.snd E₁ E₂)) '' s₂ ↔ ψ ∈ s₂ := by
  simp only [Set.mem_union, Set.mem_image, comp_snd_injective.eq_iff, exists_eq_right]
  exact or_iff_right fun ⟨ψ₁, _, h⟩ ↦ comp_fst_ne_comp_snd ψ₁ ψ h

/-- **A ring homomorphism from a product to a semiring without zero divisors factors through a
projection.** -/
theorem exists_eq_comp_fst_or_snd [NoZeroDivisors K] (φ : E₁ × E₂ →+* K) :
    (∃ ψ : E₁ →+* K, φ = ψ.comp (RingHom.fst E₁ E₂)) ∨
      ∃ ψ : E₂ →+* K, φ = ψ.comp (RingHom.snd E₁ E₂) := by
  -- The images of `(1, 0)` and `(0, 1)` have product `0` and sum `1`, so one is `0` and the other
  -- is `1`. When `φ (1, 0) = 1`, `AlgHom.prodFirst` gives the factorization through `fst`; when
  -- `φ (0, 1) = 1`, the same applies after swapping the factors.
  have hmul : φ (1, 0) * φ (0, 1) = 0 := by
    rw [← map_mul, ← map_zero φ]
    congr 1
    ext <;> simp
  have hadd : φ (1, 0) + φ (0, 1) = 1 := by
    rw [← map_add, ← map_one φ]
    congr 1
    ext <;> simp
  rcases mul_eq_zero.mp hmul with h | h
  · -- `φ (0, 1) = 1`, so `φ ∘ swap` factors through `fst` and `φ` through `snd`
    have h1 : φ (0, 1) = 1 := by rwa [h, zero_add] at hadd
    let φ' := (φ.comp (RingEquiv.prodComm (R := E₂) (S := E₁)).toRingHom).toNatAlgHom
    have h1' : φ' (1, 0) = 1 := by simpa [φ'] using h1
    exact .inr ⟨(φ'.prodFirst h1').toRingHom,
      RingHom.ext fun x ↦ by
        -- `φ'` is `φ ∘ swap`, so `φ' x.swap = φ x.swap.swap = φ x`
        have hx : φ' x.swap = φ x := by simp [φ']
        rw [← hx]
        exact (DFunLike.congr_fun (φ'.prodFirst_comp_fst h1') x.swap).symm⟩
  · have h1 : φ (1, 0) = 1 := by rwa [h, add_zero] at hadd
    exact .inl ⟨(φ.toNatAlgHom.prodFirst h1).toRingHom,
      RingHom.ext fun x ↦ (DFunLike.congr_fun (φ.toNatAlgHom.prodFirst_comp_fst h1) x).symm⟩

/-- A product of semirings with finitely many homomorphisms to a semiring without zero divisors has
finitely many. Without the condition on zero divisors this fails: there is one homomorphism from `ℤ`
to `ℕ → ℤ`, while the idempotents of `ℕ → ℤ` give infinitely many from `ℤ × ℤ`. Both finiteness
assumptions are needed: `ℤ[X]` has infinitely many homomorphisms to `ℤ`, and composing them with
the projection gives infinitely many from `ℤ[X] × ℤ` and from `ℤ × ℤ[X]`. -/
instance instFiniteProd [NoZeroDivisors K] [_root_.Finite (E₁ →+* K)]
    [_root_.Finite (E₂ →+* K)] : _root_.Finite (E₁ × E₂ →+* K) :=
  _root_.Finite.of_surjective
    (Sum.elim (fun ψ : E₁ →+* K ↦ ψ.comp (RingHom.fst E₁ E₂))
      (fun ψ : E₂ →+* K ↦ ψ.comp (RingHom.snd E₁ E₂)))
    fun φ : E₁ × E₂ →+* K ↦ by
      rcases φ.exists_eq_comp_fst_or_snd with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
      exacts [⟨.inl ψ, rfl⟩, ⟨.inr ψ, rfl⟩]

/-- A ring endomorphism of `A × A` acting as the swap `(a, b) ↦ (b, a)` fixes the image
`(algebraMap R A r, algebraMap R A r)` of the scalars. -/
theorem map_algebraMap_of_forall_eq_swap {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {σ : A × A →+* A × A} (hσ : ∀ x, σ x = x.swap) (r : R) :
    σ (algebraMap R (A × A) r) = algebraMap R (A × A) r := by
  simp [hσ]

end RingHom

namespace AlgHom

/-- An algebra map from a product to a semiring without zero divisors factors through a projection
as an algebra map. -/
theorem exists_eq_comp_fst_or_snd {F A C B : Type*} [CommSemiring F] [Semiring A]
    [Algebra F A] [Semiring C] [Algebra F C] [Semiring B] [Algebra F B]
    [NoZeroDivisors B] (φ : A × C →ₐ[F] B) :
    (∃ ψ : A →ₐ[F] B, φ = ψ.comp (fst F A C)) ∨
      ∃ ψ : C →ₐ[F] B, φ = ψ.comp (snd F A C) := by
  rcases (φ : A × C →+* B).exists_eq_comp_fst_or_snd with ⟨ψ, h⟩ | ⟨ψ, h⟩ <;>
    [left; right] <;>
    -- Both algebra projections have the corresponding ring projection as their underlying map.
    refine ⟨{ ψ with commutes' := fun r ↦ ?_ }, toRingHom_injective h⟩ <;>
    simpa [h] using DFunLike.congr_fun φ.comp_algebraMap r

/-- Over a target without zero divisors, every algebra map from the split quadratic algebra is a
projection followed by the structure map. -/
theorem eq_ofId_comp_fst_or_snd {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [NoZeroDivisors A] (φ : R × R →ₐ[R] A) :
    φ = (Algebra.ofId R A).comp (AlgHom.fst R R R) ∨
      φ = (Algebra.ofId R A).comp (AlgHom.snd R R R) := by
  rcases φ.exists_eq_comp_fst_or_snd with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;>
    simp [Subsingleton.elim ψ (Algebra.ofId R A)]

end AlgHom

namespace Algebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- If `R → A × B` is surjective, then so is the structure map `R → A`. -/
theorem algebraMap_surjective_fst_of_surjective_prod
    (h : Function.Surjective ((algebraMap R A).prod (algebraMap R B))) :
    Function.Surjective (algebraMap R A) :=
  Prod.fst_surjective.comp h

/-- If `R → A × B` is surjective, then so is the structure map `R → B`. -/
theorem algebraMap_surjective_snd_of_surjective_prod
    (h : Function.Surjective ((algebraMap R A).prod (algebraMap R B))) :
    Function.Surjective (algebraMap R B) :=
  Prod.snd_surjective.comp h

/-- If `R → A × B` is bijective, it is an `R`-linear equivalence `R ≃ A × B`. -/
noncomputable def linearEquivProdOfBijective
    (h : Function.Bijective ((algebraMap R A).prod (algebraMap R B))) : R ≃ₗ[R] A × B :=
  .ofBijective ((Algebra.linearMap R A).prod (Algebra.linearMap R B)) <| by
    have hf : ⇑((Algebra.linearMap R A).prod (Algebra.linearMap R B)) =
        ⇑((algebraMap R A).prod (algebraMap R B)) :=
      funext fun r ↦ by simp [RingHom.prod_apply]
    rwa [hf]

@[simp]
theorem linearEquivProdOfBijective_apply
    (h : Function.Bijective ((algebraMap R A).prod (algebraMap R B))) (r : R) :
    linearEquivProdOfBijective h r = (algebraMap R A r, algebraMap R B r) := by
  simp [linearEquivProdOfBijective, LinearEquiv.ofBijective_apply]

end Algebra
