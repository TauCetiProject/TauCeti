/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing
import TauCeti.Algebra.Coalgebra.Basic

/-!
# The double of a skew-Hopf pairing

Let `φ` be a skew-Hopf pairing of a bialgebra `A` and a Hopf algebra `B`. The double
`D_φ(A, B)` is the algebra with underlying module `A ⊗ B` in which `A ⊗ 1` and `1 ⊗ B` are
subalgebras, `(a ⊗ 1)(1 ⊗ b) = a ⊗ b`, and

`(1 ⊗ b)(a ⊗ 1) = Σ φ(a₁, S b₁) (a₂ ⊗ 1)(1 ⊗ b₂) φ(a₃, b₃)`,

so that `(a ⊗ b)(a' ⊗ b') = Σ a φ(a'₁, S b₁) a'₂ ⊗ b₂ φ(a'₃, b₃) b'` (Heckenberger, §4.1,
Definition 4.5, stated there for his Borel halves). Equivalently, the cross rule
`Σ φ(a₁, b₁) (1 ⊗ b₂)(a₂ ⊗ 1) = Σ (a₁ ⊗ 1)(1 ⊗ b₁) φ(a₂, b₂)` holds.

## Construction

The exchange rule involves both coproducts, so the double is not a smash product of `A` and `B`.
It is, however, a subalgebra of one. The pairing makes `A` a module algebra over `B ⊗ Bᶜᵒᵖ`
(`SkewHopfPairing.contractBoth`), with `(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)`, and the
comultiplication is an algebra map `B → B ⊗ Bᶜᵒᵖ` (`TauCeti.Coop.comulAlgHom`). In the smash product
`A # (B ⊗ Bᶜᵒᵖ)`, the elements `(a # 1)(1 # Δ b) = a # Δ b` span a subalgebra, because
`(1 # Δ b)(a # 1) = Σ ((b₁ ⊗ b₃) · a # 1)(1 # Δ b₂)` by coassociativity. Since `Δ` is split
injective by `id ⊗ ε`, this subalgebra is `A ⊗ B` as a module. The ring axioms are inherited from
the smash product.

## Main definitions and results

* `TauCeti.SkewHopfPairing.Double φ`: the double, an `R`-algebra.
* `Double.linearEquivTensor`: its underlying module is `A ⊗ B`.
* `Double.toSmashProduct`: its embedding in `A # (B ⊗ Bᶜᵒᵖ)`, `a ⊗ b ↦ a # Δ b`
  (`Double.toSmashProduct_pure`).
* `Double.pure a b`, `Double.includeA` and `Double.includeB`, with
  `Double.includeA_mul_includeB` and the exchange rule `Double.includeB_mul_includeA`.
* `SkewHopfPairing.IsCompatible`, `Double.lift` and `Double.liftEquiv`: the universal property,
  under which algebra maps out of the double are pairs of algebra maps out of `A` and `B`
  satisfying the exchange rule.
* `SkewHopfPairing.crossLeft` and `SkewHopfPairing.crossRight`: the two sides of the cross rule for
  algebra maps out of `A` and `B`, as bilinear maps, with their values in any representations of
  `Δ a` and `Δ b` (`crossLeft_apply`, `crossRight_apply`). Here `B` need only be a bialgebra.
* `SkewHopfPairing.isCompatible_iff_crossLeft_eq_crossRight`,
  `SkewHopfPairing.isCompatible_iff_cross` and `Double.cross_rule`: the exchange rule is
  equivalent to the cross rule, through the convolution inverse `SkewHopfPairing.convPairingInv`.
* `SkewHopfPairing.isCompatible_of_subcoalgebra`: compatibility can be checked by the cross rule
  on subcoalgebras generating `A` and `B`.
* `SkewHopfPairing.isCompatible_of_adjoin_eq_top`: compatibility can be checked by the cross rule
  on generators of `A` and `B` whose spans are subcoalgebras.

## Compatibility on generators

To check compatibility on subcoalgebras `M` and `N` generating `A` and `B`, write `F` for the
linear map `a ⊗ b ↦ f(a) g(b)` on the double; `(f, g)` is compatible exactly when `F` is
multiplicative, and `F((a ⊗ 1) x) = f(a) F(x)` and `F(x (1 ⊗ b)) = F(x) g(b)` always hold. The
cross rule on `M × N` gives the exchange rule there, as the legs of the coproducts stay in `M` and
`N`. For generators `u x` of `A` and `v y` of `B` whose spans are subcoalgebras, the cross rule on
the generators extends to the spans by bilinearity. The elements `b` with
`F((1 ⊗ b)(m ⊗ 1)) = g(b) f(m)` for all `m ∈ M` form a subalgebra, since `B ⊗ Bᶜᵒᵖ` preserves `M`;
so do the elements `a` with `F(x (a ⊗ 1)) = F(x) f(a)` for all `x`.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra

namespace TauCeti

namespace SkewHopfPairing

/-! ### The two sides of the cross rule -/

section CrossSides

open WithConv

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B] [Semiring C] [Algebra R C]

/-- `a ⊗ b ↦ f(a) g(b)`. -/
private noncomputable def convAB (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    WithConv (A ⊗[R] B →ₗ[R] C) :=
  WithConv.mulTensor (toConv f.toLinearMap) (toConv g.toLinearMap)

/-- `a ⊗ b ↦ g(b) f(a)`. -/
private noncomputable def convBA (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    WithConv (A ⊗[R] B →ₗ[R] C) :=
  toConv ((WithConv.mulTensor (toConv g.toLinearMap) (toConv f.toLinearMap)).ofConv ∘ₗ
    (TensorProduct.comm R A B).toLinearMap)

private theorem convBA_apply_tmul (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A) (b : B) :
    convBA f g (a ⊗ₜ[R] b) = g b * f a := by
  simp [convBA]

variable (φ : SkewHopfPairing R A B)

/-- The left side `Σ φ(a₁, b₁) g(b₂) f(a₂)` of the cross rule, as a bilinear map. -/
noncomputable def crossLeft (f : A →ₐ[R] C) (g : B →ₐ[R] C) : A →ₗ[R] B →ₗ[R] C :=
  TensorProduct.curry (φ.convPairing C * convBA f g).ofConv

/-- The right side `Σ f(a₁) g(b₁) φ(a₂, b₂)` of the cross rule, as a bilinear map. -/
noncomputable def crossRight (f : A →ₐ[R] C) (g : B →ₐ[R] C) : A →ₗ[R] B →ₗ[R] C :=
  TensorProduct.curry (convAB f g * φ.convPairing C).ofConv

variable {φ}

/-- The left side of the cross rule in any representations of `Δ a` and `Δ b`. -/
theorem crossLeft_apply (f : A →ₐ[R] C) (g : B →ₐ[R] C) {a : A} {b : B} {ι κ : Type*}
    (ra : Repr R a ι) (rb : Repr R b κ) :
    φ.crossLeft f g a b = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (rb.left j) • (g (rb.right j) * f (ra.right i)) := by
  rw [crossLeft, TensorProduct.curry_apply, (ra.tmul rb).convMul_apply]
  simp [convBA, Finset.sum_product, Algebra.smul_def]

/-- The right side of the cross rule in any representations of `Δ a` and `Δ b`. -/
theorem crossRight_apply (f : A →ₐ[R] C) (g : B →ₐ[R] C) {a : A} {b : B} {ι κ : Type*}
    (ra : Repr R a ι) (rb : Repr R b κ) :
    φ.crossRight f g a b = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.right i) (rb.right j) • (f (ra.left i) * g (rb.left j)) := by
  rw [crossRight, TensorProduct.curry_apply, (ra.tmul rb).convMul_apply]
  simp only [convAB, convPairing_apply_tmul, Repr.tmul_index, Repr.tmul_left, Repr.tmul_right,
    Finset.sum_product, WithConv.mulTensor_apply_tmul, AlgHom.toLinearMap_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Algebra.smul_def, Algebra.commutes]

end CrossSides

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] (φ : SkewHopfPairing R A B)

open LeftModuleAlgebra

/-! ### The double inside the smash product -/

/-- The exchange rule in the smash product:
`(1 # Δ b)(a # 1) = Σ ((b₁ ⊗ b₃) · a # 1)(1 # Δ b₂)`. -/
private theorem includeH_comulAlgHom_mul_includeA {b : B} {ι : Type*} (r : Repr R b ι)
    {κ : ι → Type*} (s : ∀ i, Repr R (r.left i) (κ i)) (a : A) :
    SmashProduct.includeH (μ := φ.contractBoth) (Coop.comulAlgHom R B b) * SmashProduct.includeA a =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        SmashProduct.includeA (φ.contractBoth.action ((s i).left j ⊗ₜ[R] Coop.mk (r.right i)) a) *
          SmashProduct.includeH (Coop.comulAlgHom R B ((s i).right j)) := by
  rw [SmashProduct.includeH_mul_includeA (μ := φ.contractBoth) (Coop.comulAlgHomRepr r s),
    Coop.comulAlgHomRepr_index, Finset.sum_sigma]
  simp only [Coop.comulAlgHomRepr_left, Coop.comulAlgHomRepr_right]

/-- The map `a ⊗ b ↦ a # Δ b` into the smash product. -/
private noncomputable def toSmash : A ⊗[R] B →ₗ[R] SmashProduct φ.contractBoth :=
  (SmashProduct.linearEquivTensor φ.contractBoth).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (Coop.comulAlgHom R B).toLinearMap

private theorem toSmash_tmul (a : A) (b : B) :
    φ.toSmash (a ⊗ₜ[R] b) =
      SmashProduct.includeA a * SmashProduct.includeH (Coop.comulAlgHom R B b) := by
  simp [toSmash]

/-- A left inverse of `toSmash`: `a # (x ⊗ z) ↦ ε(z) a ⊗ x`. -/
private noncomputable def ofSmash : SmashProduct φ.contractBoth →ₗ[R] A ⊗[R] B :=
  TensorProduct.map LinearMap.id ((TensorProduct.rid R B).toLinearMap ∘ₗ
      (counit (R := R) (A := Coop B)).lTensor B) ∘ₗ
    (SmashProduct.linearEquivTensor φ.contractBoth).toLinearMap

private theorem ofSmash_toSmash (x : A ⊗[R] B) : φ.ofSmash (φ.toSmash x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    simp [ofSmash, toSmash, Coop.comulAlgHom_apply (ℛ R b), map_sum, sum_smul_counit]

private theorem toSmash_injective : Function.Injective φ.toSmash :=
  Function.LeftInverse.injective φ.ofSmash_toSmash

private theorem toSmash_one : φ.toSmash (1 ⊗ₜ[R] 1) = 1 := by
  rw [toSmash_tmul, map_one, map_one, map_one, one_mul]

private theorem toSmash_mul_mem (x y : A ⊗[R] B) :
    φ.toSmash x * φ.toSmash y ∈ LinearMap.range φ.toSmash := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [map_add, add_mul]; exact add_mem hx hx'
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [map_add, mul_add]; exact add_mem hy hy'
    | tmul a' b' =>
      let r := ℛ R b
      let s := fun i ↦ ℛ R (r.left i)
      refine ⟨∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (a * φ.contractBoth.action ((s i).left j ⊗ₜ[R] Coop.mk (r.right i)) a') ⊗ₜ[R]
          ((s i).right j * b'), ?_⟩
      rw [toSmash_tmul, toSmash_tmul, mul_assoc, ← mul_assoc (SmashProduct.includeH _),
        φ.includeH_comulAlgHom_mul_includeA r s]
      simp only [map_sum, toSmash_tmul, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- The double realised in the smash product `A # (B ⊗ Bᶜᵒᵖ)`: the span of the elements
`a # Δ b`. This is an implementation detail of `SkewHopfPairing.Double`: it is public only
because the instances on `Double` unfold to it, and should be accessed through the `Double`
API. -/
noncomputable def doubleSubalgebra : Subalgebra R (SmashProduct φ.contractBoth) :=
  (LinearMap.range φ.toSmash).toSubalgebra ⟨1 ⊗ₜ[R] 1, φ.toSmash_one⟩ <| by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact φ.toSmash_mul_mem x y

/-- The double `D_φ(A, B)` of a skew-Hopf pairing: the algebra with underlying module `A ⊗ B`
and product `(a ⊗ b)(a' ⊗ b') = Σ a φ(a'₁, S b₁) a'₂ ⊗ b₂ φ(a'₃, b₃) b'`. -/
def Double : Type _ :=
  φ.doubleSubalgebra

namespace Double

noncomputable instance : Semiring (Double φ) :=
  inferInstanceAs (Semiring φ.doubleSubalgebra)

noncomputable instance : Algebra R (Double φ) :=
  inferInstanceAs (Algebra R φ.doubleSubalgebra)

noncomputable instance {R A B : Type*} [CommSemiring R] [Ring A] [Bialgebra R A] [Semiring B]
    [HopfAlgebra R B] (φ : SkewHopfPairing R A B) : Ring (Double φ) :=
  have h : (-1 : SmashProduct φ.contractBoth) ∈ φ.doubleSubalgebra := by
    refine ⟨(-1) ⊗ₜ[R] 1, ?_⟩
    rw [toSmash_tmul, map_one, map_one, mul_one, map_neg, map_one]
  inferInstanceAs (Ring (φ.doubleSubalgebra.toSubsemiring.toSubring h))

/-- The underlying `R`-module of the double is `A ⊗ B`. -/
noncomputable def linearEquivTensor : Double φ ≃ₗ[R] A ⊗[R] B :=
  φ.doubleSubalgebra.toSubmoduleEquiv.symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (Submodule.toSubalgebra_toSubmodule _ _ _) ≪≫ₗ
      (LinearEquiv.ofInjective φ.toSmash φ.toSmash_injective).symm

variable {φ}

private theorem val_linearEquivTensor_symm (x : A ⊗[R] B) :
    (((linearEquivTensor φ).symm x : Double φ) : φ.doubleSubalgebra).val = φ.toSmash x :=
  -- `linearEquivTensor` is a composite of `Subalgebra.toSubmoduleEquiv`, `LinearEquiv.ofEq` and
  -- `LinearEquiv.ofInjective`; each acts as the identity on underlying elements, so the
  -- coercions agree by unfolding these three definitions.
  rfl

/-- The element `a ⊗ b` of the double. -/
noncomputable def pure (a : A) (b : B) : Double φ :=
  (linearEquivTensor φ).symm (a ⊗ₜ[R] b)

@[simp]
theorem linearEquivTensor_pure (a : A) (b : B) :
    linearEquivTensor φ (pure a b) = a ⊗ₜ[R] b :=
  (linearEquivTensor φ).apply_symm_apply _

@[simp]
theorem linearEquivTensor_symm_tmul (a : A) (b : B) :
    (linearEquivTensor φ).symm (a ⊗ₜ[R] b) = pure a b :=
  (rfl)

@[simp]
theorem pure_add_right (a : A) (b b' : B) : pure (φ := φ) a (b + b') = pure a b + pure a b' := by
  simp only [← linearEquivTensor_symm_tmul, TensorProduct.tmul_add, map_add]

@[simp]
theorem pure_add_left (a a' : A) (b : B) : pure (φ := φ) (a + a') b = pure a b + pure a' b := by
  simp only [← linearEquivTensor_symm_tmul, TensorProduct.add_tmul, map_add]

@[simp]
theorem pure_zero_right (a : A) : pure (φ := φ) a (0 : B) = 0 := by
  rw [← linearEquivTensor_symm_tmul, TensorProduct.tmul_zero, map_zero]

@[simp]
theorem pure_zero_left (b : B) : pure (φ := φ) (0 : A) b = 0 := by
  rw [← linearEquivTensor_symm_tmul, TensorProduct.zero_tmul, map_zero]

@[simp]
theorem pure_smul_right (c : R) (a : A) (b : B) : pure (φ := φ) a (c • b) = c • pure a b := by
  rw [← linearEquivTensor_symm_tmul, TensorProduct.tmul_smul, map_smul, linearEquivTensor_symm_tmul]

@[simp]
theorem pure_smul_left (c : R) (a : A) (b : B) : pure (φ := φ) (c • a) b = c • pure a b := by
  rw [← linearEquivTensor_symm_tmul, ← TensorProduct.smul_tmul', map_smul,
    linearEquivTensor_symm_tmul]

/-- The algebra map `a ↦ a ⊗ 1`. -/
noncomputable def includeA : A →ₐ[R] Double φ :=
  (SmashProduct.includeA (μ := φ.contractBoth)).codRestrict φ.doubleSubalgebra fun a ↦
    ⟨a ⊗ₜ[R] 1, by rw [toSmash_tmul, map_one, map_one, mul_one]⟩

/-- The algebra map `b ↦ 1 ⊗ b`. -/
noncomputable def includeB : B →ₐ[R] Double φ :=
  ((SmashProduct.includeH (μ := φ.contractBoth)).comp (Coop.comulAlgHom R B)).codRestrict
    φ.doubleSubalgebra fun b ↦
      ⟨1 ⊗ₜ[R] b, by rw [toSmash_tmul, map_one, one_mul, AlgHom.comp_apply]⟩

/-- The inclusion of the double in the smash product `A # (B ⊗ Bᶜᵒᵖ)` for
`SkewHopfPairing.contractBoth`, `a ⊗ b ↦ a # Δ b`. -/
noncomputable def toSmashProduct : Double φ →ₐ[R] SmashProduct φ.contractBoth :=
  φ.doubleSubalgebra.val

theorem toSmashProduct_injective : Function.Injective (toSmashProduct (φ := φ)) :=
  Subtype.val_injective

/-- The embedding in the smash product sends `a ⊗ b` to `a # Δ b`. -/
@[simp]
theorem toSmashProduct_pure (a : A) (b : B) :
    toSmashProduct (pure (φ := φ) a b) =
      SmashProduct.includeA a * SmashProduct.includeH (Coop.comulAlgHom R B b) := by
  rw [← toSmash_tmul]
  exact val_linearEquivTensor_symm _

@[simp]
theorem toSmashProduct_includeA (a : A) :
    toSmashProduct (includeA (φ := φ) a) = SmashProduct.includeA a :=
  (rfl)

@[simp]
theorem toSmashProduct_includeB (b : B) :
    toSmashProduct (includeB (φ := φ) b) = SmashProduct.includeH (Coop.comulAlgHom R B b) :=
  (rfl)

@[simp]
theorem includeA_mul_includeB (a : A) (b : B) :
    includeA (φ := φ) a * includeB b = pure a b :=
  toSmashProduct_injective <| by
    rw [map_mul, toSmashProduct_includeA, toSmashProduct_includeB, toSmashProduct_pure]

theorem includeA_eq_pure (a : A) : includeA (φ := φ) a = pure a 1 := by
  rw [← includeA_mul_includeB, map_one, mul_one]

theorem includeB_eq_pure (b : B) : includeB (φ := φ) b = pure 1 b := by
  rw [← includeA_mul_includeB, map_one, one_mul]

@[simp]
theorem pure_one_one : pure (φ := φ) 1 1 = 1 := by
  rw [← includeA_mul_includeB, map_one, map_one, one_mul]

/-- The exchange rule `(1 ⊗ b)(a ⊗ 1) = Σ ((b₁ ⊗ b₃) · a ⊗ 1)(1 ⊗ b₂)`, where
`(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)` is `SkewHopfPairing.contractBoth`, for a
representation `r` of `Δ b` and representations `s i` of the coproducts of its left legs. -/
theorem includeB_mul_includeA {b : B} {ι : Type*} (r : Repr R b ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) (a : A) :
    includeB (φ := φ) b * includeA a =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        includeA (φ.contractBoth.action ((s i).left j ⊗ₜ[R] Coop.mk (r.right i)) a) *
          includeB ((s i).right j) := by
  apply toSmashProduct_injective
  simp only [map_mul, map_sum, toSmashProduct_includeA, toSmashProduct_includeB]
  exact φ.includeH_comulAlgHom_mul_includeA r s a

@[simp]
theorem linearEquivTensor_includeA (a : A) :
    linearEquivTensor φ (includeA a) = a ⊗ₜ[R] 1 := by
  rw [includeA_eq_pure, linearEquivTensor_pure]

@[simp]
theorem linearEquivTensor_includeB (b : B) :
    linearEquivTensor φ (includeB b) = 1 ⊗ₜ[R] b := by
  rw [includeB_eq_pure, linearEquivTensor_pure]

@[simp]
theorem linearEquivTensor_one : linearEquivTensor φ 1 = 1 ⊗ₜ[R] 1 := by
  rw [← pure_one_one, linearEquivTensor_pure]

/-- The product `(a ⊗ b)(a' ⊗ b') = Σ a ((b₁ ⊗ b₃) · a') ⊗ b₂ b'`, where
`(x ⊗ z) · a' = Σ φ(a'₁, S x) a'₂ φ(a'₃, z)`, for a representation `r` of `Δ b` and
representations `s i` of the coproducts of its left legs. -/
theorem pure_mul_pure {b : B} {ι : Type*} (r : Repr R b ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) (a a' : A) (b' : B) :
    pure (φ := φ) a b * pure a' b' =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        pure (a * φ.contractBoth.action ((s i).left j ⊗ₜ[R] Coop.mk (r.right i)) a')
          ((s i).right j * b') := by
  rw [← includeA_mul_includeB, ← includeA_mul_includeB, mul_assoc, ← mul_assoc (includeB b),
    includeB_mul_includeA r s]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ← mul_assoc (includeA a), ← map_mul, ← map_mul, includeA_mul_includeB]

/-- Induction on the double: a property of sums of elements `a ⊗ b`. -/
@[elab_as_elim]
theorem inductionOn {motive : Double φ → Prop} (x : Double φ)
    (pure : ∀ a b, motive (pure a b)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  obtain ⟨x, rfl⟩ := (linearEquivTensor φ).symm.surjective x
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact pure a b
  | add x y hx hy => simpa only [map_add] using add _ _ hx hy

/-- Two `R`-linear maps out of the double agree when they agree on the elements `a ⊗ b`. -/
@[ext]
theorem lhom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : Double φ →ₗ[R] M} (h : ∀ a b, f (pure a b) = g (pure a b)) : f = g :=
  (LinearMap.cancel_right (linearEquivTensor φ).symm.surjective).mp <|
    TensorProduct.ext' fun a b ↦ by simpa using h a b

/-! ### Injectivity of the inclusions -/

theorem includeA_injective : Function.Injective (includeA (φ := φ)) := by
  intro a a' h
  have := congrArg ((TensorProduct.rid R A).toLinearMap ∘ₗ (counit (R := R) (A := B)).lTensor A ∘ₗ
    (linearEquivTensor φ).toLinearMap) h
  simpa using this

theorem includeB_injective : Function.Injective (includeB (φ := φ)) := by
  intro b b' h
  have := congrArg ((TensorProduct.lid R B).toLinearMap ∘ₗ (counit (R := R) (A := A)).rTensor B ∘ₗ
    (linearEquivTensor φ).toLinearMap) h
  simpa using this

end Double

/-! ### The universal property -/

variable {C : Type*} [Semiring C] [Algebra R C]

/-- A pair of algebra maps out of `A` and `B` is compatible with `φ` when it satisfies the
exchange rule of the double, `g(b) f(a) = Σ f((b₁ ⊗ b₃) · a) g(b₂)`, where
`(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)` is `SkewHopfPairing.contractBoth`. It is stated through
`(Δ ⊗ id) Δ b = Σ b₁ ⊗ b₂ ⊗ b₃`, without a choice of representation. -/
def IsCompatible (f : A →ₐ[R] C) (g : B →ₐ[R] C) : Prop :=
  ∀ a b, g b * f a = LinearMap.mul' R C (TensorProduct.map
    (f.toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ φ.contractBoth.action.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Coop.linearEquiv R B).symm.toLinearMap) g.toLinearMap
    (TensorProduct.rightComm R B B B ((comul (R := R) (A := B)).rTensor B (comul b))))

variable {φ}

/-- The compatibility relation in any representation `r` of `Δ b` and representations `s i` of
the coproducts of its left legs. -/
theorem IsCompatible.mul_eq_sum {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g)
    {b : B} {ι : Type*} (r : Repr R b ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.left i) (κ i))
    (a : A) :
    g b * f a = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      f (φ.contractBoth.action ((s i).left j ⊗ₜ[R] Coop.mk (r.right i)) a) *
        g ((s i).right j) := by
  rw [hc a b, ← r.eq]
  simp [map_sum, ← (s _).eq, TensorProduct.sum_tmul]

/-- Compatibility is the exchange rule in any family of representations. -/
theorem isCompatible_iff {f : A →ₐ[R] C} {g : B →ₐ[R] C} {ι : B → Type*}
    (r : ∀ b, Repr R b (ι b)) {κ : ∀ b, ι b → Type*}
    (s : ∀ b i, Repr R ((r b).left i) (κ b i)) :
    φ.IsCompatible f g ↔ ∀ a b, g b * f a = ∑ i ∈ (r b).index, ∑ j ∈ (s b i).index,
      f (φ.contractBoth.action ((s b i).left j ⊗ₜ[R] Coop.mk ((r b).right i)) a) *
        g ((s b i).right j) := by
  refine ⟨fun hc a b ↦ hc.mul_eq_sum (r b) (s b) a, fun hc a b ↦ ?_⟩
  rw [hc a b, ← (r b).eq]
  simp [map_sum, ← (s b _).eq, TensorProduct.sum_tmul]

/-- Compatible pairs are stable under postcomposition. -/
theorem IsCompatible.comp {D : Type*} [Semiring D] [Algebra R D] {f : A →ₐ[R] C}
    {g : B →ₐ[R] C} (hc : φ.IsCompatible f g) (h : C →ₐ[R] D) :
    φ.IsCompatible (h.comp f) (h.comp g) :=
  (isCompatible_iff (fun b ↦ ℛ R b) fun b i ↦ ℛ R ((ℛ R b).left i)).mpr fun a b ↦ by
    simp [← map_mul, hc.mul_eq_sum (ℛ R b) (fun i ↦ ℛ R ((ℛ R b).left i)) a, map_sum]

/-! ### The cross rule -/

section CrossRule

open WithConv

/-- The right-hand side of `IsCompatible`, with the coproduct of `b` split on the right. -/
private theorem compatRHS_eq {f : A →ₐ[R] C} {g : B →ₐ[R] C} {b : B} {ι : Type*}
    (r : Repr R b ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) (a : A) :
    LinearMap.mul' R C (TensorProduct.map
      (f.toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ φ.contractBoth.action.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (Coop.linearEquiv R B).symm.toLinearMap) g.toLinearMap
      (TensorProduct.rightComm R B B B ((comul (R := R) (A := B)).rTensor B (comul b)))) =
    ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      f (φ.contractBoth.action (r.left i ⊗ₜ[R] Coop.mk ((s i).right j)) a) *
        g ((s i).left j) := by
  rw [← coassoc_symm_apply, ← r.eq]
  simp [map_sum, ← (s _).eq, TensorProduct.tmul_sum]

/-- The compatibility relation with the coproduct of `b` split on the right:
`g(b) f(a) = Σ f((b₁ ⊗ b₃) · a) g(b₂)`, for a representation `r` of `Δ b` and representations
`s i` of the coproducts of its right legs. -/
theorem IsCompatible.mul_eq_sum_right {f : A →ₐ[R] C} {g : B →ₐ[R] C}
    (hc : φ.IsCompatible f g) {b : B} {ι : Type*} (r : Repr R b ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.right i) (κ i)) (a : A) :
    g b * f a = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      f (φ.contractBoth.action (r.left i ⊗ₜ[R] Coop.mk ((s i).right j)) a) *
        g ((s i).left j) := by
  rw [hc a b, compatRHS_eq r s]

private theorem conv_apply_tmul (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A) (b : B) :
    (φ.convPairingInv C * (convAB f g * φ.convPairing C)) (a ⊗ₜ[R] b) =
      ∑ j ∈ (ℛ R b).index, ∑ l ∈ (ℛ R ((ℛ R b).right j)).index,
        f (φ.contractBoth.action ((ℛ R b).left j ⊗ₜ[R]
          Coop.mk ((ℛ R ((ℛ R b).right j)).right l)) a) *
            g ((ℛ R ((ℛ R b).right j)).left l) := by
  have h : ∀ x y, (convAB f g * φ.convPairing C) (x ⊗ₜ[R] y) =
      ∑ k ∈ (ℛ R x).index, ∑ l ∈ (ℛ R y).index,
        f ((ℛ R x).left k) * g ((ℛ R y).left l) *
          algebraMap R C (φ ((ℛ R x).right k) ((ℛ R y).right l)) := fun x y ↦ by
    simpa only [crossRight, TensorProduct.curry_apply, Algebra.smul_def, Algebra.commutes] using
      crossRight_apply (φ := φ) f g (ℛ R x) (ℛ R y)
  rw [((ℛ R a).tmul (ℛ R b)).convMul_apply]
  simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Finset.sum_product, h]
  simp only [convPairingInv_apply_tmul,
    φ.contractBoth_action_tmul_mk (ℛ R a) (fun _ ↦ ℛ R _), map_sum, map_smul, Finset.sum_mul,
    Finset.mul_sum]
  simp only [Algebra.smul_def, ← mul_assoc, Algebra.commutes _ (f _)]
  -- Both sides are four-fold sums over `i` (`Δ a`), `j` (`Δ b`), `k` (`Δ aᵢ''`) and
  -- `l` (`Δ bⱼ''`). The left side sums in the order `i, j, k, l` and the right side in the order
  -- `j, l, i, k`: swap `k, l` under `i, j`, then `i, j`, then `i, l` under `j`.
  refine ((Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans
    Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans ?_
  -- Termwise, the left side is `f(aᵢₖ') φ(aᵢ', S bⱼ') g(bⱼₗ') φ(aᵢₖ'', bⱼₗ'')`, and the right side
  -- has both scalars in one `algebraMap` before `g(bⱼₗ')`: split that scalar into its two factors
  -- and move `g(bⱼₗ')` past the second one.
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul]; simp only [mul_assoc]; rw [← Algebra.commutes _ (g _)]

private theorem isCompatible_iff_conv {f : A →ₐ[R] C} {g : B →ₐ[R] C} :
    φ.IsCompatible f g ↔ convBA f g = φ.convPairingInv C * (convAB f g * φ.convPairing C) := by
  refine ⟨fun hc ↦ WithConv.ext (TensorProduct.ext' fun a b ↦ ?_), fun h a b ↦ ?_⟩
  · rw [convBA_apply_tmul, conv_apply_tmul, ← hc.mul_eq_sum_right]
  · rw [compatRHS_eq (ℛ R b) (fun _ ↦ ℛ R _), ← convBA_apply_tmul, ← conv_apply_tmul,
      h]

/-- A pair of algebra maps is compatible with `φ` exactly when the two sides of the cross rule
agree. The two forms are related by the convolution inverse `(a, b) ↦ φ(a, S b)`. -/
theorem isCompatible_iff_crossLeft_eq_crossRight {f : A →ₐ[R] C} {g : B →ₐ[R] C} :
    φ.IsCompatible f g ↔ φ.crossLeft f g = φ.crossRight f g := by
  have hconv : convBA f g = φ.convPairingInv C * (convAB f g * φ.convPairing C) ↔
      φ.convPairing C * convBA f g = convAB f g * φ.convPairing C := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, ← mul_assoc, convPairing_mul_convPairingInv, one_mul]
    · rw [← one_mul (convBA f g), ← convPairingInv_mul_convPairing, mul_assoc, h]
  rw [isCompatible_iff_conv, hconv, crossLeft, crossRight, TensorProduct.curry_injective.eq_iff]
  exact WithConv.ofConv_injective.eq_iff.symm

/-- A pair of algebra maps is compatible with `φ` exactly when it satisfies the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` (stated in the representations
`ℛ R a`, `ℛ R b`). -/
theorem isCompatible_iff_cross {f : A →ₐ[R] C} {g : B →ₐ[R] C} :
    φ.IsCompatible f g ↔ ∀ a b, ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R b).index,
        φ ((ℛ R a).left i) ((ℛ R b).left j) • (g ((ℛ R b).right j) * f ((ℛ R a).right i)) =
      ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R b).index,
        φ ((ℛ R a).right i) ((ℛ R b).right j) • (f ((ℛ R a).left i) * g ((ℛ R b).left j)) := by
  rw [isCompatible_iff_crossLeft_eq_crossRight]
  refine ⟨fun h a b ↦ ?_, fun h ↦ LinearMap.ext₂ fun a b ↦ ?_⟩
  · rw [← crossLeft_apply, ← crossRight_apply, h]
  · rw [crossLeft_apply f g (ℛ R a) (ℛ R b), crossRight_apply f g (ℛ R a) (ℛ R b), h]

/-- The cross rule `Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` for a compatible pair, in
any representations of `Δ a` and `Δ b`. -/
theorem IsCompatible.cross {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g)
    {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index, φ (ra.left i) (rb.left j) • (g (rb.right j) * f (ra.right i)) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        φ (ra.right i) (rb.right j) • (f (ra.left i) * g (rb.left j)) := by
  rw [← crossLeft_apply, ← crossRight_apply, isCompatible_iff_crossLeft_eq_crossRight.mp hc]

end CrossRule

namespace Double

/-- The canonical maps into the double are compatible. -/
theorem isCompatible_includeA_includeB : φ.IsCompatible (includeA (φ := φ)) includeB :=
  (isCompatible_iff (fun b ↦ ℛ R b) fun b i ↦ ℛ R ((ℛ R b).left i)).mpr fun a _ ↦
    includeB_mul_includeA _ _ a

/-- The cross rule `Σ φ(a₁, b₁) (1 ⊗ b₂)(a₂ ⊗ 1) = Σ (a₁ ⊗ 1)(1 ⊗ b₁) φ(a₂, b₂)` in the double,
in any representations of `Δ a` and `Δ b`. -/
theorem cross_rule {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        φ (ra.left i) (rb.left j) • (includeB (φ := φ) (rb.right j) * includeA (ra.right i)) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        φ (ra.right i) (rb.right j) • (includeA (ra.left i) * includeB (rb.left j)) :=
  isCompatible_includeA_includeB.cross ra rb

/-- The linear map `a ⊗ b ↦ f(a) g(b)` underlying `Double.lift`. -/
private noncomputable def liftLinear (f : A →ₐ[R] C) (g : B →ₐ[R] C) : Double φ →ₗ[R] C :=
  (convAB f g).ofConv ∘ₗ (linearEquivTensor φ).toLinearMap

private theorem liftLinear_pure (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A) (b : B) :
    liftLinear (φ := φ) f g (pure a b) = f a * g b := by
  simp [liftLinear, convAB]

private theorem liftLinear_mul {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g)
    (x y : Double φ) : liftLinear f g (x * y) = liftLinear f g x * liftLinear f g y := by
  induction x using inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | pure a b =>
    induction y using inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | pure a' b' =>
      let r := ℛ R b
      let s := fun i ↦ ℛ R (r.left i)
      simp only [pure_mul_pure r s, map_sum, liftLinear_pure, map_mul]
      rw [mul_assoc (f a), ← mul_assoc (g b), hc.mul_eq_sum r s]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- The algebra map out of the double determined by a compatible pair: `a ⊗ b ↦ f(a) g(b)`. -/
noncomputable def lift (f : A →ₐ[R] C) (g : B →ₐ[R] C) (hc : φ.IsCompatible f g) :
    Double φ →ₐ[R] C :=
  AlgHom.ofLinearMap (liftLinear f g)
    (by rw [← pure_one_one, liftLinear_pure, map_one, map_one, one_mul])
    (liftLinear_mul hc)

@[simp]
theorem lift_pure {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g) (a : A) (b : B) :
    lift f g hc (pure a b) = f a * g b :=
  liftLinear_pure f g a b

@[simp]
theorem lift_includeA {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g) (a : A) :
    lift f g hc (includeA a) = f a := by
  simp [includeA_eq_pure]

@[simp]
theorem lift_includeB {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g) (b : B) :
    lift f g hc (includeB b) = g b := by
  simp [includeB_eq_pure]

@[simp]
theorem lift_comp_includeA {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g) :
    (lift f g hc).comp includeA = f :=
  AlgHom.ext (lift_includeA hc)

@[simp]
theorem lift_comp_includeB {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g) :
    (lift f g hc).comp includeB = g :=
  AlgHom.ext (lift_includeB hc)

/-- Algebra maps out of the double are determined by their restrictions to `A` and `B`. -/
@[ext]
theorem algHom_ext {f g : Double φ →ₐ[R] C} (hA : f.comp includeA = g.comp includeA)
    (hB : f.comp includeB = g.comp includeB) : f = g := by
  ext x
  induction x using inductionOn with
  | pure a b =>
    rw [← includeA_mul_includeB, map_mul, map_mul]
    exact congr($(congr($hA a)) * $(congr($hB b)))
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Uniqueness in the universal property. -/
theorem lift_unique {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g)
    (F : Double φ →ₐ[R] C) (hA : F.comp includeA = f) (hB : F.comp includeB = g) :
    F = lift f g hc :=
  algHom_ext (by rw [hA, lift_comp_includeA]) (by rw [hB, lift_comp_includeB])

@[simp]
theorem lift_comp_includeA_includeB (F : Double φ →ₐ[R] C) :
    lift (F.comp includeA) (F.comp includeB) (isCompatible_includeA_includeB.comp F) = F :=
  (lift_unique _ F rfl rfl).symm

/-- The universal property of the double: algebra maps out of `D_φ(A, B)` correspond to
compatible pairs of algebra maps out of `A` and `B`. -/
noncomputable def liftEquiv :
    {p : (A →ₐ[R] C) × (B →ₐ[R] C) // φ.IsCompatible p.1 p.2} ≃ (Double φ →ₐ[R] C) where
  toFun p := lift p.val.1 p.val.2 p.property
  invFun F := ⟨(F.comp includeA, F.comp includeB), isCompatible_includeA_includeB.comp F⟩
  left_inv p :=
    Subtype.ext (Prod.ext (lift_comp_includeA p.property) (lift_comp_includeB p.property))
  right_inv := lift_comp_includeA_includeB

@[simp]
theorem liftEquiv_apply (p : {p : (A →ₐ[R] C) × (B →ₐ[R] C) // φ.IsCompatible p.1 p.2}) :
    liftEquiv p = lift p.val.1 p.val.2 p.property :=
  (rfl)

@[simp]
theorem coe_liftEquiv_symm_apply (F : Double φ →ₐ[R] C) :
    ((liftEquiv (φ := φ)).symm F).val = (F.comp includeA, F.comp includeB) :=
  (rfl)

/-! ### Compatibility on generators -/

/-- `F((a ⊗ 1) x) = f(a) F(x)` for the linear map `F(a ⊗ b) = f(a) g(b)`. -/
private theorem liftLinear_includeA_mul (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A)
    (x : Double φ) : liftLinear f g (includeA a * x) = f a * liftLinear f g x := by
  induction x using inductionOn with
  | pure a' b =>
    rw [← includeA_mul_includeB, ← mul_assoc, ← map_mul, includeA_mul_includeB,
      includeA_mul_includeB, liftLinear_pure, liftLinear_pure, map_mul, mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]

/-- `F(x (1 ⊗ b)) = F(x) g(b)` for the linear map `F(a ⊗ b) = f(a) g(b)`. -/
private theorem liftLinear_mul_includeB (f : A →ₐ[R] C) (g : B →ₐ[R] C) (x : Double φ)
    (b : B) : liftLinear f g (x * includeB b) = liftLinear f g x * g b := by
  induction x using inductionOn with
  | pure a b' =>
    rw [← includeA_mul_includeB, mul_assoc, ← map_mul, includeA_mul_includeB,
      includeA_mul_includeB, liftLinear_pure, liftLinear_pure, map_mul, mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]

private theorem liftLinear_includeA (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A) :
    liftLinear (φ := φ) f g (includeA a) = f a := by
  rw [includeA_eq_pure, liftLinear_pure, map_one, mul_one]

private theorem liftLinear_includeB (f : A →ₐ[R] C) (g : B →ₐ[R] C) (b : B) :
    liftLinear (φ := φ) f g (includeB b) = g b := by
  rw [includeB_eq_pure, liftLinear_pure, map_one, one_mul]

/-- `F((1 ⊗ b)(a ⊗ 1))` is the right-hand side of the exchange rule in `IsCompatible`. -/
private theorem liftLinear_includeB_mul_includeA (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A)
    (b : B) :
    liftLinear f g (includeB (φ := φ) b * includeA a) =
      LinearMap.mul' R C (TensorProduct.map
        (f.toLinearMap ∘ₗ LinearMap.applyₗ a ∘ₗ φ.contractBoth.action.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (Coop.linearEquiv R B).symm.toLinearMap) g.toLinearMap
        (TensorProduct.rightComm R B B B ((comul (R := R) (A := B)).rTensor B (comul b)))) := by
  let r := ℛ R b
  let s := fun i ↦ ℛ R (r.left i)
  rw [includeB_mul_includeA r s, ← r.eq]
  simp [map_sum, ← (s _).eq, TensorProduct.sum_tmul, liftLinear_pure]

private theorem isCompatible_iff_liftLinear {f : A →ₐ[R] C} {g : B →ₐ[R] C} :
    φ.IsCompatible f g ↔ ∀ a b, g b * f a = liftLinear f g (includeB (φ := φ) b * includeA a) := by
  simp only [IsCompatible, liftLinear_includeB_mul_includeA]

/-- `F((1 ⊗ b)(a ⊗ 1))` as a convolution product. -/
private theorem liftLinear_includeB_mul_includeA_eq_conv (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A)
    (b : B) :
    liftLinear f g (includeB (φ := φ) b * includeA a) =
      (φ.convPairingInv C * (convAB f g * φ.convPairing C)) (a ⊗ₜ[R] b) := by
  rw [liftLinear_includeB_mul_includeA, conv_apply_tmul,
    compatRHS_eq (ℛ R b) (fun i ↦ ℛ R ((ℛ R b).right i))]

end Double

/-- The cross rule at `a ⊗ b` gives the exchange rule there, provided it holds at the right legs
of representations of `Δ a` and `Δ b`. -/
private theorem convBA_apply_tmul_eq {f : A →ₐ[R] C} {g : B →ₐ[R] C} {a : A} {b : B}
    {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ)
    (h : ∀ i ∈ ra.index, ∀ j ∈ rb.index,
      (φ.convPairing C * convBA f g) (ra.right i ⊗ₜ[R] rb.right j) =
        (convAB f g * φ.convPairing C) (ra.right i ⊗ₜ[R] rb.right j)) :
    convBA f g (a ⊗ₜ[R] b) =
      (φ.convPairingInv C * (convAB f g * φ.convPairing C)) (a ⊗ₜ[R] b) := by
  rw [← one_mul (convBA f g), ← φ.convPairingInv_mul_convPairing C, mul_assoc,
    (ra.tmul rb).convMul_apply, (ra.tmul rb).convMul_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Repr.tmul_index, Finset.mem_product] at hp
  simp only [Repr.tmul_right, h _ hp.1 _ hp.2]

/-- The cross rule on generators `u x`, `v y`, computed in representations `ru x` and `rv y`,
extends to the spans of the generators by bilinearity. -/
private theorem cross_of_mem_span {f : A →ₐ[R] C} {g : B →ₐ[R] C} {α β : Type*} {u : α → A}
    {v : β → B} {ι : α → Type*} (ru : ∀ x, Repr R (u x) (ι x)) {κ : β → Type*}
    (rv : ∀ y, Repr R (v y) (κ y))
    (h : ∀ x y, ∑ i ∈ (ru x).index, ∑ j ∈ (rv y).index,
        φ ((ru x).left i) ((rv y).left j) • (g ((rv y).right j) * f ((ru x).right i)) =
      ∑ i ∈ (ru x).index, ∑ j ∈ (rv y).index,
        φ ((ru x).right i) ((rv y).right j) • (f ((ru x).left i) * g ((rv y).left j)))
    {m : A} (hm : m ∈ Submodule.span R (Set.range u)) {n : B}
    (hn : n ∈ Submodule.span R (Set.range v)) :
    (φ.convPairing C * convBA f g) (m ⊗ₜ[R] n) = (convAB f g * φ.convPairing C) (m ⊗ₜ[R] n) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨x, rfl⟩ := hm
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨y, rfl⟩ := hn
      rw [convPairing_mul_convBA_apply f g (ru x) (rv y),
        convAB_mul_convPairing_apply f g (ru x) (rv y)]
      exact h x y
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add n n' _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | smul c n _ h₁ => simp only [TensorProduct.tmul_smul, map_smul, h₁]
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add m m' _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | smul c m _ h₁ => simp only [← TensorProduct.smul_tmul', map_smul, h₁]

/-- The action of `B ⊗ Bᶜᵒᵖ` on `A` through `φ` preserves every subcoalgebra of `A`. -/
private theorem contractBoth_action_mem (M : Subcoalgebra R A) {m : A} (hm : m ∈ M) (x z : B) :
    φ.contractBoth.action (x ⊗ₜ[R] Coop.mk z) m ∈ M := by
  obtain ⟨r, hr⟩ := M.exists_repr hm
  choose s hs using fun i ↦ M.exists_repr (hr i).2
  rw [φ.contractBoth_action_tmul_mk r s]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (hs i j).1

namespace Double

variable {f : A →ₐ[R] C} {g : B →ₐ[R] C}

/-- If the cross rule holds on `M × N` for subcoalgebras `M` and `N`, then so does the exchange
rule `F((1 ⊗ n)(m ⊗ 1)) = g(n) f(m)`. -/
private theorem liftLinear_includeB_mul_includeA_of_cross {M : Subcoalgebra R A}
    {N : Subcoalgebra R B} (hcross : ∀ m ∈ M, ∀ n ∈ N, (φ.convPairing C * convBA f g) (m ⊗ₜ[R] n) =
      (convAB f g * φ.convPairing C) (m ⊗ₜ[R] n))
    {m : A} (hm : m ∈ M) {n : B} (hn : n ∈ N) :
    liftLinear f g (includeB (φ := φ) n * includeA m) = g n * f m := by
  obtain ⟨rm, hrm⟩ := M.exists_repr hm
  obtain ⟨rn, hrn⟩ := N.exists_repr hn
  rw [liftLinear_includeB_mul_includeA_eq_conv, ← convBA_apply_tmul f g m n]
  exact (convBA_apply_tmul_eq rm rn fun i _ j _ ↦ hcross _ (hrm i).2 _ (hrn j).2).symm

/-- For a subcoalgebra `M` of `A`, the elements `b` with `F((1 ⊗ b)(m ⊗ 1)) = g(b) f(m)` for all
`m ∈ M` form a subalgebra: if they include a generating set of `B`, they are all of `B`. -/
private theorem liftLinear_includeB_mul_includeA_of_adjoin {M : Subcoalgebra R A} {s : Set B}
    (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ b ∈ s, ∀ m ∈ M, liftLinear f g (includeB (φ := φ) b * includeA m) = g b * f m)
    (b : B) : ∀ m ∈ M, liftLinear f g (includeB (φ := φ) b * includeA m) = g b * f m := by
  induction (hs ▸ Algebra.mem_top : b ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
  | mem b hb => exact h b hb
  | algebraMap c =>
    intro m _
    rw [AlgHom.commutes, ← Algebra.smul_def, map_smul, liftLinear_includeA, AlgHom.commutes,
      ← Algebra.smul_def]
  | add b b' _ _ h₁ h₂ =>
    intro m hm
    rw [map_add, add_mul, map_add, h₁ m hm, h₂ m hm, map_add, add_mul]
  | mul b b' _ _ h₁ h₂ =>
    intro m hm
    -- Expand `(1 ⊗ b')(m ⊗ 1) = Σ (mᵢⱼ ⊗ 1)(1 ⊗ bᵢⱼ)` with `mᵢⱼ ∈ M`, and use the rule for `b`
    -- on each `(1 ⊗ b)(mᵢⱼ ⊗ 1)`.
    let r := ℛ R b'
    let s := fun i ↦ ℛ R (r.left i)
    have hb' := h₂ m hm
    rw [includeB_mul_includeA r s, map_sum] at hb'
    simp only [map_sum, includeA_mul_includeB, liftLinear_pure] at hb'
    rw [map_mul (includeB (φ := φ)) b b', mul_assoc, includeB_mul_includeA r s, Finset.mul_sum,
      map_sum, map_mul g, mul_assoc, ← hb', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, liftLinear_mul_includeB, h₁ _ (contractBoth_action_mem M hm _ _), mul_assoc]

/-- The elements `a` with `F(x (a ⊗ 1)) = F(x) f(a)` for all `x` form a subalgebra: if they include
a generating set of `A`, they are all of `A`. -/
private theorem liftLinear_mul_includeA_of_adjoin {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ a ∈ s, ∀ x : Double φ, liftLinear f g (x * includeA a) = liftLinear f g x * f a)
    (a : A) : ∀ x : Double φ, liftLinear f g (x * includeA a) = liftLinear f g x * f a := by
  induction (hs ▸ Algebra.mem_top : a ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap c =>
    intro x
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
      ← Algebra.commutes, ← Algebra.smul_def]
  | add a a' _ _ h₁ h₂ =>
    intro x
    rw [map_add, mul_add, map_add, h₁, h₂, map_add, mul_add]
  | mul a a' _ _ h₁ h₂ =>
    intro x
    rw [map_mul (includeA (φ := φ)) a a', ← mul_assoc, h₂, h₁, map_mul f, mul_assoc]

end Double

/-- **Compatibility can be checked on generating subcoalgebras.** Let `M` and `N` be subcoalgebras
that generate `A` and `B` as algebras. If the cross rule
`Σ φ(m₁, n₁) g(n₂) f(m₂) = Σ f(m₁) g(n₁) φ(m₂, n₂)` holds for all `m ∈ M` and `n ∈ N`, then `f` and
`g` are compatible with `φ`. -/
theorem isCompatible_of_subcoalgebra {f : A →ₐ[R] C} {g : B →ₐ[R] C} {M : Subcoalgebra R A}
    {N : Subcoalgebra R B} (hM : Algebra.adjoin R (M : Set A) = ⊤)
    (hN : Algebra.adjoin R (N : Set B) = ⊤)
    (h : ∀ m ∈ M, ∀ n ∈ N, ∑ i ∈ (ℛ R m).index, ∑ j ∈ (ℛ R n).index,
        φ ((ℛ R m).left i) ((ℛ R n).left j) • (g ((ℛ R n).right j) * f ((ℛ R m).right i)) =
      ∑ i ∈ (ℛ R m).index, ∑ j ∈ (ℛ R n).index,
        φ ((ℛ R m).right i) ((ℛ R n).right j) • (f ((ℛ R m).left i) * g ((ℛ R n).left j))) :
    φ.IsCompatible f g := by
  -- The exchange rule `F((1 ⊗ b)(m ⊗ 1)) = g(b) f(m)` holds for `m ∈ M` and all `b`.
  have hB := Double.liftLinear_includeB_mul_includeA_of_adjoin (φ := φ) (f := f) (M := M) hN
    fun _ hb _ hm ↦ Double.liftLinear_includeB_mul_includeA_of_cross (N := N)
      (fun m hm n hn ↦ (convPairing_mul_convBA_apply f g (ℛ R m) (ℛ R n)).trans
        ((h m hm n hn).trans (convAB_mul_convPairing_apply f g _ _).symm)) hm hb
  -- Hence `F(x (a ⊗ 1)) = F(x) f(a)` for all `x` and `a`.
  have hA := Double.liftLinear_mul_includeA_of_adjoin (φ := φ) (g := g) hM fun a ha x ↦ by
    induction x using Double.inductionOn with
    | pure a' b =>
      rw [← Double.includeA_mul_includeB, mul_assoc, Double.liftLinear_includeA_mul,
        hB b a ha, Double.liftLinear_includeA_mul, Double.liftLinear_includeB, mul_assoc]
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  exact Double.isCompatible_iff_liftLinear.mpr fun a b ↦ by
    rw [hA a, Double.liftLinear_includeB]

/-- **Compatibility can be checked on generators.** Let `u` and `v` generate `A` and `B` as
algebras, and let `ru x` and `rv y` be representations of `Δ (u x)` and `Δ (v y)` whose legs lie
in the spans of the `u x` and of the `v y`, so that these spans are subcoalgebras. If the cross
rule `Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` holds for each `a = u x` and `b = v y`,
computed in these representations, then `f` and `g` are compatible with `φ`. This is
`isCompatible_of_subcoalgebra` for the spans of the generators. -/
theorem isCompatible_of_adjoin_eq_top {f : A →ₐ[R] C} {g : B →ₐ[R] C} {α β : Type*}
    {u : α → A} {v : β → B} (hu : Algebra.adjoin R (Set.range u) = ⊤)
    (hv : Algebra.adjoin R (Set.range v) = ⊤) {ι : α → Type*} (ru : ∀ x, Repr R (u x) (ι x))
    {κ : β → Type*} (rv : ∀ y, Repr R (v y) (κ y))
    (hru : ∀ x, ∀ i ∈ (ru x).index, (ru x).left i ∈ Submodule.span R (Set.range u) ∧
      (ru x).right i ∈ Submodule.span R (Set.range u))
    (hrv : ∀ y, ∀ j ∈ (rv y).index, (rv y).left j ∈ Submodule.span R (Set.range v) ∧
      (rv y).right j ∈ Submodule.span R (Set.range v))
    (h : ∀ x y, ∑ i ∈ (ru x).index, ∑ j ∈ (rv y).index,
        φ ((ru x).left i) ((rv y).left j) • (g ((rv y).right j) * f ((ru x).right i)) =
      ∑ i ∈ (ru x).index, ∑ j ∈ (rv y).index,
        φ ((ru x).right i) ((rv y).right j) • (f ((ru x).left i) * g ((rv y).left j))) :
    φ.IsCompatible f g :=
  isCompatible_of_subcoalgebra
    (M := .ofSubmodule _ fun _ ↦ Subcoalgebra.comul_mem_range_of_mem_span ru hru)
    (N := .ofSubmodule _ fun _ ↦ Subcoalgebra.comul_mem_range_of_mem_span rv hrv)
    (top_unique (hu.symm.le.trans (Algebra.adjoin_mono Submodule.subset_span)))
    (top_unique (hv.symm.le.trans (Algebra.adjoin_mono Submodule.subset_span)))
    fun m hm n hn ↦ (convPairing_mul_convBA_apply f g (ℛ R m) (ℛ R n)).symm.trans
      ((cross_of_mem_span ru rv h hm hn).trans (convAB_mul_convPairing_apply f g _ _))

end SkewHopfPairing

end TauCeti
