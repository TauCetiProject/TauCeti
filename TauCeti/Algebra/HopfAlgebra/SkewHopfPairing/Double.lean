/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct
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
* `SkewHopfPairing.isCompatible_iff_cross` and `Double.cross_rule`: the exchange rule is
  equivalent to the cross rule, through the convolution inverse `(a, b) ↦ φ(a, S b)`.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra

namespace TauCeti

namespace SkewHopfPairing

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] (φ : SkewHopfPairing R A B)

open LeftModuleAlgebra

/-! ### Four-fold coassociativity -/

/-- The four-fold coassociativity used for the exchange rule:
`Σ b₁ ⊗ b₂ ⊗ b₃ ⊗ b₄`, computed by splitting both legs of `Δ b`, or by splitting the right half
of the left leg. -/
private theorem sum_four {b : B} {ι : Type*} (r : Repr R b ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) {ν : ι → Type*} (u : ∀ i, Repr R (r.right i) (ν i))
    {ρ : ∀ i, κ i → Type*} (v : ∀ i j, Repr R ((s i).right j) (ρ i j)) :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, ∑ k ∈ (u i).index,
        (s i).left j ⊗ₜ[R] ((s i).right j ⊗ₜ[R] ((u i).left k ⊗ₜ[R] (u i).right k)) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, ∑ m ∈ (v i j).index,
        (s i).left j ⊗ₜ[R] ((v i j).left m ⊗ₜ[R] ((v i j).right m ⊗ₜ[R] r.right i)) := by
  let w := fun i j ↦ ℛ R ((s i).left j)
  let P₁ : B ⊗[R] (B ⊗[R] B) →ₗ[R] B ⊗[R] (B ⊗[R] (B ⊗[R] B)) :=
    (TensorProduct.assoc R B B (B ⊗[R] B)).toLinearMap ∘ₗ comul.rTensor (B ⊗[R] B)
  have h₁ := congrArg P₁ (Coalgebra.sum_tmul_tmul_eq r s u)
  simp only [P₁, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, ← (s _).eq,
    ← (w _ _).eq, TensorProduct.sum_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul] at h₁
  have h₂ : ∀ i ∈ r.index, ∑ j ∈ (s i).index, ∑ n ∈ (w i j).index,
      (w i j).left n ⊗ₜ[R] ((w i j).right n ⊗ₜ[R] ((s i).right j ⊗ₜ[R] r.right i)) =
      ∑ j ∈ (s i).index, ∑ m ∈ (v i j).index,
        (s i).left j ⊗ₜ[R] ((v i j).left m ⊗ₜ[R] ((v i j).right m ⊗ₜ[R] r.right i)) := by
    intro i _
    have h := congrArg (((TensorProduct.mk R B B).flip (r.right i)).lTensor B |>.lTensor B)
      (Coalgebra.sum_tmul_tmul_eq (s i) (w i) (v i))
    simpa only [map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply] using h
  rw [← Finset.sum_congr rfl h₂, h₁]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- `Δ (Σ b₁ ⊗ b₂) = Σ (b₁ ⊗ b₄) ⊗ (b₂ ⊗ b₃)` in `B ⊗ Bᶜᵒᵖ`, regrouped as
`Σ (b₁ ⊗ b₃) ⊗ Δ(b₂)`. -/
private theorem comul_comulAlgHom {b : B} {ι : Type*} (r : Repr R b ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) :
    comul (R := R) (Coop.comulAlgHom R B b) = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((s i).left j ⊗ₜ[R] Coop.mk (r.right i)) ⊗ₜ[R] Coop.comulAlgHom R B ((s i).right j) := by
  let u := fun i ↦ ℛ R (r.right i)
  let v := fun i j ↦ ℛ R ((s i).right j)
  -- `N (p ⊗ q ⊗ x ⊗ y) = (p ⊗ y) ⊗ (q ⊗ x)`
  let N : B ⊗[R] (B ⊗[R] (B ⊗[R] B)) →ₗ[R] (B ⊗[R] Coop B) ⊗[R] (B ⊗[R] Coop B) :=
    TensorProduct.map ((Coop.linearEquiv R B).symm.toLinearMap.lTensor B)
        ((Coop.linearEquiv R B).symm.toLinearMap.lTensor B) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R B B B B).toLinearMap ∘ₗ
      (TensorProduct.assoc R B B (B ⊗[R] B)).symm.toLinearMap ∘ₗ
      ((TensorProduct.comm R B B).toLinearMap.lTensor B).lTensor B
  have h := congrArg N (sum_four r s u v)
  simp only [N, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    Coop.linearEquiv_symm_apply] at h
  rw [Coop.comulAlgHom_apply r, map_sum]
  simp only [Coop.comulAlgHom_apply (v _ _), TensorProduct.tmul_sum]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ((s i).tmul (u i).coop).eq]
  simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Repr.coop_index, Repr.coop_left,
    Repr.coop_right, Finset.sum_product]

/-! ### The double inside the smash product -/

/-- The representation `Δ(Σ b₁ ⊗ b₂) = Σ (b₁ ⊗ b₃) ⊗ Δ(b₂)` of the coproduct of `Δ b` in
`B ⊗ Bᶜᵒᵖ`. -/
private noncomputable def comulAlgHomRepr {b : B} {ι : Type*} (r : Repr R b ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) :
    Repr R (Coop.comulAlgHom R B b) ((i : ι) × κ i) where
  index := r.index.sigma fun i ↦ (s i).index
  left p := (s p.1).left p.2 ⊗ₜ[R] Coop.mk (r.right p.1)
  right p := Coop.comulAlgHom R B ((s p.1).right p.2)
  eq := by rw [comul_comulAlgHom r s, Finset.sum_sigma]

/-- The exchange rule in the smash product:
`(1 # Δ b)(a # 1) = Σ ((b₁ ⊗ b₃) · a # 1)(1 # Δ b₂)`. -/
private theorem includeH_comulAlgHom_mul_includeA {b : B} {ι : Type*} (r : Repr R b ι)
    {κ : ι → Type*} (s : ∀ i, Repr R (r.left i) (κ i)) (a : A) :
    SmashProduct.includeH (μ := φ.contractBoth) (Coop.comulAlgHom R B b) * SmashProduct.includeA a =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        SmashProduct.includeA (φ.contractBoth.action ((s i).left j ⊗ₜ[R] Coop.mk (r.right i)) a) *
          SmashProduct.includeH (Coop.comulAlgHom R B ((s i).right j)) := by
  rw [SmashProduct.includeH_mul_includeA (comulAlgHomRepr r s)]
  exact Finset.sum_sigma r.index (fun i ↦ (s i).index) _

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
  letI : Neg φ.doubleSubalgebra := ⟨fun x ↦ ⟨-x.val, by
    have h : SmashProduct.includeA (μ := φ.contractBoth) (-1) ∈ φ.doubleSubalgebra :=
      ⟨(-1) ⊗ₜ[R] 1, by rw [toSmash_tmul, map_one, map_one, mul_one]⟩
    simpa using mul_mem h x.property⟩⟩
  letI : Ring φ.doubleSubalgebra :=
    { (inferInstance : Semiring φ.doubleSubalgebra) with
      zsmul := zsmulRec
      neg_add_cancel := fun x ↦ Subtype.ext (neg_add_cancel (x.val :
        LeftModuleAlgebra.SmashProduct φ.contractBoth)) }
  inferInstanceAs (Ring φ.doubleSubalgebra)

/-- The underlying `R`-module of the double is `A ⊗ B`. -/
noncomputable def linearEquivTensor : Double φ ≃ₗ[R] A ⊗[R] B :=
  φ.doubleSubalgebra.toSubmoduleEquiv.symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (Submodule.toSubalgebra_toSubmodule _ _ _) ≪≫ₗ
      (LinearEquiv.ofInjective φ.toSmash φ.toSmash_injective).symm

variable {φ}

private theorem val_linearEquivTensor_symm (x : A ⊗[R] B) :
    (((linearEquivTensor φ).symm x : Double φ) : φ.doubleSubalgebra).val = φ.toSmash x :=
  rfl

private theorem val_mul (x y : Double φ) :
    ((x * y : Double φ) : φ.doubleSubalgebra).val =
      (x : φ.doubleSubalgebra).val * (y : φ.doubleSubalgebra).val :=
  rfl

/-- The element `a ⊗ b` of the double. -/
noncomputable def pure (a : A) (b : B) : Double φ :=
  (linearEquivTensor φ).symm (a ⊗ₜ[R] b)

private theorem val_pure (a : A) (b : B) :
    ((pure a b : Double φ) : φ.doubleSubalgebra).val = φ.toSmash (a ⊗ₜ[R] b) :=
  val_linearEquivTensor_symm _

@[simp]
theorem linearEquivTensor_pure (a : A) (b : B) :
    linearEquivTensor φ (pure a b) = a ⊗ₜ[R] b :=
  (linearEquivTensor φ).apply_symm_apply _

@[simp]
theorem linearEquivTensor_symm_tmul (a : A) (b : B) :
    (linearEquivTensor φ).symm (a ⊗ₜ[R] b) = pure a b :=
  (rfl)

/-- The algebra map `a ↦ a ⊗ 1`. -/
noncomputable def includeA : A →ₐ[R] Double φ :=
  (SmashProduct.includeA (μ := φ.contractBoth)).codRestrict φ.doubleSubalgebra fun a ↦
    ⟨a ⊗ₜ[R] 1, by rw [toSmash_tmul, map_one, map_one, mul_one]⟩

/-- The algebra map `b ↦ 1 ⊗ b`. -/
noncomputable def includeB : B →ₐ[R] Double φ :=
  ((SmashProduct.includeH (μ := φ.contractBoth)).comp (Coop.comulAlgHom R B)).codRestrict
    φ.doubleSubalgebra fun b ↦ ⟨1 ⊗ₜ[R] b, by rw [toSmash_tmul, map_one, one_mul]; rfl⟩

private theorem val_includeA (a : A) :
    ((includeA a : Double φ) : φ.doubleSubalgebra).val = SmashProduct.includeA a :=
  AlgHom.coe_codRestrict _ _ _ a

private theorem val_includeB (b : B) :
    ((includeB b : Double φ) : φ.doubleSubalgebra).val =
      SmashProduct.includeH (Coop.comulAlgHom R B b) :=
  AlgHom.coe_codRestrict _ _ _ b

/-- The inclusion of the double in the smash product `A # (B ⊗ Bᶜᵒᵖ)` for
`SkewHopfPairing.contractBoth`, `a ⊗ b ↦ a # Δ b`. -/
noncomputable def toSmashProduct : Double φ →ₐ[R] SmashProduct φ.contractBoth :=
  φ.doubleSubalgebra.val

theorem toSmashProduct_injective : Function.Injective (toSmashProduct (φ := φ)) :=
  Subtype.val_injective

/-- The double is the span of the elements `a # Δ b` in the smash product. -/
theorem toSmashProduct_pure (a : A) (b : B) :
    toSmashProduct (pure (φ := φ) a b) =
      SmashProduct.includeA a * SmashProduct.includeH (Coop.comulAlgHom R B b) := by
  rw [← toSmash_tmul]
  exact val_pure a b

@[simp]
theorem toSmashProduct_includeA (a : A) :
    toSmashProduct (includeA (φ := φ) a) = SmashProduct.includeA a :=
  val_includeA a

@[simp]
theorem toSmashProduct_includeB (b : B) :
    toSmashProduct (includeB (φ := φ) b) = SmashProduct.includeH (Coop.comulAlgHom R B b) :=
  val_includeB b

@[simp]
theorem includeA_mul_includeB (a : A) (b : B) :
    includeA (φ := φ) a * includeB b = pure a b :=
  Subtype.ext <| by rw [val_mul, val_includeA, val_includeB, val_pure, toSmash_tmul]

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


variable (φ C) in
/-- `a ⊗ b ↦ φ(a, b)` in the convolution algebra of linear maps `A ⊗ B → C`. -/
private noncomputable def convPair : WithConv (A ⊗[R] B →ₗ[R] C) :=
  toConv (Algebra.linearMap R C ∘ₗ TensorProduct.lift φ.toLinearMap)

variable (φ C) in
/-- `a ⊗ b ↦ φ(a, S b)` in the convolution algebra of linear maps `A ⊗ B → C`. -/
private noncomputable def convPairAntipode : WithConv (A ⊗[R] B →ₗ[R] C) :=
  toConv (Algebra.linearMap R C ∘ₗ
    TensorProduct.lift (φ.toLinearMap.compl₂ (HopfAlgebra.antipode R)))

/-- `a ⊗ b ↦ f(a) g(b)`. -/
private noncomputable def convAB (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    WithConv (A ⊗[R] B →ₗ[R] C) :=
  toConv (TensorProduct.lift ((LinearMap.mul R C).compl₁₂ f.toLinearMap g.toLinearMap))

/-- `a ⊗ b ↦ g(b) f(a)`. -/
private noncomputable def convBA (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    WithConv (A ⊗[R] B →ₗ[R] C) :=
  toConv (TensorProduct.lift ((LinearMap.mul R C).flip.compl₁₂ f.toLinearMap g.toLinearMap))

private theorem convPairAntipode_mul_convPair : convPairAntipode φ C * convPair φ C = 1 := by
  refine WithConv.ext (TensorProduct.ext' fun a b ↦ ?_)
  rw [((ℛ R a).tmul (ℛ R b)).convMul_apply]
  simp only [convPairAntipode, convPair, Repr.tmul_index, Repr.tmul_left, Repr.tmul_right,
    Finset.sum_product, ofConv_toConv, LinearMap.comp_apply, TensorProduct.lift.tmul,
    LinearMap.compl₂_apply, toLinearMap_apply, Algebra.linearMap_apply, ← map_mul, ← map_sum]
  rw [φ.sum_apply_antipode_mul_apply]
  simp [LinearMap.convOne_apply, mul_comm]

private theorem convPair_mul_convPairAntipode : convPair φ C * convPairAntipode φ C = 1 := by
  refine WithConv.ext (TensorProduct.ext' fun a b ↦ ?_)
  rw [((ℛ R a).tmul (ℛ R b)).convMul_apply]
  simp only [convPairAntipode, convPair, Repr.tmul_index, Repr.tmul_left, Repr.tmul_right,
    Finset.sum_product, ofConv_toConv, LinearMap.comp_apply, TensorProduct.lift.tmul,
    LinearMap.compl₂_apply, toLinearMap_apply, Algebra.linearMap_apply, ← map_mul, ← map_sum]
  rw [φ.sum_apply_mul_apply_antipode]
  simp [LinearMap.convOne_apply, mul_comm]

private theorem mul_algebraMap_mul_algebraMap (x y : C) (c d : R) :
    x * algebraMap R C c * y * algebraMap R C d = x * algebraMap R C (c * d) * y := by
  simp only [map_mul, mul_assoc, Algebra.commutes d y]

private theorem conv_apply_tmul (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A) (b : B) :
    (convPairAntipode φ C * (convAB f g * convPair φ C)) (a ⊗ₜ[R] b) =
      ∑ j ∈ (ℛ R b).index, ∑ l ∈ (ℛ R ((ℛ R b).right j)).index,
        f (φ.contractBoth.action ((ℛ R b).left j ⊗ₜ[R]
          Coop.mk ((ℛ R ((ℛ R b).right j)).right l)) a) *
            g ((ℛ R ((ℛ R b).right j)).left l) := by
  have h : ∀ x y, (convAB f g * convPair φ C) (x ⊗ₜ[R] y) =
      ∑ k ∈ (ℛ R x).index, ∑ l ∈ (ℛ R y).index,
        f ((ℛ R x).left k) * g ((ℛ R y).left l) *
          algebraMap R C (φ ((ℛ R x).right k) ((ℛ R y).right l)) := fun x y ↦ by
    rw [((ℛ R x).tmul (ℛ R y)).convMul_apply]
    simp [convAB, convPair, Finset.sum_product]
  rw [((ℛ R a).tmul (ℛ R b)).convMul_apply]
  simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Finset.sum_product, h]
  simp only [convPairAntipode, ofConv_toConv, LinearMap.comp_apply, TensorProduct.lift.tmul,
    LinearMap.compl₂_apply, toLinearMap_apply, Algebra.linearMap_apply,
    φ.contractBoth_action_tmul_mk (ℛ R a) (fun _ ↦ ℛ R _), map_sum, map_smul, Finset.sum_mul,
    Finset.mul_sum]
  simp only [Algebra.smul_def, ← mul_assoc, Algebra.commutes _ (f _)]
  refine ((Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans
    Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ mul_algebraMap_mul_algebraMap _ _ _ _

private theorem convBA_apply_tmul (f : A →ₐ[R] C) (g : B →ₐ[R] C) (a : A) (b : B) :
    convBA f g (a ⊗ₜ[R] b) = g b * f a := by
  simp [convBA]

private theorem isCompatible_iff_conv {f : A →ₐ[R] C} {g : B →ₐ[R] C} :
    φ.IsCompatible f g ↔ convBA f g = convPairAntipode φ C * (convAB f g * convPair φ C) := by
  refine ⟨fun hc ↦ WithConv.ext (TensorProduct.ext' fun a b ↦ ?_), fun h a b ↦ ?_⟩
  · rw [convBA_apply_tmul, conv_apply_tmul, ← hc.mul_eq_sum_right]
  · rw [compatRHS_eq (ℛ R b) (fun _ ↦ ℛ R _), ← convBA_apply_tmul, ← conv_apply_tmul,
      h]

/-- `Σ φ(a₁, b₁) g(b₂) f(a₂)`, in any representations of `Δ a` and `Δ b`. -/
private theorem convPair_mul_convBA_apply (f : A →ₐ[R] C) (g : B →ₐ[R] C) {a : A} {b : B}
    {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ) :
    (convPair φ C * convBA f g) (a ⊗ₜ[R] b) = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (rb.left j) • (g (rb.right j) * f (ra.right i)) := by
  rw [(ra.tmul rb).convMul_apply]
  simp [convPair, convBA, Finset.sum_product, Algebra.smul_def]

/-- `Σ f(a₁) g(b₁) φ(a₂, b₂)`, in any representations of `Δ a` and `Δ b`. -/
private theorem convAB_mul_convPair_apply (f : A →ₐ[R] C) (g : B →ₐ[R] C) {a : A} {b : B}
    {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ) :
    (convAB f g * convPair φ C) (a ⊗ₜ[R] b) = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.right i) (rb.right j) • (f (ra.left i) * g (rb.left j)) := by
  rw [(ra.tmul rb).convMul_apply]
  simp only [convAB, convPair, Repr.tmul_index, Repr.tmul_left, Repr.tmul_right,
    Finset.sum_product, ofConv_toConv, LinearMap.comp_apply, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply, toLinearMap_apply,
    Algebra.linearMap_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Algebra.smul_def, Algebra.commutes]

/-- A pair of algebra maps is compatible with `φ` exactly when it satisfies the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` (stated in the representations
`ℛ R a`, `ℛ R b`). The two forms are related by the convolution inverse `(a, b) ↦ φ(a, S b)`. -/
theorem isCompatible_iff_cross {f : A →ₐ[R] C} {g : B →ₐ[R] C} :
    φ.IsCompatible f g ↔ ∀ a b, ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R b).index,
        φ ((ℛ R a).left i) ((ℛ R b).left j) • (g ((ℛ R b).right j) * f ((ℛ R a).right i)) =
      ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R b).index,
        φ ((ℛ R a).right i) ((ℛ R b).right j) • (f ((ℛ R a).left i) * g ((ℛ R b).left j)) := by
  have hconv : convBA f g = convPairAntipode φ C * (convAB f g * convPair φ C) ↔
      convPair φ C * convBA f g = convAB f g * convPair φ C := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, ← mul_assoc, convPair_mul_convPairAntipode, one_mul]
    · rw [← one_mul (convBA f g), ← convPairAntipode_mul_convPair, mul_assoc, h]
  rw [isCompatible_iff_conv, hconv]
  refine ⟨fun h a b ↦ ?_, fun h ↦ WithConv.ext (TensorProduct.ext' fun a b ↦ ?_)⟩
  · rw [← convPair_mul_convBA_apply, ← convAB_mul_convPair_apply, h]
  · change (convPair φ C * convBA f g) (a ⊗ₜ[R] b) = (convAB f g * convPair φ C) (a ⊗ₜ[R] b)
    rw [convPair_mul_convBA_apply _ _ (ℛ R a) (ℛ R b),
      convAB_mul_convPair_apply _ _ (ℛ R a) (ℛ R b), h]

/-- The cross rule `Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` for a compatible pair, in
any representations of `Δ a` and `Δ b`. -/
theorem IsCompatible.cross {f : A →ₐ[R] C} {g : B →ₐ[R] C} (hc : φ.IsCompatible f g)
    {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index, φ (ra.left i) (rb.left j) • (g (rb.right j) * f (ra.right i)) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        φ (ra.right i) (rb.right j) • (f (ra.left i) * g (rb.left j)) := by
  rw [← convPair_mul_convBA_apply, ← convAB_mul_convPair_apply,
    convPair_mul_convBA_apply _ _ (ℛ R a) (ℛ R b), convAB_mul_convPair_apply _ _ (ℛ R a) (ℛ R b),
    isCompatible_iff_cross.mp hc]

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

end Double

end SkewHopfPairing

end TauCeti
