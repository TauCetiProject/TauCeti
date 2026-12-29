/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Group.Units.Opposite
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.Algebra.Group.Prod

/-!
# The group of similitudes of an algebra with involution

Let `τ` be an involution of an `R`-algebra `A`, given as an isomorphism `τ : A ≃ₐ[R] Aᵐᵒᵖ`. A
*similitude* of `(A, τ)` is a pair of units `(g, c) ∈ Aˣ × Rˣ` with `τ(g) g = c`. The unit `c` is
the *multiplier*. It is part of the data, because it is determined by `g` only if `Rˣ → Aˣ` is
injective.

The equation says that `(g, c)` is fixed by the endomorphism `(g, c) ↦ (c τ(g)⁻¹, c)` of the group
`Aˣ × Rˣ`, whose square is the identity if that of `τ` is. In this way the similitudes are the fixed
points of an involution of a group of units.

## Main definitions

* `AlgEquiv.similitudes τ`: the group of similitudes, as a subgroup of `Aˣ × Rˣ`.
* `AlgEquiv.similitudeInvolution τ`: the endomorphism `(g, c) ↦ (c τ(g)⁻¹, c)` of `Aˣ × Rˣ`.
* `AlgEquiv.similitudesCongr`: the isomorphism of groups of similitudes given by an isomorphism of
  algebras which commutes with the involutions.
* `AlgEquiv.similitudesBaseChangeMap`: the map from the similitudes of `S ⊗ A` to those of `T ⊗ A`
  given by a homomorphism `S → T`.

## Main results

* `AlgEquiv.mem_similitudes_iff_mul_map`: the equation `g τ(g) = c` is equivalent to `τ(g) g = c`.
* `AlgEquiv.mem_similitudes_iff_similitudeInvolution_eq`: the similitudes are the fixed points of
  `similitudeInvolution`.
* `AlgEquiv.similitudeInvolution_similitudeInvolution`: it is an involution if `τ` is.

## References

* M.-A. Knus, A. Merkurjev, M. Rost, J.-P. Tignol, *The Book of Involutions* (1998), §12.B and §23.
-/

public section

namespace AlgEquiv

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (τ : A ≃ₐ[R] Aᵐᵒᵖ)

/-- The endomorphism `(g, c) ↦ (c τ(g)⁻¹, c)` of the group `Aˣ × Rˣ`, for an involution `τ` of an
`R`-algebra `A`. Its fixed points are the similitudes of `(A, τ)`. -/
def similitudeInvolution : Aˣ × Rˣ →* Aˣ × Rˣ where
  toFun x := (Units.map (algebraMap R A : R →* A) x.2 *
    (Units.opEquiv (Units.map (τ.toAlgHom : A →* Aᵐᵒᵖ) x.1⁻¹)).unop, x.2)
  map_one' := by simp
  map_mul' x y := Prod.ext (Units.ext <| by
    simp [mul_assoc, Algebra.left_comm _ (y.2 : R)]) rfl

/-- The first component of the involution is `c τ(g⁻¹)`. -/
@[simp]
theorem val_fst_similitudeInvolution (x : Aˣ × Rˣ) :
    ((τ.similitudeInvolution x).1 : A) = (x.2 : R) • (τ (x.1⁻¹ : Aˣ)).unop := by
  -- the first component is the product of the units `c` and `τ(g⁻¹)` by definition
  rw [Algebra.smul_def]
  rfl

@[simp]
theorem snd_similitudeInvolution (x : Aˣ × Rˣ) : (τ.similitudeInvolution x).2 = x.2 :=
  (rfl)

/-- The inverse of the first component of the involution is `c⁻¹ τ(g)`. -/
@[simp]
theorem val_inv_fst_similitudeInvolution (x : Aˣ × Rˣ) :
    (((τ.similitudeInvolution x).1⁻¹ : Aˣ) : A) = ((x.2⁻¹ : Rˣ) : R) • (τ x.1).unop := by
  rw [← Prod.fst_inv, ← map_inv, val_fst_similitudeInvolution, Prod.snd_inv, Prod.fst_inv, inv_inv]

/-- If `τ` is an involution, so is `(g, c) ↦ (c τ(g)⁻¹, c)`. -/
theorem similitudeInvolution_similitudeInvolution (hτ : ∀ a, τ (τ a).unop = MulOpposite.op a)
    (x : Aˣ × Rˣ) : τ.similitudeInvolution (τ.similitudeInvolution x) = x := by
  refine Prod.ext (Units.ext ?_) (by simp)
  simp [hτ, smul_smul]

/-- The group of **similitudes** of an algebra `A` with involution `τ`: the pairs of units
`(g, c) ∈ Aˣ × Rˣ` with `τ(g) g = c` (`AlgEquiv.mem_similitudes_iff`). The unit `c` is the
multiplier of the similitude. It is defined as the group of fixed points of
`(g, c) ↦ (c τ(g)⁻¹, c)`. -/
def similitudes : Subgroup (Aˣ × Rˣ) :=
  TauCeti.fixedSubgroup τ.similitudeInvolution

/-- The group of similitudes is the group of fixed points of `similitudeInvolution`. -/
theorem similitudes_eq_fixedSubgroup :
    τ.similitudes = TauCeti.fixedSubgroup τ.similitudeInvolution :=
  (rfl)

variable {τ} {x : Aˣ × Rˣ}

/-- A pair `(g, c)` is a similitude if and only if it is fixed by `(g, c) ↦ (c τ(g)⁻¹, c)`. -/
theorem mem_similitudes_iff_similitudeInvolution_eq :
    x ∈ τ.similitudes ↔ τ.similitudeInvolution x = x := by
  rw [similitudes_eq_fixedSubgroup, TauCeti.mem_fixedSubgroup]

/-- A pair `(g, c)` is a similitude if and only if `τ(g) g = c`. -/
theorem mem_similitudes_iff :
    x ∈ τ.similitudes ↔ (τ x.1).unop * x.1 = algebraMap R A x.2 := by
  have h : (τ x.1).unop * (τ (x.1⁻¹ : Aˣ)).unop = 1 := by simp [← MulOpposite.unop_mul, ← map_mul]
  have h' : (τ (x.1⁻¹ : Aˣ)).unop * (τ x.1).unop = 1 := by
    simp [← MulOpposite.unop_mul, ← map_mul]
  rw [mem_similitudes_iff_similitudeInvolution_eq, Prod.ext_iff, Units.ext_iff,
    val_fst_similitudeInvolution, and_iff_left (snd_similitudeInvolution τ x), Algebra.smul_def]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · calc _ = (τ x.1).unop * (algebraMap R A x.2 * (τ (x.1⁻¹ : Aˣ)).unop) := by rw [hx]
      _ = _ := by rw [Algebra.left_comm, h, mul_one]
  · rw [Algebra.commutes, ← hx, ← mul_assoc, h', one_mul]

/-- A pair `(g, c)` is a similitude if and only if `g τ(g) = c`. -/
theorem mem_similitudes_iff_mul_map :
    x ∈ τ.similitudes ↔ x.1 * (τ x.1).unop = algebraMap R A x.2 := by
  rw [mem_similitudes_iff, ← Units.mul_right_inj x.1, ← mul_assoc, ← Algebra.commutes,
    Units.mul_left_inj]

/-- The multiplier of a similitude is determined by the unit of `A` if `R → A` is injective. -/
theorem similitudes_ext [FaithfulSMul R A] {x y : τ.similitudes} (h : x.val.1 = y.val.1) :
    x = y :=
  Subtype.ext <| Prod.ext h <| Units.ext <| FaithfulSMul.algebraMap_injective R A <| by
    rw [← mem_similitudes_iff.1 x.property, ← mem_similitudes_iff.1 y.property, h]

section Map

variable {R' A' : Type*} [CommSemiring R'] [Semiring A'] [Algebra R' A'] {τ' : A' ≃ₐ[R'] A'ᵐᵒᵖ}

/-- The endomorphism `(g, c) ↦ (c τ(g)⁻¹, c)` commutes with homomorphisms `f : A → A'` of rings
which lie over a homomorphism `φ : R → R'` and commute with the involutions. -/
theorem prodMap_comp_similitudeInvolution (φ : R →+* R') (f : A →+* A')
    (hφ : ∀ r, f (algebraMap R A r) = algebraMap R' A' (φ r))
    (hf : ∀ a, f (τ a).unop = (τ' (f a)).unop) :
    ((Units.map (f : A →* A')).prodMap (Units.map (φ : R →* R'))).comp τ.similitudeInvolution =
      τ'.similitudeInvolution.comp
        ((Units.map (f : A →* A')).prodMap (Units.map (φ : R →* R'))) :=
  MonoidHom.ext fun x ↦
    Prod.ext (Units.ext <| by simp [Algebra.smul_def, hφ, hf, ← map_inv]) (by simp)

/-- An isomorphism `e : A ≃ A'` of algebras which commutes with the involutions gives an isomorphism
of the groups of similitudes, by `(g, c) ↦ (e g, c)`. -/
def similitudesCongr {A' : Type*} [Semiring A'] [Algebra R A'] {τ' : A' ≃ₐ[R] A'ᵐᵒᵖ}
    (e : A ≃ₐ[R] A') (he : ∀ a, e (τ a).unop = (τ' (e a)).unop) :
    τ.similitudes ≃* τ'.similitudes :=
  TauCeti.fixedSubgroupCongr ((Units.mapEquiv e.toMulEquiv).prodCongr (.refl Rˣ)) <| by
    have h : (((Units.mapEquiv e.toMulEquiv).prodCongr (.refl Rˣ) : Aˣ × Rˣ ≃* A'ˣ × Rˣ) :
        Aˣ × Rˣ →* A'ˣ × Rˣ) =
          (Units.map ((e : A →+* A') : A →* A')).prodMap (Units.map (RingHom.id R : R →* R)) := by
      ext <;> simp [MulEquiv.prodCongr_apply]
    rw [h]
    exact prodMap_comp_similitudeInvolution (.id R) (e : A →+* A') (by simp) (by simpa using he)

@[simp]
theorem coe_similitudesCongr {A' : Type*} [Semiring A'] [Algebra R A'] {τ' : A' ≃ₐ[R] A'ᵐᵒᵖ}
    (e : A ≃ₐ[R] A') (he : ∀ a, e (τ a).unop = (τ' (e a)).unop) (x : τ.similitudes) :
    (similitudesCongr e he x : A'ˣ × Rˣ) = (Units.mapEquiv e.toMulEquiv x.val.1, x.val.2) := by
  -- the similitudes are the group of fixed points by definition (`similitudes_eq_fixedSubgroup`)
  refine (TauCeti.coe_fixedSubgroupCongr_apply ..).trans ?_
  rw [MulEquiv.prodCongr_apply, MulEquiv.refl_apply]

@[simp]
theorem coe_similitudesCongr_symm {A' : Type*} [Semiring A'] [Algebra R A'] {τ' : A' ≃ₐ[R] A'ᵐᵒᵖ}
    (e : A ≃ₐ[R] A') (he : ∀ a, e (τ a).unop = (τ' (e a)).unop) (x : τ'.similitudes) :
    ((similitudesCongr e he).symm x : Aˣ × Rˣ) =
      ((Units.mapEquiv e.toMulEquiv).symm x.val.1, x.val.2) := by
  -- the similitudes are the group of fixed points by definition (`similitudes_eq_fixedSubgroup`)
  refine (TauCeti.coe_fixedSubgroupCongr_symm_apply ..).trans ?_
  rw [MulEquiv.prodCongr_symm, MulEquiv.prodCongr_apply, MulEquiv.refl_symm, MulEquiv.refl_apply]

end Map

section BaseChange

open scoped TensorProduct

variable (τ) {S T : Type*} [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T]

/-- The endomorphisms `(g, c) ↦ (c τ(g)⁻¹, c)` for the extensions of scalars of `τ` to `S` and `T`
commute with the maps `(S ⊗ A)ˣ × Sˣ → (T ⊗ A)ˣ × Tˣ` given by homomorphisms `S → T`. -/
theorem prodMap_comp_similitudeInvolution_baseChangeOp (g : S →ₐ[R] T) :
    ((Units.map (Algebra.TensorProduct.map g (.id R A) : S ⊗[R] A →* T ⊗[R] A)).prodMap
        (Units.map (g : S →* T))).comp (τ.baseChangeOp S).similitudeInvolution =
      (τ.baseChangeOp T).similitudeInvolution.comp
        ((Units.map (Algebra.TensorProduct.map g (.id R A) : S ⊗[R] A →* T ⊗[R] A)).prodMap
          (Units.map (g : S →* T))) := by
  have h (z : S ⊗[R] A) : Algebra.TensorProduct.map g (.id R A) (τ.baseChangeOp S z).unop =
      (τ.baseChangeOp T (Algebra.TensorProduct.map g (.id R A) z)).unop := by
    induction z with
    | tmul s a => simp
    | add z z' hz hz' => simp_all
  simpa using prodMap_comp_similitudeInvolution (τ := τ.baseChangeOp S) (τ' := τ.baseChangeOp T)
    (g : S →+* T) (Algebra.TensorProduct.map g (.id R A) : S ⊗[R] A →+* T ⊗[R] A) (by simp)
    (by simpa using h)

/-- A homomorphism `S → T` of `R`-algebras gives a map from the similitudes of `S ⊗ A` to those of
`T ⊗ A`. -/
noncomputable def similitudesBaseChangeMap (g : S →ₐ[R] T) :
    (τ.baseChangeOp S).similitudes →* (τ.baseChangeOp T).similitudes :=
  MonoidHom.fixedSubgroupMap _ (τ.prodMap_comp_similitudeInvolution_baseChangeOp g)

@[simp]
theorem coe_similitudesBaseChangeMap (g : S →ₐ[R] T) (x : (τ.baseChangeOp S).similitudes) :
    (τ.similitudesBaseChangeMap g x : (T ⊗[R] A)ˣ × Tˣ) =
      (Units.map (Algebra.TensorProduct.map g (.id R A) : S ⊗[R] A →* T ⊗[R] A) x.val.1,
        Units.map (g : S →* T) x.val.2) := by
  -- the similitudes are the group of fixed points by definition (`similitudes_eq_fixedSubgroup`)
  refine (MonoidHom.coe_fixedSubgroupMap_apply ..).trans ?_
  rw [MonoidHom.coe_prodMap, Prod.map_apply']

end BaseChange

end AlgEquiv
