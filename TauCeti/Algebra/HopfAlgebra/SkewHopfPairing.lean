/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Coop
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode
import TauCeti.Algebra.Coalgebra.Contraction
import TauCeti.Algebra.Coalgebra.Convolution.TensorProduct
import TauCeti.RingTheory.TensorProduct.NonUnital

/-!
# Skew-Hopf pairings

A skew-Hopf pairing of bialgebras `A` and `B` over `R` is a bilinear form `φ : A × B → R` with

* `φ(1, b) = ε(b)` and `φ(a, 1) = ε(a)`;
* `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)`;
* `φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`.

Equivalently, `φ` is a Hopf pairing of `A` with the co-opposite of `B`. This is the datum along
which the Drinfeld double of `A` and `B` is formed (Heckenberger, §4.1, following Joseph's book).
Heckenberger also lists `φ(S a, b) = φ(a, S⁻¹ b)` among the axioms; the double does not use it,
and it is not required here. For Hopf algebras `A` and `B` it follows from the other axioms when the
antipode of `B` is bijective (`SkewHopfPairing.apply_antipode_left`).

When `B` is a Hopf algebra, `(a, b) ↦ φ(a, S b)` is a two-sided convolution inverse of `φ`
(`SkewHopfPairing.sum_apply_mul_apply_antipode`, `SkewHopfPairing.sum_apply_antipode_mul_apply`).
In the convolution algebra of linear maps `A ⊗ B → C` into any `R`-algebra `C`, this says that
`SkewHopfPairing.convPairing` is invertible with inverse `SkewHopfPairing.convPairingInv`.

Contracting a product in `C ⊗ B` or `A ⊗ C` with an element of `A` or `B` splits along the
coproduct of that element (`SkewHopfPairing.tensorComponent_apply_mul` and
`SkewHopfPairing.tensorComponent_flip_mul`).

The pairing makes `A` a module algebra in two ways, by contracting one leg of the coproduct of
`A` against `B`:

* `b ⇀ a = Σ a₁ φ(a₂, b)`, a module algebra over the co-opposite of `B`
  (`SkewHopfPairing.contractRight`). This is the convolution action
  (`TauCeti.Comodule.convolutionAction`) on the regular comodule `A`, pulled back along the
  algebra map `b ↦ φ(·, b)` into the convolution dual of `A` (`SkewHopfPairing.toConvAlgHom`);
* `b · a = Σ φ(a₁, S b) a₂`, a module algebra over `B` when `B` is a Hopf algebra
  (`SkewHopfPairing.contractLeft`).

The two actions commute, so together they make `A` a module algebra over `B ⊗ Bᶜᵒᵖ`
(`SkewHopfPairing.contractBoth`), with `(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)`. This is the
action through which the double of `A` and `B` embeds in a smash product.

## Main definitions

* `TauCeti.SkewHopfPairing R A B`: skew-Hopf pairings of `A` and `B`.
* `TauCeti.SkewHopfPairing.toConvAlgHom`: the algebra map `b ↦ φ(·, b)` from `B` into the
  convolution algebra of the linear dual of `A`.
* `TauCeti.SkewHopfPairing.convPairing` and `TauCeti.SkewHopfPairing.convPairingInv`: `φ` and
  its convolution inverse `(a, b) ↦ φ(a, S b)` as linear maps `A ⊗ B → C`.
* `TauCeti.SkewHopfPairing.contractRight`, `TauCeti.SkewHopfPairing.contractLeft` and
  `TauCeti.SkewHopfPairing.contractBoth`: the module algebra structures on `A` described above.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra

namespace TauCeti

section

variable (R A B : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B]

/-- A skew-Hopf pairing of bialgebras `A` and `B`: a bilinear form `φ` with
`φ(1, b) = ε(b)`, `φ(a, 1) = ε(a)`, `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)` and
`φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`. -/
structure SkewHopfPairing where
  /-- The underlying bilinear form. -/
  toLinearMap : A →ₗ[R] B →ₗ[R] R
  /-- Pairing with the unit of `A` is the counit of `B`. -/
  one_left : ∀ b, toLinearMap 1 b = counit b
  /-- Pairing with the unit of `B` is the counit of `A`. -/
  one_right : ∀ a, toLinearMap a 1 = counit a
  /-- A product in `A` pairs with the reversed coproduct of `B`. -/
  mul_left : ∀ a a' b, toLinearMap (a * a') b =
    LinearMap.mul' R R (TensorProduct.map (toLinearMap a') (toLinearMap a) (comul b))
  /-- A product in `B` pairs with the coproduct of `A`. -/
  mul_right : ∀ a b b', toLinearMap a (b * b') =
    LinearMap.mul' R R (TensorProduct.map (toLinearMap.flip b) (toLinearMap.flip b') (comul a))

end

namespace SkewHopfPairing

/-- Shared `action_mul` step for both contractions: if `act` contracts one leg of `Δ` against
coefficients `c` that split products via `Δ h`, then `act` satisfies the module-algebra product
law at `h`. -/
private theorem action_mul_of_contraction {R A H ι ι' κ : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [Semiring H] [Bialgebra R H]
    (act : H →ₐ[R] Module.End R A) (c : A → H → R)
    {h : H} (rh : Repr R h κ) {a a' : A}
    {s : Finset ι} {t : Finset ι'} (f g : ι → A) (f' g' : ι' → A)
    (hprod : act h (a * a') = ∑ i ∈ s, ∑ j ∈ t, c (g i * g' j) h • (f i * f' j))
    (ha : ∀ y, act y a = ∑ i ∈ s, c (g i) y • f i)
    (ha' : ∀ y, act y a' = ∑ j ∈ t, c (g' j) y • f' j)
    (hmul : ∀ x x', c (x * x') h = ∑ k ∈ rh.index, c x' (rh.right k) * c x (rh.left k)) :
    act h (a * a') = LinearMap.mul' R A
      (((Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
        (Algebra.TensorProduct.map act act)).comp
          (Bialgebra.comulAlgHom R H) h (a ⊗ₜ[R] a')) := by
  have hrhs : LinearMap.mul' R A
      (((Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
        (Algebra.TensorProduct.map act act)).comp
          (Bialgebra.comulAlgHom R H) h (a ⊗ₜ[R] a')) =
      ∑ k ∈ rh.index, act (rh.left k) a * act (rh.right k) a' := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← rh.eq]
    simp [Module.endTensorEndAlgHom_apply]
  rw [hrhs, hprod]
  simp_rw [hmul, Finset.sum_smul, ha, ha', Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

section Bialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B]

/-- A skew pairing acts as a function into linear forms. -/
instance : FunLike (SkewHopfPairing R A B) A (B →ₗ[R] R) where
  coe φ := φ.toLinearMap
  coe_injective φ ψ h := by
    obtain ⟨φ, _⟩ := φ
    obtain ⟨ψ, _⟩ := ψ
    congr
    exact LinearMap.ext fun a ↦ congrFun h a

/-- A skew pairing is linear in its first argument. -/
instance : LinearMapClass (SkewHopfPairing R A B) R A (B →ₗ[R] R) where
  map_add φ := φ.toLinearMap.map_add
  map_smulₛₗ φ := φ.toLinearMap.map_smul

@[simp]
theorem coe_mk (f : A →ₗ[R] B →ₗ[R] R) (h₁ h₂ h₃ h₄) :
    ⇑(⟨f, h₁, h₂, h₃, h₄⟩ : SkewHopfPairing R A B) = ⇑f :=
  rfl

variable (φ : SkewHopfPairing R A B)

@[simp]
theorem toLinearMap_apply (a : A) : φ.toLinearMap a = φ a :=
  rfl

/-- Two skew-Hopf pairings are equal when they agree on all pairs. -/
@[ext]
theorem ext {ψ : SkewHopfPairing R A B} (h : ∀ a b, φ a b = ψ a b) : φ = ψ :=
  DFunLike.coe_injective (funext fun a ↦ LinearMap.ext (h a))

@[simp]
theorem apply_one_left (b : B) : φ 1 b = counit b :=
  φ.one_left b

@[simp]
theorem apply_one_right (a : A) : φ a 1 = counit a :=
  φ.one_right a

/-- `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)` in any representation of `Δ b`. -/
theorem apply_mul_left {b : B} {ι : Type*} (r : Repr R b ι) (a a' : A) :
    φ (a * a') b = ∑ i ∈ r.index, φ a' (r.left i) * φ a (r.right i) := by
  rw [← toLinearMap_apply, φ.mul_left, ← r.eq]
  simp [map_sum]

/-- `φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')` in any representation of `Δ a`. -/
theorem apply_mul_right {a : A} {ι : Type*} (r : Repr R a ι) (b b' : B) :
    φ a (b * b') = ∑ i ∈ r.index, φ (r.left i) b * φ (r.right i) b' := by
  rw [← toLinearMap_apply, φ.mul_right, ← r.eq]
  simp [map_sum]

/-! ### Contractions of products -/

section Contraction

variable {C : Type*} [NonUnitalNonAssocSemiring C] [Module R C] [SMulCommClass R C C]
  [IsScalarTower R C C]

/-- Contracting a product in `C ⊗ B` with `a` splits along the coproduct of `a`, because
`φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`. -/
theorem tensorComponent_apply_mul {a : A} {ι : Type*} (r : Repr R a ι) (s t : C ⊗[R] B) :
    LinearMap.tensorComponent (φ a) (s * t) = ∑ i ∈ r.index,
      LinearMap.tensorComponent (φ (r.left i)) s * LinearMap.tensorComponent (φ (r.right i)) t :=
  LinearMap.tensorComponent_mul_eq_sum (φ.apply_mul_right r) s t

/-- Contracting a product in `A ⊗ C` with `b` splits along the opposite coproduct of `b`, because
`φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)`. -/
theorem tensorComponent_flip_mul {b : B} {ι : Type*} (r : Repr R b ι) (s t : A ⊗[R] C) :
    LinearMap.tensorComponent (φ.toLinearMap.flip b) (TensorProduct.comm R A C (s * t)) =
      ∑ i ∈ r.index,
        LinearMap.tensorComponent (φ.toLinearMap.flip (r.right i)) (TensorProduct.comm R A C s) *
          LinearMap.tensorComponent (φ.toLinearMap.flip (r.left i))
            (TensorProduct.comm R A C t) := by
  rw [TensorProduct.comm_mul]
  exact LinearMap.tensorComponent_mul_eq_sum (fun a a' ↦ by simp [φ.apply_mul_left r, mul_comm]) _ _

end Contraction

/-! ### Contracting the right leg -/

/-- The pairing as the algebra map `b ↦ φ(·, b)` from `B` into the convolution algebra of the
linear dual of `A`. It is multiplicative because `φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`. -/
noncomputable def toConvAlgHom : B →ₐ[R] WithConv (A →ₗ[R] R) :=
  AlgHom.ofLinearMap
    ((WithConv.linearEquiv R (A →ₗ[R] R)).symm.toLinearMap ∘ₗ φ.toLinearMap.flip)
    (WithConv.ext <| LinearMap.ext fun a ↦ by simp)
    fun b b' ↦ WithConv.ext <| LinearMap.ext fun a ↦ by
      simpa [(ℛ R a).convMul_apply] using φ.apply_mul_right (ℛ R a) b b'

@[simp]
theorem ofConv_toConvAlgHom (b : B) : (φ.toConvAlgHom b).ofConv = φ.toLinearMap.flip b := by
  simp [toConvAlgHom]

private theorem convolutionAction_toConvAlgHom {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    Comodule.convolutionAction (R := R) (C := A) (M := A) (φ.toConvAlgHom b) a =
      ∑ i ∈ r.index, φ (r.right i) b • r.left i := by
  simp [← r.eq, map_sum]

/-- The module algebra structure `b ⇀ a = Σ a₁ φ(a₂, b)` on `A` over the co-opposite of `B`:
the convolution action of `φ(·, b)` on the regular comodule `A`. -/
noncomputable def contractRight : LeftModuleAlgebra R (Coop B) A where
  action := (Comodule.convolutionAction (R := R) (C := A) (M := A)).comp
    (φ.toConvAlgHom.comp (Coop.algEquiv R B).toAlgHom)
  action_one b := by
    induction b with | mk b =>
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def, Coop.counit_apply]
  action_mul b a a' := by
    induction b with | mk b =>
    let ra := ℛ R a
    let ra' := ℛ R a'
    refine action_mul_of_contraction _ (fun x y ↦ φ x y.val) (ℛ R b).coop
      (s := ra.index) (t := ra'.index) ra.left ra.right ra'.left ra'.right ?_ ?_ ?_ (fun x x' ↦ ?_)
    · simpa [Finset.sum_product] using φ.convolutionAction_toConvAlgHom (ra.mul ra') b
    · intro y; simpa using φ.convolutionAction_toConvAlgHom ra y.val
    · intro y; simpa using φ.convolutionAction_toConvAlgHom ra' y.val
    · simpa using φ.apply_mul_left (ℛ R b) x x'

/-- `b ⇀ ·` is the convolution action of `φ(·, b)` on the regular comodule `A`. -/
theorem contractRight_action_eq_convolutionAction (b : B) :
    φ.contractRight.action (Coop.mk b) =
      Comodule.convolutionAction (R := R) (C := A) (M := A) (φ.toConvAlgHom b) := by
  simp [contractRight]

/-- `b ⇀ a = Σ a₁ φ(a₂, b)` in any representation of `Δ a`. -/
theorem contractRight_action {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractRight.action (Coop.mk b) a = ∑ i ∈ r.index, φ (r.right i) b • r.left i := by
  rw [contractRight_action_eq_convolutionAction, φ.convolutionAction_toConvAlgHom r]

/-- `Δ(b ⇀ a) = a₁ ⊗ (b ⇀ a₂)`. -/
theorem comul_contractRight_action (b : B) (a : A) :
    comul (R := R) (φ.contractRight.action (Coop.mk b) a) =
      (φ.contractRight.action (Coop.mk b)).lTensor A (comul a) := by
  have hφ : Comodule.convolutionAction (R := R) (C := A) (M := A) (φ.toConvAlgHom b) =
      Comodule.coactComponent (R := R) (C := A) (φ.toLinearMap.flip b) :=
    LinearMap.ext fun a ↦ by
      rw [Comodule.convolutionAction_apply, Comodule.coactComponent_apply, ofConv_toConvAlgHom]
  have hc : Comodule.coactComponent (R := R) (C := A) (M := A) (φ.toLinearMap.flip b) =
      LinearMap.tensorComponent (φ.toLinearMap.flip b) ∘ₗ comul :=
    LinearMap.ext fun a ↦ by
      rw [Comodule.coactComponent_apply, LinearMap.comp_apply, Comodule.instSelf_coact]
  have h := Comodule.coact_coactComponent (R := R) (C := A) (M := A) (φ.toLinearMap.flip b) a
  rw [Comodule.instSelf_coact, ← hc] at h
  rw [contractRight_action_eq_convolutionAction, hφ, h]

section Conv

variable (C : Type*) [Semiring C] [Algebra R C]

/-- The pairing as the element `a ⊗ b ↦ φ(a, b)` of the convolution algebra of linear maps
`A ⊗ B → C`. -/
noncomputable def convPairing : WithConv (A ⊗[R] B →ₗ[R] C) :=
  WithConv.toConv (Algebra.linearMap R C ∘ₗ TensorProduct.lift φ.toLinearMap)

@[simp]
theorem convPairing_apply_tmul (a : A) (b : B) :
    φ.convPairing C (a ⊗ₜ[R] b) = algebraMap R C (φ a b) := by
  simp [convPairing]

end Conv

end Bialgebra

section Antipode

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] (φ : SkewHopfPairing R A B)

/-! ### Convolution inverse -/

/-- `Σ φ(a₁, b₁) φ(a₂, S b₂) = ε(a) ε(b)`: the form `(a, b) ↦ φ(a, S b)` is a right convolution
inverse of `φ`. -/
theorem sum_apply_mul_apply_antipode {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (rb.left j) * φ (ra.right i) (HopfAlgebra.antipode R (rb.right j)) =
      counit a * counit b := by
  rw [Finset.sum_comm]
  simp_rw [← φ.apply_mul_right ra, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul rb]
  simp [mul_comm]

/-- `Σ φ(a₁, S b₁) φ(a₂, b₂) = ε(a) ε(b)`: the form `(a, b) ↦ φ(a, S b)` is a left convolution
inverse of `φ`. -/
theorem sum_apply_antipode_mul_apply {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (HopfAlgebra.antipode R (rb.left j)) * φ (ra.right i) (rb.right j) =
      counit a * counit b := by
  rw [Finset.sum_comm]
  simp_rw [← φ.apply_mul_right ra, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul rb]
  simp [mul_comm]

section Conv

variable (C : Type*) [Semiring C] [Algebra R C]

/-- The convolution inverse `a ⊗ b ↦ φ(a, S b)` of `SkewHopfPairing.convPairing`. -/
noncomputable def convPairingInv : WithConv (A ⊗[R] B →ₗ[R] C) :=
  WithConv.toConv (Algebra.linearMap R C ∘ₗ
    TensorProduct.lift (φ.toLinearMap.compl₂ (HopfAlgebra.antipode R)))

@[simp]
theorem convPairingInv_apply_tmul (a : A) (b : B) :
    φ.convPairingInv C (a ⊗ₜ[R] b) = algebraMap R C (φ a (HopfAlgebra.antipode R b)) := by
  simp [convPairingInv]

/-- `(a, b) ↦ φ(a, S b)` is a left convolution inverse of `φ`. -/
@[simp]
theorem convPairingInv_mul_convPairing : φ.convPairingInv C * φ.convPairing C = 1 :=
  WithConv.ext <| TensorProduct.ext' fun a b ↦ by
    rw [convPairingInv, convPairing, LinearMap.convMul_toConv_lift_apply_tmul (C := C) _ _ (ℛ R a)
      (ℛ R b)]
    simp only [LinearMap.compl₂_apply, toLinearMap_apply, φ.sum_apply_antipode_mul_apply]
    simp [LinearMap.convOne_apply, mul_comm]

/-- `(a, b) ↦ φ(a, S b)` is a right convolution inverse of `φ`. -/
@[simp]
theorem convPairing_mul_convPairingInv : φ.convPairing C * φ.convPairingInv C = 1 :=
  WithConv.ext <| TensorProduct.ext' fun a b ↦ by
    rw [convPairingInv, convPairing, LinearMap.convMul_toConv_lift_apply_tmul (C := C) _ _ (ℛ R a)
      (ℛ R b)]
    simp only [LinearMap.compl₂_apply, toLinearMap_apply, φ.sum_apply_mul_apply_antipode]
    simp [LinearMap.convOne_apply, mul_comm]

end Conv


/-! ### Contracting the left leg against the antipode -/

/-- The bilinear map `(b, a) ↦ Σ φ(a₁, S b) a₂`. -/
private noncomputable def contractLeftₗ : B →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R (fun b a ↦ TensorProduct.lid R A
      ((φ.toLinearMap.flip (HopfAlgebra.antipode R b)).rTensor A (comul a)))
    (fun b b' a ↦ by simp [LinearMap.rTensor_add])
    (fun c b a ↦ by simp [LinearMap.rTensor_smul])
    (fun b a a' ↦ by simp)
    (fun c b a ↦ by simp)

private theorem contractLeftₗ_def (b : B) (a : A) :
    φ.contractLeftₗ b a = TensorProduct.lid R A
      ((φ.toLinearMap.flip (HopfAlgebra.antipode R b)).rTensor A (comul a)) :=
  rfl

private theorem contractLeftₗ_apply {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractLeftₗ b a = ∑ i ∈ r.index, φ (r.left i) (HopfAlgebra.antipode R b) • r.right i := by
  simp [contractLeftₗ, ← r.eq, map_sum]

private theorem comul_contractLeftₗ (b : B) (a : A) :
    comul (R := R) (φ.contractLeftₗ b a) = (φ.contractLeftₗ b).rTensor A (comul a) :=
  LinearMap.congr_fun (LinearMap.comp_lid_rTensor_of_coassoc (comul (R := R) (A := A))
    (Coalgebra.coassoc_apply (R := R)) (φ.toLinearMap.flip (HopfAlgebra.antipode R b))) a

private theorem contractLeftₗ_mul (b b' : B) :
    φ.contractLeftₗ (b * b') = φ.contractLeftₗ b * φ.contractLeftₗ b' := by
  have hcomp : φ.toLinearMap.flip (HopfAlgebra.antipode R b) ∘ₗ φ.contractLeftₗ b' =
      φ.toLinearMap.flip (HopfAlgebra.antipode R (b * b')) := by
    ext a
    simp [φ.contractLeftₗ_apply (ℛ R a), HopfAlgebra.antipode_mul_antidistrib,
      φ.apply_mul_right (ℛ R a), map_sum]
  ext a
  rw [mul_apply_eq_comp, contractLeftₗ_def, contractLeftₗ_def, comul_contractLeftₗ,
    ← LinearMap.rTensor_comp_apply, hcomp]

private theorem contractLeftₗ_one : φ.contractLeftₗ 1 = 1 := by
  ext a
  simp [φ.contractLeftₗ_apply (ℛ R a), sum_counit_smul]

/-- The module algebra structure `b · a = Σ φ(a₁, S b) a₂` on `A` over `B`. -/
noncomputable def contractLeft : LeftModuleAlgebra R B A where
  action := AlgHom.ofLinearMap φ.contractLeftₗ φ.contractLeftₗ_one φ.contractLeftₗ_mul
  action_one b := by
    simp [contractLeftₗ, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  action_mul b a a' := by
    let ra := ℛ R a
    let ra' := ℛ R a'
    refine action_mul_of_contraction _ (fun x y ↦ φ x (HopfAlgebra.antipode R y)) (ℛ R b)
      (s := ra.index) (t := ra'.index) ra.right ra.left ra'.right ra'.left ?_ ?_ ?_ (fun x x' ↦ ?_)
    · simpa [Finset.sum_product] using φ.contractLeftₗ_apply (ra.mul ra') b
    · intro y; exact φ.contractLeftₗ_apply ra y
    · intro y; exact φ.contractLeftₗ_apply ra' y
    · simpa using φ.apply_mul_left (ℛ R b).antipode x x'

/-- `b · a = Σ φ(a₁, S b) a₂` in any representation of `Δ a`. -/
theorem contractLeft_action {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractLeft.action b a =
      ∑ i ∈ r.index, φ (r.left i) (HopfAlgebra.antipode R b) • r.right i := by
  simp [contractLeft, φ.contractLeftₗ_apply r]

/-- `Δ(b · a) = (b · a₁) ⊗ a₂`. -/
theorem comul_contractLeft_action (b : B) (a : A) :
    comul (R := R) (φ.contractLeft.action b a) =
      (φ.contractLeft.action b).rTensor A (comul a) :=
  φ.comul_contractLeftₗ b a

/-- The two contractions commute. -/
theorem commute_contractLeft_contractRight (x : B) (z : Coop B) :
    Commute (φ.contractLeft.action x) (φ.contractRight.action z) := by
  induction z with | mk z =>
  refine LinearMap.ext fun a ↦ ?_
  simp only [mul_apply_eq_comp, contractLeft, AlgHom.ofLinearMap_apply]
  rw [contractLeftₗ_def, contractLeftₗ_def, comul_contractRight_action,
    ← LinearMap.lTensor_rTensor_comm, LinearMap.lid_lTensor_apply]

/-- The module algebra structure on `A` over `B ⊗ Bᶜᵒᵖ` combining the two contractions:
`(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)`. -/
noncomputable def contractBoth : LeftModuleAlgebra R (B ⊗[R] Coop B) A :=
  φ.contractLeft.tensorLift φ.contractRight φ.commute_contractLeft_contractRight

@[simp]
theorem contractBoth_action_tmul (x : B) (z : Coop B) (a : A) :
    φ.contractBoth.action (x ⊗ₜ[R] z) a =
      φ.contractLeft.action x (φ.contractRight.action z a) := by
  simp [contractBoth]

/-- `(x ⊗ z) · a = Σ φ(a₁, S x) a₂ φ(a₃, z)`, for a representation `r` of `Δ a` and
representations `s i` of the coproducts of its right legs. -/
theorem contractBoth_action_tmul_mk {a : A} {ι : Type*} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.right i) (κ i)) (x z : B) :
    φ.contractBoth.action (x ⊗ₜ[R] Coop.mk z) a =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (φ (r.left i) (HopfAlgebra.antipode R x) * φ ((s i).right j) z) • (s i).left j := by
  rw [contractBoth_action_tmul, ← mul_apply_eq_comp,
    (φ.commute_contractLeft_contractRight x (Coop.mk z)).eq, mul_apply_eq_comp,
    φ.contractLeft_action r, map_sum]
  simp only [map_smul, φ.contractRight_action (s _), Finset.smul_sum, smul_smul]

end Antipode

section HopfAlgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [Semiring B]
  [HopfAlgebra R B] (φ : SkewHopfPairing R A B)

/-- Applying the antipode in both arguments preserves a skew Hopf pairing. -/
@[simp]
theorem apply_antipode_antipode (a : A) (b : B) :
    φ (HopfAlgebra.antipode R a) (HopfAlgebra.antipode R b) = φ a b := by
  let f := WithConv.toConv (TensorProduct.lift φ.toLinearMap ∘ₗ
    TensorProduct.map (HopfAlgebra.antipode R : A →ₗ[R] A)
      (HopfAlgebra.antipode R : B →ₗ[R] B))
  have h : f * φ.convPairingInv R = 1 := by
    refine WithConv.ext <| TensorProduct.ext' fun x y ↦ ?_
    rw [((ℛ R x).tmul (ℛ R y)).convMul_apply]
    have hr (i) := φ.apply_mul_left (ℛ R y).antipode
      (HopfAlgebra.antipode R ((ℛ R x).left i)) ((ℛ R x).right i)
    simp only [Repr.antipode_index, Repr.antipode_left, Repr.antipode_right] at hr
    simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Finset.sum_product_right,
      convPairingInv_apply_tmul, Algebra.algebraMap_self_apply, f,
      LinearMap.comp_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, toLinearMap_apply]
    -- Sum first over the coproduct of y to apply the skew pairing law.
    rw [Finset.sum_comm]
    simp_rw [mul_comm (φ (HopfAlgebra.antipode R _) (HopfAlgebra.antipode R _))]
    simp_rw [← hr]
    -- Fix the second argument to expose the linear map on the first argument.
    let g := φ.toLinearMap.flip (HopfAlgebra.antipode R y)
    change ∑ i ∈ (ℛ R x).index, g (HopfAlgebra.antipode R ((ℛ R x).left i) *
      (ℛ R x).right i) = _
    rw [← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul]
    simp [g, mul_comm]
  have he : f = φ.convPairing R := by
    rw [← mul_one f, ← φ.convPairingInv_mul_convPairing R, ← mul_assoc, h, one_mul]
  simpa [f] using congr($he (a ⊗ₜ b))

/-- When the antipode of `A` is bijective, the antipode of `B` is adjoint to its inverse:
`φ(a, S b) = φ(S⁻¹ a, b)`. -/
theorem apply_antipode_right (hS : Function.Bijective (HopfAlgebra.antipode R : A →ₗ[R] A))
    (a : A) (b : B) :
    φ a (HopfAlgebra.antipode R b) = φ (TauCeti.HopfAlgebra.inverseAntipode hS a) b := by
  rw [← φ.apply_antipode_antipode (TauCeti.HopfAlgebra.inverseAntipode hS a),
    TauCeti.HopfAlgebra.antipode_inverseAntipode]

/-- When the antipode of `B` is bijective, the antipode of `A` is adjoint to its inverse:
`φ(S a, b) = φ(a, S⁻¹ b)`. -/
theorem apply_antipode_left (hS : Function.Bijective (HopfAlgebra.antipode R : B →ₗ[R] B))
    (a : A) (b : B) :
    φ (HopfAlgebra.antipode R a) b = φ a (TauCeti.HopfAlgebra.inverseAntipode hS b) := by
  rw [← φ.apply_antipode_antipode a, TauCeti.HopfAlgebra.antipode_inverseAntipode]

end HopfAlgebra

end SkewHopfPairing

end TauCeti
