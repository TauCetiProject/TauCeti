/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Scale
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Module

/-!
# Modified `q`-connections on a Laurent torus

Let `B` be a commutative ring with a unit `q`, and let `C = B[x_i^{±1} : i ∈ K]` be the Laurent
ring. For each coordinate `i` the `q`-shift `σ_i : x_i ↦ q x_i`, fixing the other coordinates
(`TauCeti.LaurentRing.qShift`), is a `B`-algebra automorphism of `C`; it is the integer coordinate
scaling by the `i`-th standard basis vector, and the `σ_i` commute.

A **modified `q`-connection** on a `C`-module `M` (`TauCeti.LaurentRing.ModifiedQConnection`) is a
family of commuting invertible operators `Γ_i : M → M` such that each `Γ_i` is `σ_i`-semilinear,
`Γ_i (f • m) = σ_i f • Γ_i m`. Mathematically, such a family is an action of the lattice
`ℤ^(K) = K →₀ ℤ` (finitely supported exponents) on `M` compatible with its action on `C` by
coordinate scalings, that is, a module over the skew group ring `C ⋊ ℤ^(K)`; it is the descent
datum of `M` along `Spec C → [Spec C / ℤ^(K)]`.

Its **modified derivatives** are `∇'_i m = x_i⁻¹ (Γ_i m - m)`
(`TauCeti.LaurentRing.ModifiedQConnection.nabla`), so that `Γ_i = id + x_i ∇'_i`. They are
`B`-linear and satisfy the twisted Leibniz rule
`∇'_i (f m) = σ_i(f) ∇'_i m + x_i⁻¹ (σ_i f - f) m` and the flatness condition
`∇'_i ∇'_j = ∇'_j ∇'_i`, and they determine the connection. Unlike an ordinary `q`-connection
`∇_i`, the operator `∇'_i` involves no division by `q - 1`: on a complete formal module one has
`Γ_i = id + (q - 1) x_i ∇_i`, so `∇'_i = (q - 1) ∇_i`, but recovering `∇_i` from `∇'_i` needs
completeness and divisibility hypotheses that are not part of this structure.

The **unit** (`TauCeti.LaurentRing.ModifiedQConnection.unit`) is `C` itself with `Γ_i = σ_i`;
its modified derivatives send `x^m` to `(q ^ m_i - 1) x^(m - e_i)`, including for negative
exponents. The **tensor product** (`TauCeti.LaurentRing.ModifiedQConnection.tensor`) of two
modified `q`-connections is `M ⊗_C N` with the balanced semilinear operators `Γ_i ⊗ Γ_i`, whose
modified derivatives satisfy `∇'_i (m ⊗ n) = ∇'_i m ⊗ Γ_i n + m ⊗ ∇'_i n`.

## Main definitions

* `TauCeti.LaurentRing.ModifiedQConnection K q M`: commuting invertible `σ_i`-semilinear operators
  `Γ_i` on a module `M` over the Laurent ring.
* `TauCeti.LaurentRing.ModifiedQConnection.nabla`: the modified derivatives
  `∇'_i = x_i⁻¹ (Γ_i - id)`.
* `TauCeti.LaurentRing.ModifiedQConnection.unit`: the unit object `C` with `Γ_i = σ_i`.
* `TauCeti.LaurentRing.ModifiedQConnection.tensor`: the tensor product `M ⊗_C N` with
  `Γ_i ⊗ Γ_i`.

## Main results

* `TauCeti.LaurentRing.ModifiedQConnection.gamma_eq_add`: `Γ_i m = m + x_i ∇'_i m`.
* `TauCeti.LaurentRing.ModifiedQConnection.nabla_smul`: the twisted Leibniz rule.
* `TauCeti.LaurentRing.ModifiedQConnection.nabla_comm`: the modified derivatives commute.
* `TauCeti.LaurentRing.ModifiedQConnection.ext_nabla`: a modified `q`-connection is determined by
  its modified derivatives.
* `TauCeti.LaurentRing.ModifiedQConnection.unit_nabla_single`:
  `∇'_i x^m = (q ^ m_i - 1) x^(m - e_i)`.
* `TauCeti.LaurentRing.ModifiedQConnection.tensor_nabla_tmul`: the Leibniz rule for tensor
  products.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 and Remark 7.4 (`q`-connections on framed algebras) and
  §8 (the coordinate torus action).
* J. Lurie, *Derived Algebraic Geometry VIII: Quasi-Coherent Sheaves and Tannaka Duality
  Theorems*, §2.7, for quasi-coherent sheaves on a quotient by a group action as descent data.
-/

public section

noncomputable section

open AddMonoidAlgebra TensorProduct

namespace TauCeti

namespace LaurentRing

variable {B : Type*} {K : Type*} [DecidableEq K]

/-! ### Modified `q`-connections -/

variable [CommRing B]

/-- A **modified `q`-connection** on a module `M` over the Laurent ring `C = B[x_i^{±1}]`: a
family of commuting invertible operators `Γ_i` on `M` such that each `Γ_i` is semilinear over the
`q`-shift `σ_i : x_i ↦ q x_i`, that is `Γ_i (f • m) = σ_i f • Γ_i m`: an action of the lattice
`ℤ^(K) = K →₀ ℤ` on `M` compatible with its action on `C` by coordinate scalings. The associated
modified derivatives are `∇'_i = x_i⁻¹ (Γ_i - id)`
(`TauCeti.LaurentRing.ModifiedQConnection.nabla`). -/
structure ModifiedQConnection (K : Type*) [DecidableEq K] (q : Bˣ) (M : Type*) [AddCommGroup M]
    [Module (LaurentRing B K) M] where
  /-- The `σ_i`-semilinear automorphism `Γ_i` of the module. -/
  gamma (i : K) : M ≃ₛₗ[(qShift q i : LaurentRing B K →+* LaurentRing B K)] M
  /-- The operators `Γ_i` commute. -/
  gamma_comm (i j : K) (m : M) : gamma i (gamma j m) = gamma j (gamma i m)

namespace ModifiedQConnection

variable {q : Bˣ} {M N : Type*} [AddCommGroup M] [Module (LaurentRing B K) M] [AddCommGroup N]
  [Module (LaurentRing B K) N]

/-- Two modified `q`-connections with the same operators `Γ_i` are equal. -/
@[ext]
theorem ext {Γ Γ' : ModifiedQConnection K q M} (h : ∀ i m, Γ.gamma i m = Γ'.gamma i m) :
    Γ = Γ' := by
  obtain ⟨γ, _⟩ := Γ
  obtain ⟨γ', _⟩ := Γ'
  congr
  funext i
  exact LinearEquiv.ext (h i)

variable (Γ : ModifiedQConnection K q M)

/-- `Γ_i` is semilinear over the `q`-shift of the `i`-th coordinate. -/
theorem gamma_smul (i : K) (f : LaurentRing B K) (m : M) :
    Γ.gamma i (f • m) = qShift q i f • Γ.gamma i m :=
  map_smulₛₗ (Γ.gamma i) f m

section Nabla

variable [Module B M] [IsScalarTower B (LaurentRing B K) M]

/-- The `i`-th **modified derivative** `∇'_i m = x_i⁻¹ (Γ_i m - m)` of a modified
`q`-connection. It is `B`-linear and determines `Γ_i = id + x_i ∇'_i`
(`TauCeti.LaurentRing.ModifiedQConnection.gamma_eq_add`); no division by `q - 1` is involved. -/
def nabla (i : K) : M →ₗ[B] M where
  toFun m := (((unitX i)⁻¹ : (LaurentRing B K)ˣ) : LaurentRing B K) • (Γ.gamma i m - m)
  map_add' m n := by
    rw [map_add, add_sub_add_comm, smul_add]
  map_smul' b m := by
    simp only [← algebraMap_smul (LaurentRing B K) b m, Γ.gamma_smul, qShift_algebraMap,
      RingHom.id_apply]
    module

/-- The defining formula `∇'_i m = x_i⁻¹ (Γ_i m - m)`. -/
theorem nabla_apply (i : K) (m : M) :
    Γ.nabla i m = (((unitX i)⁻¹ : (LaurentRing B K)ˣ) : LaurentRing B K) • (Γ.gamma i m - m) :=
  (rfl)

/-- `x_i ∇'_i m = Γ_i m - m`. -/
@[simp]
theorem X_smul_nabla (i : K) (m : M) : (X i : LaurentRing B K) • Γ.nabla i m = Γ.gamma i m - m := by
  rw [nabla_apply, smul_smul, ← val_unitX, Units.mul_inv, one_smul]

/-- The modified derivative is characterized by `x_i ∇'_i m = Γ_i m - m`, since `x_i` is a
unit. -/
theorem nabla_eq_iff (i : K) (m n : M) :
    Γ.nabla i m = n ↔ (X i : LaurentRing B K) • n = Γ.gamma i m - m := by
  refine ⟨fun h ↦ h ▸ Γ.X_smul_nabla i m, fun h ↦ ?_⟩
  rw [nabla_apply, ← h, smul_smul, ← val_unitX, Units.inv_mul, one_smul]

/-- **`Γ_i = id + x_i ∇'_i`**: a modified `q`-connection is recovered from its modified
derivatives. -/
theorem gamma_eq_add (i : K) (m : M) : Γ.gamma i m = m + (X i : LaurentRing B K) • Γ.nabla i m := by
  rw [X_smul_nabla, add_sub_cancel]

/-- A modified `q`-connection is determined by its modified derivatives. -/
theorem ext_nabla {Γ Γ' : ModifiedQConnection K q M} (h : ∀ i m, Γ.nabla i m = Γ'.nabla i m) :
    Γ = Γ' :=
  ext fun i m ↦ by rw [Γ.gamma_eq_add, Γ'.gamma_eq_add, h]

/-- The modified derivatives commute: `∇'_i ∇'_j = ∇'_j ∇'_i`. -/
theorem nabla_comm (i j : K) (m : M) : Γ.nabla i (Γ.nabla j m) = Γ.nabla j (Γ.nabla i m) := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  -- `σ_i` fixes `x_j⁻¹` and `σ_j` fixes `x_i⁻¹`, so both sides are
  -- `x_i⁻¹ x_j⁻¹ (Γ_i Γ_j m - Γ_i m - Γ_j m + m)`.
  simp only [nabla_apply, map_sub, Γ.gamma_smul, qShift_inv_unitX_of_ne q h.symm,
    qShift_inv_unitX_of_ne q h, Γ.gamma_comm i j]
  module

end Nabla

/-! ### The unit -/

/-- The **unit** modified `q`-connection: the Laurent ring itself, with `Γ_i = σ_i` the `q`-shift
of the `i`-th coordinate. -/
def unit (K : Type*) [DecidableEq K] (q : Bˣ) : ModifiedQConnection K q (LaurentRing B K) where
  gamma i := (qShift q i).toSemilinearEquiv
  gamma_comm := qShift_qShift_comm q

/-- The operators of the unit are the coordinate `q`-shifts. -/
@[simp]
theorem unit_gamma (q : Bˣ) (i : K) (f : LaurentRing B K) : (unit K q).gamma i f = qShift q i f :=
  (rfl)

/-- The inverse operators of the unit are the coordinate `q⁻¹`-shifts. -/
@[simp]
theorem unit_gamma_symm (q : Bˣ) (i : K) (f : LaurentRing B K) :
    ((unit K q).gamma i).symm f = qShift q⁻¹ i f := by
  rw [LinearEquiv.symm_apply_eq, unit_gamma, ← qShift_symm, RingEquiv.apply_symm_apply]

/-- The modified derivatives of the unit are `∇'_i f = x_i⁻¹ (σ_i f - f)`. -/
theorem unit_nabla (q : Bˣ) (i : K) (f : LaurentRing B K) :
    (unit K q).nabla i f =
      (((unitX i)⁻¹ : (LaurentRing B K)ˣ) : LaurentRing B K) * (qShift q i f - f) := by
  rw [nabla_apply, unit_gamma, smul_eq_mul]

/-- The modified derivatives of the unit on monomials:
`∇'_i x^m = (q ^ m_i - 1) x^(m - e_i)`, for every integer exponent `m`. -/
@[simp]
theorem unit_nabla_single (q : Bˣ) (i : K) (m : K →₀ ℤ) (r : B) :
    (unit K q).nabla i (single m r) =
      single (m - Finsupp.single i 1) ((((q ^ m i : Bˣ) : B) - 1) * r) := by
  -- `x_i⁻¹ (q ^ m_i x^m - x^m)` is the monomial `x^(-e_i + m)` with coefficient `q ^ m_i r - r`.
  simp only [unit_nabla, qShift_single, val_inv_unitX, ← single_sub, single_mul_single, one_mul]
  congr 1
  · rw [Finsupp.single_neg, neg_add_eq_sub]
  · ring

/-- **The twisted Leibniz rule** `∇'_i (f m) = σ_i(f) ∇'_i m + x_i⁻¹ (σ_i f - f) m`, where
`x_i⁻¹ (σ_i f - f)` is the modified derivative of `f` in the unit. -/
theorem nabla_smul [Module B M] [IsScalarTower B (LaurentRing B K) M] (i : K)
    (f : LaurentRing B K) (m : M) :
    Γ.nabla i (f • m) = qShift q i f • Γ.nabla i m + (unit K q).nabla i f • m := by
  rw [nabla_apply, nabla_apply, unit_nabla, Γ.gamma_smul]
  module

/-! ### Tensor products -/

/-- The **tensor product** of two modified `q`-connections: `M ⊗_C N` with the balanced
`σ_i`-semilinear operators `Γ_i ⊗ Γ_i`. -/
def tensor (Γ : ModifiedQConnection K q M) (Γ' : ModifiedQConnection K q N) :
    ModifiedQConnection K q (M ⊗[LaurentRing B K] N) where
  gamma i := TensorProduct.congr (Γ.gamma i) (Γ'.gamma i)
  gamma_comm i j x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n => simp [Γ.gamma_comm i j, Γ'.gamma_comm i j]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The operators of a tensor product act factorwise: `Γ_i (m ⊗ n) = Γ_i m ⊗ Γ_i n`. -/
@[simp]
theorem tensor_gamma_tmul (Γ' : ModifiedQConnection K q N) (i : K) (m : M) (n : N) :
    (Γ.tensor Γ').gamma i (m ⊗ₜ n) = Γ.gamma i m ⊗ₜ Γ'.gamma i n :=
  TensorProduct.congr_tmul _ _ m n

/-- The inverse operators of a tensor product act factorwise:
`Γ_i⁻¹ (m ⊗ n) = Γ_i⁻¹ m ⊗ Γ_i⁻¹ n`. -/
@[simp]
theorem tensor_gamma_symm_tmul (Γ' : ModifiedQConnection K q N) (i : K) (m : M) (n : N) :
    ((Γ.tensor Γ').gamma i).symm (m ⊗ₜ n) = (Γ.gamma i).symm m ⊗ₜ (Γ'.gamma i).symm n :=
  TensorProduct.congr_symm_tmul _ _ m n

/-- The symmetry `M ⊗ N ≃ N ⊗ M` is horizontal. -/
theorem comm_tensor_gamma (Γ' : ModifiedQConnection K q N) (i : K)
    (x : M ⊗[LaurentRing B K] N) :
    TensorProduct.comm (LaurentRing B K) M N ((Γ.tensor Γ').gamma i x) =
      (Γ'.tensor Γ).gamma i (TensorProduct.comm (LaurentRing B K) M N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The Leibniz rule for tensor products**: `∇'_i (m ⊗ n) = ∇'_i m ⊗ Γ_i n + m ⊗ ∇'_i n`. -/
theorem tensor_nabla_tmul [Module B M] [IsScalarTower B (LaurentRing B K) M] [Module B N]
    [IsScalarTower B (LaurentRing B K) N] (Γ' : ModifiedQConnection K q N) (i : K) (m : M)
    (n : N) :
    (Γ.tensor Γ').nabla i (m ⊗ₜ n) = Γ.nabla i m ⊗ₜ Γ'.gamma i n + m ⊗ₜ Γ'.nabla i n := by
  -- Distribute `x_i⁻¹` over both factors; the cross terms `m ⊗ Γ_i n` cancel.
  simp only [nabla_apply, tensor_gamma_tmul, sub_tmul, tmul_sub, ← smul_tmul', tmul_smul]
  module

/-! ### Checks -/

/-- `Γ_i = id + x_i ∇'_i` on the unit, at a negative exponent: both sides of the identity evaluated
at `x_i⁻¹` are `q⁻¹ x_i⁻¹`. -/
example (q : Bˣ) (i : K) :
    single (Finsupp.single i (-1)) 1 +
        (X i : LaurentRing B K) • (unit K q).nabla i (single (Finsupp.single i (-1)) 1) =
      single (Finsupp.single i (-1)) ((q⁻¹ : Bˣ) : B) := by
  rw [← gamma_eq_add, unit_gamma, qShift_single]
  simp

/-- The balanced tensor action: `Γ_i ((f m) ⊗ n) = σ_i(f) Γ_i m ⊗ Γ_i n = Γ_i m ⊗ σ_i(f) Γ_i n`. -/
example (Γ' : ModifiedQConnection K q N) (i : K) (f : LaurentRing B K) (m : M) (n : N) :
    (Γ.tensor Γ').gamma i ((f • m) ⊗ₜ n) = (qShift q i f • Γ.gamma i m) ⊗ₜ Γ'.gamma i n ∧
      (Γ.tensor Γ').gamma i ((f • m) ⊗ₜ n) = Γ.gamma i m ⊗ₜ (qShift q i f • Γ'.gamma i n) := by
  simp [gamma_smul, smul_tmul]

end ModifiedQConnection

end LaurentRing

end TauCeti
