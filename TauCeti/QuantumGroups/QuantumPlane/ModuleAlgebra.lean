/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.Operators
public import TauCeti.QuantumGroups.UqSl2.TensorProduct

import Mathlib.Tactic.Ring

/-!
# The quantum plane as a `U_q(sl₂)`-module algebra

For a nonzero complex parameter `q`, the rank-one quantum group `UqSl2 q` acts on the complex
quantum plane `ℂ⟨x, y⟩ / (x y - q y x)`, with `x` of weight `q` and `y` of weight `q⁻¹`, by

* `K (y^j x^k) = q^(k - j) y^j x^k` and `K⁻¹ (y^j x^k) = q^(j - k) y^j x^k`,
* `E (y^j x^k) = [j]_q y^(j - 1) x^(k + 1)`, and
* `F (y^j x^k) = [k]_q y^(j + 1) x^(k - 1)`,

where `[r]_q` is the symmetric quantum integer, so that `E` vanishes on `x^k` and `F` on `y^j`.
On the generators, always `E x = F y = 0`, `K x = q x` and `K y = q⁻¹ y`; when `q - q⁻¹ ≠ 0`
(so that `[1]_q = 1`), also `E y = x` and `F x = y`. At `q = ±1` instead `[1]_q = 0`, so
`E y = F x = 0`.

This action makes the quantum plane a module algebra for the Hopf structure
`ΔE = E ⊗ 1 + K ⊗ E`, `ΔF = F ⊗ K⁻¹ + 1 ⊗ F`, `ΔK = K ⊗ K` of `TauCeti.UqSl2.Hopf`: the
generators act by the twisted Leibniz rules

* `E (a b) = E(a) b + K(a) E(b)`,
* `F (a b) = F(a) K⁻¹(b) + a F(b)`, and
* `K (a b) = K(a) K(b)`,

and every element `u` acts on the unit through the counit. Equivalently, multiplication is a
`UqSl2 q`-module map from the coproduct tensor product of the quantum plane with itself
(`TauCeti.QuantumPlane.mulHom`). The twisted Leibniz rules pin down the factor order of the
coproduct: for `q² ≠ 1`, the opposite rule `E (a b) = E(a) K(b) + a E(b)` would send the relation
`x y - q y x` to `(1 - q²) x² ≠ 0`.

## Main definitions

* `TauCeti.QuantumPlane.rep`: the action of `UqSl2 q` as an algebra map to endomorphisms.
* `TauCeti.QuantumPlane.mulHom`: multiplication as a module map from the tensor product.

## Main results

* `TauCeti.QuantumPlane.e_smul_basis`, `f_smul_basis`, `k_smul_basis`, `kInv_smul_basis`: the
  action on the monomial basis.
* `TauCeti.QuantumPlane.e_smul_mul`, `f_smul_mul`, `k_smul_mul`, `kInv_smul_mul`: the twisted
  Leibniz rules.
* `TauCeti.QuantumPlane.smul_one_eq_counit_smul`: the unit is acted on through the counit.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, Section 3, for
  the module-algebra structure of the quantum plane, here transported to the coproduct
  `ΔE = E ⊗ 1 + K ⊗ E` of A. Virelizier, *Quantum groups*, Sections 2.3--2.4.
-/

public section

noncomputable section

namespace TauCeti.QuantumPlane

open UqSl2 BialgebraModule

variable {q : ℂ}

/-! ### The generator operators -/

/-- The operator of `K`, scaling `y^j x^k` by `q^(k - j)`. -/
private def kOp (q : ℂ) : Module.End ℂ (QuantumPlane q) :=
  (basis q).scale (fun i => q ^ ((i.2 : ℤ) - i.1)) id

/-- The operator of `K⁻¹`, scaling `y^j x^k` by `q^(j - k)`. -/
private def kInvOp (q : ℂ) : Module.End ℂ (QuantumPlane q) :=
  (basis q).scale (fun i => q ^ ((i.1 : ℤ) - i.2)) id

private theorem kOp_basis (j k : ℕ) :
    kOp q (basis q (j, k)) = q ^ ((k : ℤ) - j) • basis q (j, k) :=
  (basis q).scale_apply_basis _ id (j, k)

private theorem kInvOp_basis (j k : ℕ) :
    kInvOp q (basis q (j, k)) = q ^ ((j : ℤ) - k) • basis q (j, k) :=
  (basis q).scale_apply_basis _ id (j, k)

/-- Moving one degree from `y` to `x` multiplies the `K`-weight `q^(k - j)` by `q²`. -/
private theorem zpow_succ_sub (hq : q ≠ 0) (j k : ℕ) :
    q ^ (((k + 1 : ℕ) : ℤ) - j) = q ^ 2 * q ^ ((k : ℤ) - (j + 1 : ℕ)) := by
  rw [← zpow_natCast q 2, ← zpow_add₀ hq]
  congr 1
  push_cast
  ring

/-- The generator operators satisfy the defining relations of `UqSl2 q`. -/
private def tuple (q : ℂ) [Fact (q ≠ 0)] : GeneratorTuple q (Module.End ℂ (QuantumPlane q)) where
  e := raise q
  f := lower q
  k := kOp q
  kInv := kInvOp q
  k_mul_kInv := (basis q).ext fun ⟨j, k⟩ => by
    simp [kOp_basis, kInvOp_basis, smul_smul, ← zpow_add₀ (Fact.out : q ≠ 0)]
  kInv_mul_k := (basis q).ext fun ⟨j, k⟩ => by
    simp [kOp_basis, kInvOp_basis, smul_smul, ← zpow_add₀ (Fact.out : q ≠ 0)]
  k_mul_e := scale_mul_raise fun j k => zpow_succ_sub Fact.out j k
  k_mul_f := scale_mul_lower fun j k => by
    dsimp only
    rw [zpow_succ_sub Fact.out, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ Fact.out, one_pow, one_mul]
  e_mul_f_sub_f_mul_e := raise_mul_lower_sub_lower_mul_raise (fun _ _ => rfl) fun _ _ => rfl

/-! ### The module structure -/

variable [Fact (q ≠ 0)]

variable (q) in
/-- The action of `UqSl2 q` on the quantum plane, as an algebra map to complex endomorphisms. -/
def rep : UqSl2 q →ₐ[ℂ] Module.End ℂ (QuantumPlane q) :=
  UqSl2.lift (tuple q)

/-- The `UqSl2 q`-module structure of the quantum plane, given by `QuantumPlane.rep`. -/
instance instModule : Module (UqSl2 q) (QuantumPlane q) :=
  Module.compHom _ (rep q).toRingHom

/-- An element of `UqSl2 q` acts on the quantum plane through `QuantumPlane.rep`. -/
theorem smul_def (u : UqSl2 q) (a : QuantumPlane q) : u • a = rep q u a := (rfl)

instance : IsScalarTower ℂ (UqSl2 q) (QuantumPlane q) where
  smul_assoc c u a := by
    rw [smul_def, smul_def, map_smul, LinearMap.smul_apply]

private theorem rep_e : rep q (e q) = raise q :=
  (lift_generator (tuple q) .e).trans (GeneratorTuple.toFun_e _)

private theorem rep_f : rep q (f q) = lower q :=
  (lift_generator (tuple q) .f).trans (GeneratorTuple.toFun_f _)

private theorem rep_k : rep q (k q) = kOp q :=
  (lift_generator (tuple q) .k).trans (GeneratorTuple.toFun_k _)

private theorem rep_kInv : rep q (kInv q) = kInvOp q :=
  (lift_generator (tuple q) .kInv).trans (GeneratorTuple.toFun_kInv _)

/-- `E (y^i x^j) = [i]_q y^(i - 1) x^(j + 1)`; this vanishes when `i = 0`. -/
@[simp]
theorem e_smul_basis (i j : ℕ) :
    e q • basis q (i, j) = quantumInteger q i • basis q (i - 1, j + 1) := by
  rw [smul_def, rep_e, raise_basis]

/-- `F (y^i x^j) = [j]_q y^(i + 1) x^(j - 1)`; this vanishes when `j = 0`. -/
@[simp]
theorem f_smul_basis (i j : ℕ) :
    f q • basis q (i, j) = quantumInteger q j • basis q (i + 1, j - 1) := by
  rw [smul_def, rep_f, lower_basis]

/-- `K (y^i x^j) = q^(j - i) y^i x^j`. -/
@[simp]
theorem k_smul_basis (i j : ℕ) :
    k q • basis q (i, j) = q ^ ((j : ℤ) - i) • basis q (i, j) := by
  rw [smul_def, rep_k, kOp_basis]

/-- `K⁻¹ (y^i x^j) = q^(i - j) y^i x^j`. -/
@[simp]
theorem kInv_smul_basis (i j : ℕ) :
    kInv q • basis q (i, j) = q ^ ((i : ℤ) - j) • basis q (i, j) := by
  rw [smul_def, rep_kInv, kInvOp_basis]

/-! ### The twisted Leibniz rules -/

/-- The twisted Leibniz rule `E (a b) = E(a) b + K(a) E(b)`, from `ΔE = E ⊗ 1 + K ⊗ E`. -/
theorem e_smul_mul (a b : QuantumPlane q) :
    e q • (a * b) = (e q • a) * b + (k q • a) * (e q • b) := by
  simp only [smul_def, rep_e, rep_k]
  exact raise_mul Fact.out (fun _ _ => rfl) a b

/-- The twisted Leibniz rule `F (a b) = F(a) K⁻¹(b) + a F(b)`, from `ΔF = F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem f_smul_mul (a b : QuantumPlane q) :
    f q • (a * b) = (f q • a) * (kInv q • b) + a * (f q • b) := by
  simp only [smul_def, rep_f, rep_kInv]
  exact lower_mul Fact.out (fun _ _ => rfl) a b

/-- `K` acts on the quantum plane by algebra automorphisms: `K (a b) = K(a) K(b)`. -/
theorem k_smul_mul (a b : QuantumPlane q) : k q • (a * b) = (k q • a) * (k q • b) := by
  simp only [smul_def, rep_k]
  refine scale_mul (fun p p' => ?_) a b
  rw [← zpow_add₀ Fact.out]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

/-- `K⁻¹` acts on the quantum plane by algebra automorphisms: `K⁻¹ (a b) = K⁻¹(a) K⁻¹(b)`. -/
theorem kInv_smul_mul (a b : QuantumPlane q) :
    kInv q • (a * b) = (kInv q • a) * (kInv q • b) := by
  simp only [smul_def, rep_kInv]
  refine scale_mul (fun p p' => ?_) a b
  rw [← zpow_add₀ Fact.out]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

/-- Every element of `UqSl2 q` acts on the unit of the quantum plane through the counit. -/
theorem smul_one_eq_counit_smul (u : UqSl2 q) :
    u • (1 : QuantumPlane q) = Coalgebra.counit (R := ℂ) u • 1 := by
  induction u using UqSl2.induction with
  | algebraMap c => rw [algebraMap_smul, Bialgebra.counit_algebraMap, Algebra.smul_def]
  | generator g =>
    rw [← basis_zero_zero]
    cases g <;> simp
  | mul u v hu hv => rw [mul_smul, hv, smul_comm, hu, smul_smul, Bialgebra.counit_mul, mul_comm]
  | add u v hu hv => rw [add_smul, hu, hv, map_add, add_smul]

/-! ### Multiplication as a module map -/

variable (q) in
/-- Multiplication of the quantum plane, as a `UqSl2 q`-module map from the tensor product of the
quantum plane with itself under the coproduct action. That it is `UqSl2 q`-linear is the
module-algebra property. -/
def mulHom :
    Tensor ℂ (UqSl2 q) (QuantumPlane q) (QuantumPlane q) →ₗ[UqSl2 q] QuantumPlane q :=
  let φ : Tensor ℂ (UqSl2 q) (QuantumPlane q) (QuantumPlane q) →ₗ[ℂ] QuantumPlane q :=
    LinearMap.mul' ℂ (QuantumPlane q) ∘ₗ (tensorEquiv ℂ (UqSl2 q) _ _).toLinearMap
  have hφ (a b : QuantumPlane q) : φ (tmul ℂ (UqSl2 q) a b) = a * b := by
    simp [φ]
  have hgen (u : UqSl2 q) (hu : ∀ a b, φ (u • tmul ℂ (UqSl2 q) a b) = u • (a * b))
      (t : Tensor ℂ (UqSl2 q) (QuantumPlane q) (QuantumPlane q)) : φ (u • t) = u • φ t := by
    induction t using Tensor.inductionOn with
    | htmul a b => rw [hu, hφ]
    | hadd s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add]
  { φ with
    map_smul' u t := LinearMap.map_smul_of_commute_uqSl2 (q := q) φ
      (hgen _ fun a b => by rw [e_smul_tmul, map_add, hφ, hφ, e_smul_mul])
      (hgen _ fun a b => by rw [f_smul_tmul, map_add, hφ, hφ, f_smul_mul])
      (hgen _ fun a b => by rw [k_smul_tmul, hφ, k_smul_mul]) u t }

/-- `QuantumPlane.mulHom` multiplies the two tensor factors. -/
@[simp]
theorem mulHom_tmul (a b : QuantumPlane q) : mulHom q (tmul ℂ (UqSl2 q) a b) = a * b := by
  simp [mulHom]

/-! ### The generators -/

/-- `E x = 0`. -/
@[simp]
theorem e_smul_x : e q • x q = 0 := by
  simp [x_eq_basis]

/-- `E y = x`, when `[1]_q = 1`. -/
theorem e_smul_y (hq : q - q⁻¹ ≠ 0) : e q • y q = x q := by
  simp [y_eq_basis, x_eq_basis, hq]

/-- `F x = y`, when `[1]_q = 1`. -/
theorem f_smul_x (hq : q - q⁻¹ ≠ 0) : f q • x q = y q := by
  simp [y_eq_basis, x_eq_basis, hq]

/-- `F y = 0`. -/
@[simp]
theorem f_smul_y : f q • y q = 0 := by
  simp [y_eq_basis]

/-- `K x = q x`. -/
@[simp]
theorem k_smul_x : k q • x q = q • x q := by
  simp [x_eq_basis]

/-- `K y = q⁻¹ y`. -/
@[simp]
theorem k_smul_y : k q • y q = q⁻¹ • y q := by
  simp [y_eq_basis]

end TauCeti.QuantumPlane
