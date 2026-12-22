/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

/-!
# The sign action of the coweight lattice

Let `D` be a Cartan datum with coweight lattice `Y`. An element `y ∈ Y` acts on the quantized
enveloping algebra by the automorphism that multiplies `Eᵢ` and `Fᵢ` by `(-1)^⟨αᵢ, y⟩` and fixes
every `K_z`. The action factors through `Y / 2Y`, multiplies a homogeneous element of degree `c` by
`(-1)^⟨∑ cᵢ αᵢ, y⟩`, and preserves Lusztig's integral form.

On a module graded by the weight lattice, conjugation by the operator acting by `(-1)^⟨λ, y⟩` on the
weight `λ` induces this automorphism. These operators have square `1` and commute with one another,
so the skew group algebra of the action of `Y / 2Y` acts on every such module. This is meant for a
comparison of the parameters `q` and `-q` through an algebra map into that skew group algebra.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.signAut D q`: the action of `Y` by signs.
* `TauCeti.QuantizedEnvelopingAlgebra.SignGroup Y`: the group `Y / 2Y`, written multiplicatively.
* `TauCeti.QuantizedEnvelopingAlgebra.signGroupAut D q`: the action of `Y / 2Y`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralSignAction D K`: the action of `Y / 2Y` on the
  integral form.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.signAut_of_mem_gradedPiece`: the action on homogeneous
  elements.
* `TauCeti.QuantizedEnvelopingAlgebra.signAut_mem_integralForm`: the integral form is stable.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K]

/-! ### The action on the quantized enveloping algebra -/

variable (D) in
/-- The action of `Y` on the quantized enveloping algebra by signs: `y` multiplies `Eᵢ` and `Fᵢ`
by `(-1)^⟨αᵢ, y⟩` and fixes every `K_z`. -/
def signAut (q : K) : Multiplicative Y →*
    (QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q) where
  toFun y := rescale D q fun i => (-1) ^ D.pairing (D.root i) y.toAdd
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    ext <;> simp
  map_mul' y z := by
    apply AlgEquiv.coe_toAlgHom_injective
    ext <;> simp [zpow_add, smul_smul, mul_comm]

theorem signAut_apply (q : K) (y : Multiplicative Y) (x : QuantizedEnvelopingAlgebra D q) :
    signAut D q y x = rescale D q (fun i => (-1) ^ D.pairing (D.root i) y.toAdd) x := (rfl)

@[simp] theorem signAut_e (q : K) (y : Multiplicative Y) (i : ι) :
    signAut D q y (e D q i) = (-1 : K) ^ D.pairing (D.root i) y.toAdd • e D q i := by
  simp [signAut]
@[simp] theorem signAut_f (q : K) (y : Multiplicative Y) (i : ι) :
    signAut D q y (f D q i) = (-1 : K) ^ D.pairing (D.root i) y.toAdd • f D q i := by
  simp [signAut, ← inv_zpow]
@[simp] theorem signAut_k (q : K) (y : Multiplicative Y) (z : Y) :
    signAut D q y (k D q z) = k D q z := by
  simp [signAut]

/-- The sign action fixes the toral binomials. -/
@[simp] theorem signAut_toralBinomial (q u : K) (y : Multiplicative Y) (z : Y) (c : ℤ) (m : ℕ) :
    signAut D q y (toralBinomial D q u z c m) = toralBinomial D q u z c m := by
  induction m with
  | zero => simp
  | succ m ih => simp only [toralBinomial_succ, map_mul, ih, map_smul, map_sub, signAut_k]

/-- The sign action fixes the simple-coroot binomials. -/
@[simp] theorem signAut_simpleToralBinomial (q : K) (y : Multiplicative Y) (i : ι) (m : ℕ) :
    signAut D q y (simpleToralBinomial D q i m) = simpleToralBinomial D q i m := by
  rw [simpleToralBinomial_def, signAut_toralBinomial]

/-- The sign action on a homogeneous element of degree `c`: `y` multiplies it by
`(-1)^⟨∑ cᵢ αᵢ, y⟩`. -/
theorem signAut_of_mem_gradedPiece {q : K} (y : Multiplicative Y) {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    signAut D q y x =
      (-1 : K) ^ D.pairing (Finsupp.linearCombination ℤ D.root c) y.toAdd • x := by
  have h (S : Finset ι) (f : ι → ℤ) : (-1 : K) ^ ∑ i ∈ S, f i = ∏ i ∈ S, (-1) ^ f i := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons i S hi ih =>
      rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ (neg_ne_zero.2 one_ne_zero), ih]
  rw [signAut_apply, rescale_of_mem_gradedPiece _ hx, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, LinearMap.sum_apply, h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, mul_comm, zpow_mul,
    Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]

/-- The group `Y / 2Y`, written multiplicatively, through which the sign action of `Y` factors. -/
abbrev SignGroup (Y : Type*) [AddCommGroup Y] : Type _ :=
  Multiplicative Y ⧸ (powMonoidHom 2 : Multiplicative Y →* Multiplicative Y).range

variable (D) in
/-- The sign action of `Y / 2Y` on the quantized enveloping algebra. -/
def signGroupAut (q : K) : SignGroup Y →*
    (QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q) :=
  QuotientGroup.lift _ (signAut D q) <| by
    rintro _ ⟨y, rfl⟩
    apply AlgEquiv.coe_toAlgHom_injective
    have h (n : ℤ) : (-1 : K) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; simp
    ext <;> simp [smul_smul, h]

@[simp] theorem signGroupAut_mk (q : K) (y : Multiplicative Y) :
    signGroupAut D q (y : SignGroup Y) = signAut D q y := (rfl)

/-! ### The action on the integral form -/

variable (D K) [Algebra ℤ[T;T⁻¹] K]

private theorem neg_one_zpow_smul_mem {S : Subalgebra ℤ[T;T⁻¹]
    (QuantizedEnvelopingAlgebra D (laurentParameter K))} (n : ℤ) {x} (hx : x ∈ S) :
    (-1 : K) ^ n • x ∈ S := by
  rcases Int.even_or_odd n with h | h
  · rwa [h.neg_one_zpow, one_smul]
  · rw [h.neg_one_zpow, neg_one_smul]
    exact S.neg_mem hx

/-- The integral form is stable under the sign action of `Y`. -/
theorem signAut_mem_integralForm (y : Multiplicative Y)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    signAut D (laurentParameter K) y x ∈ integralForm D K := by
  refine integralForm_induction
    (P := fun x => signAut D (laurentParameter K) y x ∈ integralForm D K)
    (fun i m => ?_) (fun i m => ?_) (fun z => ?_) (fun i m => ?_) (fun z c m => ?_) (fun a => ?_)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) hx
  · rw [map_quantumDividedPower, signAut_e, quantumDividedPower_smul, ← zpow_natCast, ← zpow_mul]
    exact neg_one_zpow_smul_mem D K _ (quantumDividedPower_e_mem_integralForm i m)
  · rw [map_quantumDividedPower, signAut_f, quantumDividedPower_smul, ← zpow_natCast, ← zpow_mul]
    exact neg_one_zpow_smul_mem D K _ (quantumDividedPower_f_mem_integralForm i m)
  · rw [signAut_k]
    exact k_mem_integralForm z
  · rw [simpleToralBinomial_def, signAut_toralBinomial, ← simpleToralBinomial_def]
    exact simpleToralBinomial_mem_integralForm i m
  · rw [signAut_toralBinomial]
    exact toralBinomial_mem_integralForm z c m
  · rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K]
    exact (integralForm D K).algebraMap_mem a
  · rw [map_add]
    exact add_mem ha hb
  · rw [map_mul]
    exact mul_mem ha hb

/-- The sign action of `Y / 2Y` on the integral form: the class of `y` multiplies a homogeneous
element of degree `c` by `(-1)^⟨∑ cᵢ αᵢ, y⟩`. It is not a global instance. -/
@[implicit_reducible]
def integralSignAction : MulSemiringAction (SignGroup Y) (integralForm D K) where
  smul g x := ⟨signGroupAut D (laurentParameter K) g x, by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
    exact signAut_mem_integralForm D K y x.property⟩
  one_smul x := Subtype.ext (by
    change signGroupAut D (laurentParameter K) 1 (x : QuantizedEnvelopingAlgebra D _) = x
    simp)
  mul_smul g h x := Subtype.ext (by
    change signGroupAut D (laurentParameter K) (g * h) (x : QuantizedEnvelopingAlgebra D _) =
      signGroupAut D _ g (signGroupAut D _ h x)
    rw [map_mul, AlgEquiv.mul_apply])
  smul_zero g := Subtype.ext (map_zero (signGroupAut D (laurentParameter K) g))
  smul_add g a b := Subtype.ext (map_add (signGroupAut D (laurentParameter K) g) _ _)
  smul_one g := Subtype.ext (map_one (signGroupAut D (laurentParameter K) g))
  smul_mul g a b := Subtype.ext (map_mul (signGroupAut D (laurentParameter K) g) _ _)

section Action

variable {D K}

attribute [local instance] integralSignAction

/-- The sign action on the integral form is linear over `ℤ[v, v⁻¹]`. -/
theorem smulCommClass_signGroup : SMulCommClass (SignGroup Y) ℤ[T;T⁻¹] (integralForm D K) where
  smul_comm g a x := Subtype.ext (by
    change signGroupAut D (laurentParameter K) g (a • (x : QuantizedEnvelopingAlgebra D _)) =
      a • signGroupAut D (laurentParameter K) g (x : QuantizedEnvelopingAlgebra D _)
    rw [← algebraMap_smul K a, ← algebraMap_smul K a, map_smul])

theorem coe_signGroup_smul (g : SignGroup Y) (x : integralForm D K) :
    ((g • x : integralForm D K) : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      signGroupAut D (laurentParameter K) g x := (rfl)

private theorem neg_one_zpow_smul_coe (n : ℤ) (x : integralForm D K) :
    (-1 : K) ^ n • (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      (((n.negOnePow : ℤ) • x : integralForm D K) : QuantizedEnvelopingAlgebra D _) := by
  rcases Int.even_or_odd n with h | h
  · simp [Int.negOnePow_even n h, h.neg_one_zpow]
  · simp [Int.negOnePow_odd n h, h.neg_one_zpow]

/-- The class of `y` in `Y / 2Y` multiplies a homogeneous element of the integral form of degree `c`
by `(-1)^⟨∑ cᵢ αᵢ, y⟩`. -/
theorem signGroup_smul_of_mem_gradedPiece (y : Multiplicative Y) {c : ι →₀ ℤ} {x : integralForm D K}
    (hx : (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) ∈
      gradedPiece D (laurentParameter K) c) :
    (y : SignGroup Y) • x =
      ((D.pairing (Finsupp.linearCombination ℤ D.root c) y.toAdd).negOnePow : ℤ) • x := by
  apply Subtype.ext
  rw [coe_signGroup_smul, ← neg_one_zpow_smul_coe, signGroupAut_mk, signAut_of_mem_gradedPiece y hx]

end Action

end TauCeti.QuantizedEnvelopingAlgebra
