/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic

/-!
# Divided powers on the weight spaces of type-1 modules

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at an arbitrary
`q = laurentParameter k ∈ kˣ`, and let `M` be a `U_k`-module with a family of subspaces `M_μ`
satisfying the type-1 weight laws. For `x ∈ M_μ`, `n = ⟨μ, hᵢ⟩` and `qᵢ = q^(dᵢ)`, this file proves
* `Eᵢ^(a) Fᵢ^(b) x = ∑_t [n + a - b choose t]_(qᵢ) Fᵢ^(b-t) Eᵢ^(a-t) x`;
* `Fᵢ^(a) Eᵢ^(b) x = ∑_t [-n + a - b choose t]_(qᵢ) Eᵢ^(b-t) Fᵢ^(a-t) x`.
The coefficients are signed Gaussian binomials specialized at `qᵢ`, so the formulas hold at roots of
unity of every order and in every characteristic.

They follow from Lusztig's commutation formula over `ℚ(v)`, whose toral factor `[Kᵢ; c choose t]`
lies in the torus of `U_A`. The weight laws give the action of the generators of that torus on
`M_μ`, hence the action of the whole torus.

## Main results

* `specializedDividedE_mul_specializedDividedE`, `specializedDividedF_mul_specializedDividedF`:
  `Eᵢ^(a) Eᵢ^(b) = [a + b choose a]_(qᵢ) Eᵢ^(a+b)` in `U_k`, and the same for `Fᵢ`.
* `SatisfiesWeightLaws.dividedE_smul_dividedF_smul`,
  `SatisfiesWeightLaws.dividedF_smul_dividedE_smul`: the two commutation formulas on `M_μ`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open LaurentPolynomial Finset
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

/-- Evaluation at `T^d` in `ℤ[T;T⁻¹]`, followed by `ℤ[T;T⁻¹] → F`, is evaluation at `v^d`. -/
private theorem algebraMap_laurentEval_genericUnit_pow (F : Type*) [Field F] [Algebra ℤ[T;T⁻¹] F]
    (d : ℕ) (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] F (laurentEval (R := ℤ) (genericUnit ℤ ^ d) p) =
      laurentEval (R := ℤ) (laurentParameterUnit F ^ d) p := by
  have h := DFunLike.congr_fun
    (comp_laurentEval (R := ℤ) (algebraMap ℤ[T;T⁻¹] F).toIntAlgHom (genericUnit ℤ ^ d)) p
  refine h.trans (congrArg (fun u => laurentEval (R := ℤ) u p) (Units.ext ?_))
  rw [map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_laurentParameterUnit,
    laurentParameter_def]
  exact congrArg (· ^ d) (congrArg (algebraMap ℤ[T;T⁻¹] F) (genericUnit_val ℤ))

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v₀" => laurentParameter (FractionRing ℤ[T;T⁻¹])

omit [DecidableEq ι] in
private theorem quantumFactorial_pow_symmetrizer_ne_zero (i : ι) (n : ℕ) :
    quantumFactorial (v₀ ^ D.symmetrizer i) n ≠ 0 :=
  quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K₀).pow (D.symmetrizer_pos i)) n

/-- An `A`-multiple in `U_A` becomes a `k`-multiple in `U_k`. -/
private theorem one_tmul_smul (a : ℤ[T;T⁻¹]) (x : integralForm D K₀) :
    ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (a • x) : IntegralFormBaseChange D k) =
      algebraMap ℤ[T;T⁻¹] k a • ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] x) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]

variable (D k)

/-- `Eᵢ^(a) Eᵢ^(b) = [a + b choose a]_(qᵢ) Eᵢ^(a+b)` in `U_k`. -/
theorem specializedDividedE_mul_specializedDividedE (i : ι) (a b : ℕ) :
    specializedDividedE D k i a * specializedDividedE D k i b =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (laurentQuantumBinomial (a + b) a) • specializedDividedE D k i (a + b) := by
  rw [← algebraMap_laurentEval_genericUnit_pow, specializedDividedE_def, specializedDividedE_def,
    specializedDividedE_def, ← one_tmul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, ← algebraMap_smul K₀,
    algebraMap_laurentEval_genericUnit_pow, laurentEval_laurentQuantumBinomial]
  simpa using quantumDividedPower_mul_quantumDividedPower (e D v₀ i)
    (quantumFactorial_pow_symmetrizer_ne_zero (D := D) i (a + b))

/-- `Fᵢ^(a) Fᵢ^(b) = [a + b choose a]_(qᵢ) Fᵢ^(a+b)` in `U_k`. -/
theorem specializedDividedF_mul_specializedDividedF (i : ι) (a b : ℕ) :
    specializedDividedF D k i a * specializedDividedF D k i b =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (laurentQuantumBinomial (a + b) a) • specializedDividedF D k i (a + b) := by
  rw [← algebraMap_laurentEval_genericUnit_pow, specializedDividedF_def, specializedDividedF_def,
    specializedDividedF_def, ← one_tmul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, ← algebraMap_smul K₀,
    algebraMap_laurentEval_genericUnit_pow, laurentEval_laurentQuantumBinomial]
  simpa using quantumDividedPower_mul_quantumDividedPower (f D v₀ i)
    (quantumFactorial_pow_symmetrizer_ne_zero (D := D) i (a + b))

variable {D k}

/-- The toral factor `[K_(d y); c choose t]` in `v^d` lies in `U_A`. -/
private theorem toralBinomial_pow_mem (d : ℕ) (y : Y) (c : ℤ) (t : ℕ) :
    toralBinomial D v₀ (v₀ ^ d) (d • y) c t ∈ integralForm D K₀ :=
  integralFormTorus_le_integralForm D
    (toralBinomial_pow_mem_integralFormTorus D (isGenericQuantumParameter_laurentParameter K₀)
      d y c t)

/-- Lusztig's commutation formula in `U_A`. -/
private theorem dividedE_mul_dividedF (i : ι) (a b : ℕ) :
    specializedDividedE D k i a * specializedDividedF D k i b =
      ∑ t ∈ range (min a b + 1), specializedDividedF D k i (b - t) *
        (1 ⊗ₜ ⟨_, toralBinomial_pow_mem (D := D) (D.symmetrizer i) (D.coroot i)
          (2 * t - a - b) t⟩) * specializedDividedE D k i (a - t) := by
  simp only [specializedDividedE_def, specializedDividedF_def,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum]
  refine congrArg _ (Subtype.ext ?_)
  simpa [D.simpleTorus_def] using quantumDividedPower_e_mul_quantumDividedPower_f (D := D)
    (q := v₀) i a b (quantumFactorial_pow_symmetrizer_ne_zero i _)

/-- The image of Lusztig's commutation formula under the Chevalley involution, in `U_A`. -/
private theorem dividedF_mul_dividedE (i : ι) (a b : ℕ) :
    specializedDividedF D k i a * specializedDividedE D k i b =
      ∑ t ∈ range (min a b + 1), specializedDividedE D k i (b - t) *
        (1 ⊗ₜ ⟨_, toralBinomial_pow_mem (D := D) (D.symmetrizer i) (-D.coroot i)
          (2 * t - a - b) t⟩) * specializedDividedF D k i (a - t) := by
  simp only [specializedDividedE_def, specializedDividedF_def,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum]
  refine congrArg _ (Subtype.ext ?_)
  have h := congrArg (chevalleyInvolution D v₀)
    (quantumDividedPower_e_mul_quantumDividedPower_f (D := D) (q := v₀) i a b
      (quantumFactorial_pow_symmetrizer_ne_zero i _))
  simpa [D.simpleTorus_def] using h

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M}

/-- The character `K₀[Y] → K₀`, `e_y ↦ v^⟨μ, y⟩`, of the torus of `U` on vectors of weight `μ`. -/
private noncomputable def weightChar (D : CartanDatum ι X Y) (μ : X) :
    AddMonoidAlgebra K₀ Y →ₐ[K₀] K₀ :=
  AddMonoidAlgebra.lift K₀ K₀ Y ((Units.coeHom K₀).comp
    ((zpowersHom K₀ˣ (laurentParameterUnit K₀)).comp
      (AddMonoidHom.toMultiplicative (D.pairing μ).toAddMonoidHom)))

omit [DecidableEq ι] in
private theorem weightChar_single (μ : X) (y : Y) :
    weightChar D μ (AddMonoidAlgebra.single y 1) = v₀ ^ D.pairing μ y := by
  simp [weightChar]

omit [DecidableEq ι] in
private theorem weightChar_groupAlgebraEval (μ : X) (y : Y) (p : K₀[T;T⁻¹]) :
    weightChar D μ (groupAlgebraEval K₀ y p) =
      laurentEval (laurentParameterUnit K₀ ^ D.pairing μ y) p := by
  rw [← AlgHom.comp_apply, comp_laurentEval]
  refine congrArg (fun u => laurentEval u p) (Units.ext ?_)
  simpa using weightChar_single (D := D) μ y

/-- The torus of `U_A` acts on vectors of weight `μ` through its character, which has values
in `A`. -/
private theorem SatisfiesWeightLaws.exists_torus_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {m : M} (hm : m ∈ w μ) {z : AddMonoidAlgebra K₀ Y} (hz : z ∈ integralToralSubalgebra K₀ Y) :
    ∃ a : ℤ[T;T⁻¹], weightChar D μ z = algebraMap ℤ[T;T⁻¹] K₀ a ∧
      ∀ hU : torusAlgHom D v₀ z ∈ integralForm D K₀,
        ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, hU⟩ : integralForm D K₀) : IntegralFormBaseChange D k) • m =
          algebraMap ℤ[T;T⁻¹] k a • m := by
  have hmem {x : AddMonoidAlgebra K₀ Y} (hx : x ∈ integralToralSubalgebra K₀ Y) :
      torusAlgHom D v₀ x ∈ integralForm D K₀ :=
    integralFormTorus_le_integralForm D (by
      rw [integralFormTorus_eq_map]; exact ⟨x, hx, rfl⟩)
  rw [integralToralSubalgebra_def] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩
    · refine ⟨T (D.pairing μ y), ?_, fun hU => ?_⟩
      · rw [weightChar_single, algebraMap_T_eq_laurentParameter_zpow]
      · rw [algebraMap_T_eq_laurentParameter_zpow, ← h.k_smul hm y, specializedK_def]
        refine congrArg (· • m) (congrArg (fun x : integralForm D K₀ => (1 : k) ⊗ₜ[ℤ[T;T⁻¹]] x)
          (Subtype.ext ?_))
        simp
    · refine ⟨signedLaurentQuantumBinomial (D.pairing μ y + c) n, ?_, fun hU => ?_⟩
      · rw [weightChar_groupAlgebraEval, laurentEval_zpow_toralBinomialPolynomial_laurentParameter]
        exact quantumFactorial_ne_zero (isGenericQuantumParameter_laurentParameter K₀) n
      · rw [← h.toralBinomial_smul hm y c n, specializedToralBinomial_def]
        refine congrArg (· • m) (congrArg (fun x : integralForm D K₀ => (1 : k) ⊗ₜ[ℤ[T;T⁻¹]] x)
          (Subtype.ext ?_))
        exact (torusAlgHom_groupAlgebraEval D y _).trans (toralBinomial_def ..).symm
  | algebraMap r =>
    refine ⟨r, ?_, fun hU => ?_⟩
    · rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K₀ (AddMonoidAlgebra K₀ Y), AlgHom.commutes,
        Algebra.algebraMap_self_apply]
    · have : (⟨_, hU⟩ : integralForm D K₀) = r • 1 := Subtype.ext <|
        (((torusAlgHom D v₀).restrictScalars ℤ[T;T⁻¹]).commutes r).trans
          (Algebra.algebraMap_eq_smul_one r)
      rw [this, one_tmul_smul, ← Algebra.TensorProduct.one_def, smul_assoc, one_smul]
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha, ha'⟩ := ihx
    obtain ⟨b, hb, hb'⟩ := ihy
    rw [← integralToralSubalgebra_def] at hx hy
    refine ⟨a + b, by rw [map_add, map_add, ha, hb], fun hU => ?_⟩
    have : (⟨_, hU⟩ : integralForm D K₀) = ⟨_, hmem hx⟩ + ⟨_, hmem hy⟩ :=
      Subtype.ext (map_add _ _ _)
    rw [this, TensorProduct.tmul_add, add_smul, ha', hb', map_add, add_smul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha, ha'⟩ := ihx
    obtain ⟨b, hb, hb'⟩ := ihy
    rw [← integralToralSubalgebra_def] at hx hy
    refine ⟨a * b, by rw [map_mul, map_mul, ha, hb], fun hU => ?_⟩
    have : ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, hU⟩ : integralForm D K₀) : IntegralFormBaseChange D k) =
        (1 ⊗ₜ ⟨_, hmem hx⟩) * (1 ⊗ₜ ⟨_, hmem hy⟩) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg _ (Subtype.ext (map_mul _ _ _))
    rw [this, mul_smul, hb', smul_algebra_smul_comm, ha', smul_smul, map_mul, mul_comm]

/-- On vectors of weight `μ`, the toral factor `[K_(d y); c choose t]` in `v^d` acts by
`[⟨μ, y⟩ + c choose t]` at `q^d`. -/
private theorem SatisfiesWeightLaws.toralBinomial_pow_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {m : M} (hm : m ∈ w μ) {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ) (t : ℕ) :
    ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, toralBinomial_pow_mem (D := D) d y c t⟩ : integralForm D K₀) :
        IntegralFormBaseChange D k) • m =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ d)
        (signedLaurentQuantumBinomial (D.pairing μ y + c) t) • m := by
  have hv := isGenericQuantumParameter_laurentParameter K₀
  have hz' : torusAlgHom D v₀ (groupAlgebraEval K₀ (d • y) (toralBinomialPolynomial (v₀ ^ d) c t)) =
      toralBinomial D v₀ (v₀ ^ d) (d • y) c t := by
    rw [torusAlgHom_groupAlgebraEval, toralBinomial_def]
  have hz : groupAlgebraEval K₀ (d • y) (toralBinomialPolynomial (v₀ ^ d) c t) ∈
      integralToralSubalgebra K₀ Y := by
    have := toralBinomial_pow_mem_integralFormTorus D hv d y c t
    rw [integralFormTorus_eq_map, ← hz'] at this
    obtain ⟨x, hx, hxz⟩ := this
    rwa [← torusAlgHom_injective D v₀ hxz]
  obtain ⟨a, ha, ha'⟩ := h.exists_torus_smul hm hz
  have hval : a = laurentEval (R := ℤ) (genericUnit ℤ ^ d)
      (signedLaurentQuantumBinomial (D.pairing μ y + c) t) := by
    refine FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] K₀ ?_
    rw [← ha, algebraMap_laurentEval_genericUnit_pow, weightChar_groupAlgebraEval]
    have h1 := laurentEval_zpow_toralBinomialPolynomial (laurentParameterUnit K₀ ^ d)
      (D.pairing μ y) c (m := t) (by
        rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit]
        exact quantumFactorial_ne_zero (hv.pow hd) t)
    rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit] at h1
    rw [← h1, map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast]
  rw [← algebraMap_laurentEval_genericUnit_pow, ← hval, ← ha' (hz' ▸ toralBinomial_pow_mem d y c t)]
  exact congrArg (· • m) (congrArg (fun x : integralForm D K₀ => (1 : k) ⊗ₜ[ℤ[T;T⁻¹]] x)
    (Subtype.ext hz'.symm))

/-- **Commutation of divided powers on a weight space.** For `x` of weight `μ` in a type-1 module
and `n = ⟨μ, hᵢ⟩`,
`Eᵢ^(a) Fᵢ^(b) x = ∑_{t ≤ min a b} [n + a - b choose t]_(qᵢ) Fᵢ^(b-t) Eᵢ^(a-t) x`. -/
theorem SatisfiesWeightLaws.dividedE_smul_dividedF_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {x : M} (hx : x ∈ w μ) (i : ι) (a b : ℕ) :
    specializedDividedE D k i a • specializedDividedF D k i b • x =
      ∑ t ∈ range (min a b + 1), laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i) + a - b) t) •
          specializedDividedF D k i (b - t) • specializedDividedE D k i (a - t) • x := by
  rw [← mul_smul, dividedE_mul_dividedF, sum_smul]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have harg : D.pairing (μ + (a - t) • D.root i) (D.coroot i) + (2 * t - a - b) =
      D.pairing μ (D.coroot i) + a - b := by
    rw [D.pairing_add_nsmul_root_coroot_self, Nat.cast_sub hta]
    ring
  rw [mul_smul, mul_smul, h.toralBinomial_pow_smul (h.dividedE_smul_mem hx i _)
    (D.symmetrizer_pos i), smul_algebra_smul_comm, harg]

/-- **Commutation of divided powers on a weight space**, in the other order. For `x` of weight `μ`
in a type-1 module and `n = ⟨μ, hᵢ⟩`,
`Fᵢ^(a) Eᵢ^(b) x = ∑_{t ≤ min a b} [-n + a - b choose t]_(qᵢ) Eᵢ^(b-t) Fᵢ^(a-t) x`. -/
theorem SatisfiesWeightLaws.dividedF_smul_dividedE_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {x : M} (hx : x ∈ w μ) (i : ι) (a b : ℕ) :
    specializedDividedF D k i a • specializedDividedE D k i b • x =
      ∑ t ∈ range (min a b + 1), laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (-D.pairing μ (D.coroot i) + a - b) t) •
          specializedDividedE D k i (b - t) • specializedDividedF D k i (a - t) • x := by
  rw [← mul_smul, dividedF_mul_dividedE, sum_smul]
  refine sum_congr rfl fun t ht => ?_
  have hta : t ≤ a := by rw [mem_range] at ht; omega
  have harg : D.pairing (μ - (a - t) • D.root i) (-D.coroot i) + (2 * t - a - b) =
      -D.pairing μ (D.coroot i) + a - b := by
    rw [map_neg, D.pairing_sub_nsmul_root_coroot_self, Nat.cast_sub hta]
    ring
  rw [mul_smul, mul_smul, h.toralBinomial_pow_smul (h.dividedF_smul_mem hx i _)
    (D.symmetrizer_pos i), smul_algebra_smul_comm, harg]

end QuantizedEnvelopingAlgebra

end TauCeti
