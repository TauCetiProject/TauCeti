/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Triangular
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.BaseChange
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation
public import TauCeti.Algebra.Module.GradedModule.Internal
import Mathlib.Data.Set.Finite.List
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.DirectSum.Internal

/-!
# The lattices `V_A(λ) = U_A · v_λ`

Let `A = ℤ[v, v⁻¹]` and let `K` be a field with an `A`-algebra structure, for instance `ℚ(v)`; write
`v` also for its image in `K`. For a Cartan datum `D` and a weight `λ ∈ X`, let `V(λ)` be the
highest-weight module `IrreducibleIntegrable D v λ` over `U_v`, with highest vector `v_λ`, and let
`U_A = integralForm D K` be Lusztig's integral form. The **Weyl lattice** `V_A(λ)` is the
`U_A`-submodule `U_A · v_λ` of `V(λ)` (Lusztig, *Quantum groups at roots of 1*, §1;
Andersen–Polo–Wen, §1.20).

When `v` is not a root of unity:

* `V_A(λ) = U_A^- · v_λ` (`mem_weylLattice_iff_negative`): by the triangular spanning
  `U_A = U_A^- U_A^0 U_A^+`, as `U_A^+` and `U_A^0` act on `v_λ` by scalars in `A`;
* `V_A(λ) = ⊕_μ V_A(λ)_μ` with `V_A(λ)_μ = V_A(λ) ∩ V(λ)_μ` (`weylLatticeWeight`,
  `iSup_weylLatticeWeight`, `iSupIndep_weylLatticeWeight`), and `V_A(λ)_λ = A v_λ`
  (`weylLatticeWeight_self`); this is an internal grading of the `A`-module `V_A(λ)`
  (`weylLatticeGrading`);
* `[K_y; c choose m]` acts on `V_A(λ)_μ` by the Laurent Gaussian `[⟨μ, y⟩ + c choose m]_v`
  (`toralBinomial_smul_of_mem_weylLatticeWeight`);
* each `V_A(λ)_μ` is spanned by the words `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ) v_λ` of weight `λ - μ`,
  finitely many as the simple roots are linearly independent, so it is finitely generated
  (`fg_weylLatticeWeight`);
* `Eᵢ^(r) Fᵢ^(j+r) v_λ = [⟨λ, hᵢ⟩ - j choose r]_(vᵢ) Fᵢ^(j) v_λ`, for every weight vector killed
  by `Eᵢ` (`quantumDividedPower_e_smul_quantumDividedPower_f_add_smul`), and for `r = 1`,
  `Eᵢ Fᵢ^(j+1) v_λ = [⟨λ, hᵢ⟩ - j]_(vᵢ) Fᵢ^(j) v_λ`
  (`e_smul_quantumDividedPower_f_succ_smul_highestVector`).

When `A → K` is injective, `V(λ)` and so each `V_A(λ)_μ` is torsion-free over `A`. When `K` is the
field of fractions of `A`, `K ⊗_A V_A(λ) ≅ V(λ)` (`weylLatticeBaseChangeEquiv`). For every
commutative `A`-algebra `R`, `R ⊗_A V_A(λ)` is an `R ⊗_A U_A`-module by
`TauCeti.CentralBaseChange.module`.

Checks: `V_A(0) = A v_0` with `U_A` acting by its counit (`weylLattice_zero`,
`smul_eq_integralFormCounit_smul_of_mem_weylLattice_zero`); in rank one, with `⟨λ, hᵢ⟩ = n ≥ 0`,
`V_A(λ)` is free over `A` with basis `Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, for every pair of lattices `X`, `Y`
(`weylLatticeBasisOfSubsingleton`), with examples for `A₁` on `X = ℤω` and on `X = ℤω ⊕ ℤ`.

Freeness of `V_A(λ)` and its rank `dim V(λ)` in general finite type are not proved here: they need
the upper bound on the fibre dimensions at every maximal ideal of `A`, for instance from global
bases.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113.
* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, §1.20 and Proposition 1.22.
-/

public section

open LaurentPolynomial Module
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)

/-! ### Elements of `U_A^0` and `U_A^+` acting by scalars -/

section Scalar

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]

/-- The elements of `U_v` acting on `m` by a scalar from `ℤ[v, v⁻¹]`, an `ℤ[v, v⁻¹]`-subalgebra. -/
private def scalarSubalgebra (m : M) : Subalgebra ℤ[T;T⁻¹] U where
  carrier := {x | ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m}
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by rw [mul_smul, hb, smul_comm, ha, smul_smul, map_mul, mul_comm]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [add_smul, ha, hb, map_add, add_smul]⟩
  algebraMap_mem' a := ⟨a, by
    rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K U, algebraMap_smul]⟩

omit [Algebra ℤ[T;T⁻¹] K] in
/-- When `[n]_u! = 0`, one of the inverted factors of `[T; c choose n]_u` is `0⁻¹ = 0`. -/
private theorem toralBinomialPolynomial_eq_zero {u : K} (c : ℤ) {n : ℕ}
    (h : quantumFactorial u n = 0) : toralBinomialPolynomial u c n = 0 := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [toralBinomialPolynomial_succ]
    rw [quantumFactorial_succ, mul_eq_zero] at h
    rcases h with h | h
    · rw [ih h, zero_mul]
    · have h0 : u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)) = 0 := by
        rw [quantumInteger_def, div_eq_zero_iff] at h
        refine h.elim id fun h => ?_
        rw [zpow_neg, ← inv_zpow, ← sub_eq_zero.mp h, sub_self]
      rw [h0, inv_zero, map_zero, zero_mul, mul_zero]

/-- On a weight vector, the toral part `U_A^0` of the integral form acts by scalars from
`ℤ[v, v⁻¹]`. -/
theorem exists_smul_eq_of_mem_integralFormTorus {mu : X} {m : M}
    (hm : m ∈ weightSpace D v M mu) {x : U} (hx : x ∈ integralFormTorus D K) :
    ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m := by
  suffices integralFormTorus D K ≤ scalarSubalgebra m from this hx
  rw [integralFormTorus_def, Algebra.adjoin_le_iff]
  rintro _ (⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩)
  · exact ⟨T (D.pairing mu y), by
    rw [algebraMap_T_eq_laurentParameter_zpow]; exact mem_weightSpace.mp hm y⟩
  · by_cases hn : quantumFactorial v n = 0
    · exact ⟨0, by simp [toralBinomial_def, toralBinomialPolynomial_eq_zero c hn]⟩
    · exact ⟨_, toralBinomial_smul_of_k_smul_zpow (D := D) (mem_weightSpace.mp hm y) c hn⟩

/-- On a vector killed by every `Eᵢ`, the positive part `U_A^+` of the integral form acts by
scalars from `ℤ[v, v⁻¹]`. -/
theorem exists_smul_eq_of_mem_integralFormPositive {m : M} (hm : ∀ i, e D v i • m = 0) {x : U}
    (hx : x ∈ integralFormPositive D K) :
    ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m := by
  suffices integralFormPositive D K ≤ scalarSubalgebra m from this hx
  rw [integralFormPositive_def, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨i, n⟩, rfl⟩
  rcases n with _ | n
  · exact ⟨1, by simp⟩
  · refine ⟨0, ?_⟩
    dsimp only
    rw [map_zero, zero_smul, quantumDividedPower_def, smul_assoc, pow_succ, mul_smul, hm,
      smul_zero, smul_zero]

end Scalar

/-! ### The lattice -/

variable (D K) in
/-- The **Weyl lattice** `V_A(λ) = U_A · v_λ` in the highest-weight module `V(λ)` over `K`, the
`U_A`-submodule generated by the highest vector. -/
noncomputable def weylLattice (lam : X) :
    Submodule (integralForm D K) (IrreducibleIntegrable D v lam) :=
  Submodule.span (integralForm D K) {highestVector D v lam}

variable {lam : X}

theorem highestVector_mem_weylLattice : highestVector D v lam ∈ weylLattice D K lam :=
  Submodule.subset_span rfl

/-- The elements of `V_A(λ)` are the `x v_λ`, `x ∈ U_A`. -/
theorem mem_weylLattice_iff {w : IrreducibleIntegrable D v lam} :
    w ∈ weylLattice D K lam ↔ ∃ x ∈ integralForm D K, x • highestVector D v lam = w := by
  rw [weylLattice, Submodule.mem_span_singleton]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem smul_mem_weylLattice {x : U} (hx : x ∈ integralForm D K) {w : IrreducibleIntegrable D v lam}
    (hw : w ∈ weylLattice D K lam) : x • w ∈ weylLattice D K lam :=
  (weylLattice D K lam).smul_mem ⟨x, hx⟩ hw

/-- **`V_A(λ) = U_A^- · v_λ`**: when `v` is not a root of unity, the elements of `V_A(λ)` are the
`x v_λ` with `x` in the negative part `U_A^-` of the integral form. -/
theorem mem_weylLattice_iff_negative (hv : IsGenericQuantumParameter v)
    {w : IrreducibleIntegrable D v lam} :
    w ∈ weylLattice D K lam ↔
      ∃ x ∈ integralFormNegative D K, x • highestVector D v lam = w := by
  refine ⟨fun hw => ?_, fun ⟨x, hx, h⟩ =>
    mem_weylLattice_iff.mpr ⟨x, integralFormNegative_le_integralForm D K hx, h⟩⟩
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hw
  let φ := (LinearMap.toSpanSingleton U _ (highestVector D v lam)).restrictScalars ℤ[T;T⁻¹]
  let N := (Subalgebra.toSubmodule (integralFormNegative D K)).map φ
  have hN (a : ℤ[T;T⁻¹]) {w} (hw : w ∈ N) : algebraMap ℤ[T;T⁻¹] K a • w ∈ N := by
    rw [algebraMap_smul]; exact N.smul_mem a hw
  have hT : Subalgebra.toSubmodule (integralFormNegative D K) *
      Subalgebra.toSubmodule (integralFormTorus D K) ≤ N.comap φ :=
    Submodule.mul_le.mpr fun n hn t ht => by
      obtain ⟨b, hb⟩ := exists_smul_eq_of_mem_integralFormTorus highestVector_mem_weightSpace ht
      change (n * t) • highestVector D v lam ∈ N
      rw [mul_smul, hb, smul_comm]
      exact hN b ⟨n, hn, rfl⟩
  have hTP : Subalgebra.toSubmodule (integralFormNegative D K) *
      Subalgebra.toSubmodule (integralFormTorus D K) *
        Subalgebra.toSubmodule (integralFormPositive D K) ≤ N.comap φ :=
    Submodule.mul_le.mpr fun n hn p hp => by
      obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_integralFormPositive e_smul_highestVector hp
      have h : n • highestVector D v lam ∈ N := hT hn
      change (n * p) • highestVector D v lam ∈ N
      rw [mul_smul, ha, smul_comm]
      exact hN a h
  exact hTP ((toSubmodule_integralForm_eq_mul (D := D) (K := K) hv) ▸
    (Subalgebra.mem_toSubmodule _).mpr hx)

/-! ### The weight decomposition -/

section Weights

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]

/-- `Fᵢ^(n)` lowers the weight by `n αᵢ`. -/
theorem quantumDividedPower_f_smul_mem_weightSpace {mu : X} {m : M}
    (hm : m ∈ weightSpace D v M mu) (i : ι) (n : ℕ) (d : K) :
    quantumDividedPower d (f D v i) n • m ∈ weightSpace D v M (mu - n • D.root i) := by
  rw [quantumDividedPower_def, smul_assoc]
  refine Submodule.smul_mem _ _ ?_
  simpa using list_prod_f_smul_mem_weightSpace hm (List.replicate n i)

/-- A word in the divided powers `Fᵢ^(n)` maps a weight vector to a weight vector. -/
theorem exists_mem_weightSpace_of_mem_closure {mu : X} {m : M} (hm : m ∈ weightSpace D v M mu)
    {x : U} (hx : x ∈ Submonoid.closure (Set.range fun p : ι × ℕ => quantumDividedPower
      (v ^ D.symmetrizer p.1) (f D v p.1) p.2)) :
    ∃ nu, x • m ∈ weightSpace D v M nu := by
  induction hx using Submonoid.closure_induction generalizing m mu with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    exact ⟨_, quantumDividedPower_f_smul_mem_weightSpace hm i n _⟩
  | one => exact ⟨mu, by rwa [one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨nu, hnu⟩ := hy hm
    obtain ⟨nu', hnu'⟩ := hx hnu
    exact ⟨nu', by rwa [mul_smul]⟩

end Weights

variable (D K) in
/-- The weight piece `V_A(λ)_μ = V_A(λ) ∩ V(λ)_μ`, an `ℤ[v, v⁻¹]`-submodule of `V(λ)`. -/
noncomputable def weylLatticeWeight (lam mu : X) :
    Submodule ℤ[T;T⁻¹] (IrreducibleIntegrable D v lam) :=
  (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] ⊓
    (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars ℤ[T;T⁻¹]

theorem mem_weylLatticeWeight {mu : X} {w : IrreducibleIntegrable D v lam} :
    w ∈ weylLatticeWeight D K lam mu ↔
      w ∈ weylLattice D K lam ∧ w ∈ weightSpace D v (IrreducibleIntegrable D v lam) mu :=
  Iff.rfl

/-- **`V_A(λ) = Σ_μ V_A(λ)_μ`**, when `v` is not a root of unity. -/
theorem iSup_weylLatticeWeight (hv : IsGenericQuantumParameter v) :
    ⨆ mu, weylLatticeWeight D K lam mu = (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] := by
  refine le_antisymm (iSup_le fun mu => inf_le_left) fun w hw => ?_
  obtain ⟨x, hx, rfl⟩ := (mem_weylLattice_iff_negative hv).mp hw
  rw [mem_integralFormNegative_iff] at hx
  clear hw
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    have hxA : x ∈ integralForm D K := integralFormNegative_le_integralForm D K
      (mem_integralFormNegative_iff.mpr (Submodule.subset_span hx'))
    obtain ⟨nu, hnu⟩ := exists_mem_weightSpace_of_mem_closure highestVector_mem_weightSpace hx'
    exact Submodule.mem_iSup_of_mem nu ⟨mem_weylLattice_iff.mpr ⟨x, hxA, rfl⟩, hnu⟩
  | zero => rw [zero_smul]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [add_smul]; exact add_mem ihx ihy
  | smul a x _ ih => rw [smul_assoc]; exact Submodule.smul_mem _ a ih

/-- **The weight pieces are independent**, when `v` is not a root of unity: together with
`iSup_weylLatticeWeight`, `V_A(λ) = ⊕_μ V_A(λ)_μ`. -/
theorem iSupIndep_weylLatticeWeight (hv : IsGenericQuantumParameter v) :
    iSupIndep (weylLatticeWeight D K lam) := by
  refine iSupIndep.mono (s := fun mu =>
    (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars ℤ[T;T⁻¹])
    (fun mu => ?_) fun mu => inf_le_right
  dsimp only
  rw [disjoint_iff]
  simp_rw [← Submodule.restrictScalars_iSup]
  rw [← Submodule.restrictScalars_inf, Submodule.restrictScalars_eq_bot_iff, ← disjoint_iff]
  exact iSupIndep_weightSpace hv mu

/-- **The toral binomials on `V_A(λ)_μ`**: `[K_y; c choose m]` acts on a vector of weight `μ` by
the Laurent Gaussian `[⟨μ, y⟩ + c choose m]_v`, when `v` is not a root of unity. -/
theorem toralBinomial_smul_of_mem_weylLatticeWeight (hv : IsGenericQuantumParameter v) {mu : X}
    {w : IrreducibleIntegrable D v lam} (hw : w ∈ weylLatticeWeight D K lam mu) (y : Y) (c : ℤ)
    (m : ℕ) :
    toralBinomial D v v y c m • w = signedLaurentQuantumBinomial (D.pairing mu y + c) m • w := by
  rw [toralBinomial_smul_of_k_smul_zpow (D := D) (mem_weightSpace.mp hw.2 y) c
    (quantumFactorial_ne_zero hv m), algebraMap_smul]

/-! ### Words in the divided powers and finite generation -/

section Words

variable (D K) in
/-- The word `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ)` in the divided powers, for
`l = [(i₁, n₁), …, (iₖ, nₖ)]`. -/
private noncomputable def fWord (l : List (ι × ℕ)) : U :=
  (l.map fun p => quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod

variable (D) in
/-- The weight `n₁ α_(i₁) + ⋯ + nₖ α_(iₖ)` by which `fWord l` lowers weights. -/
private def wordWeight (l : List (ι × ℕ)) : X := (l.map fun p => p.2 • D.root p.1).sum

private theorem fWord_cons (p : ι × ℕ) (l : List (ι × ℕ)) :
    fWord D K (p :: l) =
      quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2 * fWord D K l := by
  simp [fWord]

private theorem fWord_smul_mem_weightSpace {M : Type*} [AddCommGroup M] [Module K M]
    [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M] {mu : X} {m : M}
    (hm : m ∈ weightSpace D v M mu) (l : List (ι × ℕ)) :
    fWord D K l • m ∈ weightSpace D v M (mu - wordWeight D l) := by
  induction l with
  | nil => simpa [fWord, wordWeight] using hm
  | cons p l ih =>
    rw [fWord_cons, mul_smul]
    convert quantumDividedPower_f_smul_mem_weightSpace ih p.1 p.2 _ using 2
    simp only [wordWeight, List.map_cons, List.sum_cons]
    abel

private theorem fWord_mem_integralForm (l : List (ι × ℕ)) : fWord D K l ∈ integralForm D K :=
  Subalgebra.list_prod_mem _ fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact quantumDividedPower_f_mem_integralForm p.1 p.2

private theorem fWord_filter (l : List (ι × ℕ)) :
    fWord D K (l.filter fun p => 0 < p.2) = fWord D K l ∧
      wordWeight D (l.filter fun p => 0 < p.2) = wordWeight D l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · refine ⟨by simp [h, fWord_cons, ih.1], ?_⟩
      simp only [wordWeight, List.filter_cons, h, lt_self_iff_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, zero_smul, zero_add] at ih ⊢
      exact ih.2
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, fWord_cons, ih.1, true_and]
      simp only [wordWeight, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih.2]

private theorem exists_fWord_eq {x : U} (hx : x ∈ Submonoid.closure (Set.range fun p : ι × ℕ =>
      quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2)) :
    ∃ l, fWord D K l = x := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨[p], by simp [fWord]⟩
  | one => exact ⟨[], by simp [fWord]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l₁, rfl⟩ := hx
    obtain ⟨l₂, rfl⟩ := hy
    exact ⟨l₁ ++ l₂, by simp [fWord]⟩

/-- The content `Σⱼ single iⱼ nⱼ` of `l = [(i₁, n₁), …, (iₖ, nₖ)]`. -/
private noncomputable def wordContent (l : List (ι × ℕ)) : ι →₀ ℕ :=
  (l.map fun p => Finsupp.single p.1 p.2).sum

omit [DecidableEq ι] in
private theorem wordWeight_eq_linearCombination (l : List (ι × ℕ)) :
    wordWeight D l =
      Finsupp.linearCombination ℤ D.root ((wordContent l).mapRange (↑) Nat.cast_zero) := by
  induction l with
  | nil => simp [wordWeight, wordContent]
  | cons p l ih =>
    simp only [wordWeight, wordContent, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finsupp.mapRange_add (by simp), map_add, Finsupp.mapRange_single,
      Finsupp.linearCombination_single, natCast_zsmul]

omit [DecidableEq ι] in
private theorem sum_wordContent (l : List (ι × ℕ)) :
    ((wordContent l).sum fun _ n => n) = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [wordContent]
  | cons p l ih =>
    simp only [wordContent, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl, ih]

omit [DecidableEq ι] in
/-- Words of the same weight have the same content, as the simple roots are linearly
independent. -/
private theorem wordContent_eq_of_wordWeight_eq {l l' : List (ι × ℕ)}
    (h : wordWeight D l = wordWeight D l') : wordContent l = wordContent l' :=
  Finsupp.mapRange_injective _ _ Nat.cast_injective (D.linearIndependent_root (by
    rw [← wordWeight_eq_linearCombination, ← wordWeight_eq_linearCombination, h]))

omit [DecidableEq ι] in
variable (D) in
/-- The lists with positive entries of a given weight, finitely many since the simple roots are
linearly independent. -/
private theorem finite_setOf_wordWeight_eq (β : X) :
    {l : List (ι × ℕ) | (∀ p ∈ l, 0 < p.2) ∧ wordWeight D l = β}.Finite := by
  rcases {l : List (ι × ℕ) | (∀ p ∈ l, 0 < p.2) ∧ wordWeight D l = β}.eq_empty_or_nonempty with
    h | ⟨l₀, -, hl₀⟩
  · rw [h]; exact Set.finite_empty
  -- All such lists have the content of `l₀`, so bounded length and entries.
  set c := wordContent l₀
  set N := c.sum fun _ n => n
  let s : Finset (ι × ℕ) := c.support ×ˢ Finset.range (N + 1)
  refine ((List.finite_length_le s N).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hpos, hl⟩
  have hcl : wordContent l = c := wordContent_eq_of_wordWeight_eq (hl.trans hl₀.symm)
  have hN : (l.map Prod.snd).sum = N := by rw [← sum_wordContent, hcl]
  have hmem (p : ι × ℕ) (hp : p ∈ l) : p ∈ s := by
    have h1 : Finsupp.single p.1 p.2 ≤ wordContent l :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have h2 : p.2 ≤ N := hN ▸ List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simp only [s, Finset.mem_product, Finsupp.mem_support_iff, Finset.mem_range]
    refine ⟨fun h0 => ?_, by omega⟩
    have := h1 p.1
    rw [Finsupp.single_eq_same, hcl, h0] at this
    exact (hpos p hp).ne' (Nat.le_zero.mp this)
  refine ⟨l.attach.map fun p => ⟨p.val, hmem p.val p.property⟩, ?_, ?_⟩
  · change (l.attach.map _).length ≤ N
    rw [List.length_map, List.length_attach, ← hN]
    simpa using List.length_le_sum_of_one_le (l.map Prod.snd) fun i hi => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact hpos p hp
  · simp [List.map_attach_eq_pmap]

omit [DecidableEq ι] in
/-- The only list with positive entries of weight `0` is the empty one. -/
private theorem eq_nil_of_wordWeight_eq_zero {l : List (ι × ℕ)} (hpos : ∀ p ∈ l, 0 < p.2)
    (h : wordWeight D l = 0) : l = [] := by
  have hc : wordContent l = 0 :=
    wordContent_eq_of_wordWeight_eq (l' := []) (by rw [h]; simp [wordWeight])
  have hs : (l.map Prod.snd).sum = 0 := by rw [← sum_wordContent, hc]; simp
  rcases l with _ | ⟨p, l⟩
  · rfl
  · have := hpos p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hs
    omega

end Words

/-- **`V_A(λ)_μ` is spanned by the words of weight `λ - μ` in the divided powers on `v_λ`**, when
`v` is not a root of unity: the `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ) v_λ` with `nⱼ > 0` and
`n₁ α_(i₁) + ⋯ + nₖ α_(iₖ) = λ - μ`. -/
private theorem weylLatticeWeight_eq_span (hv : IsGenericQuantumParameter v) (mu : X) :
    weylLatticeWeight D K lam mu = Submodule.span ℤ[T;T⁻¹]
      ((fun l => fWord D K l • highestVector D v lam) ''
        {l | (∀ p ∈ l, 0 < p.2) ∧ wordWeight D l = lam - mu}) := by
  have hword (l : List (ι × ℕ)) (hl : wordWeight D l = lam - mu) :
      fWord D K l • highestVector D v lam ∈ weylLatticeWeight D K lam mu :=
    ⟨mem_weylLattice_iff.mpr ⟨_, fWord_mem_integralForm l, rfl⟩, by
      simpa [hl] using fWord_smul_mem_weightSpace (K := K) (M := IrreducibleIntegrable D v lam)
        highestVector_mem_weightSpace l⟩
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.mpr ?_)
  swap
  · rintro _ ⟨l, ⟨-, hl⟩, rfl⟩
    exact hword l hl
  set P := Submodule.span ℤ[T;T⁻¹]
      ((fun l => fWord D K l • highestVector D v lam) ''
        {l | (∀ p ∈ l, 0 < p.2) ∧ wordWeight D l = lam - mu})
  set Q := (⨆ nu ∈ ({mu}ᶜ : Set X),
    weightSpace D v (IrreducibleIntegrable D v lam) nu).restrictScalars ℤ[T;T⁻¹]
  -- Every word on `v_λ` lies in `P` or has another weight.
  have hPQ : w ∈ P ⊔ Q := by
    obtain ⟨x, hx, rfl⟩ := (mem_weylLattice_iff_negative hv).mp hw.1
    rw [mem_integralFormNegative_iff] at hx
    clear hw
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := exists_fWord_eq hx
      rw [← (fWord_filter l).1]
      by_cases hl : wordWeight D (l.filter fun p => 0 < p.2) = lam - mu
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, ⟨fun p hp => by
          simpa using (List.mem_filter.mp hp).2, hl⟩, rfl⟩)
      · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
          (lam - wordWeight D (l.filter fun p => 0 < p.2)) (Submodule.mem_iSup_of_mem ?_
            (fWord_smul_mem_weightSpace highestVector_mem_weightSpace _)))
        rintro h
        exact hl (by rw [Set.mem_singleton_iff] at h; rw [← h]; abel)
    | zero => rw [zero_smul]; exact zero_mem _
    | add x y _ _ ihx ihy => rw [add_smul]; exact add_mem ihx ihy
    | smul a x _ ih => rw [smul_assoc]; exact Submodule.smul_mem _ a ih
  obtain ⟨p, hp, r, hr, rfl⟩ := Submodule.mem_sup.mp hPQ
  have hpμ : p ∈ weightSpace D v (IrreducibleIntegrable D v lam) mu :=
    (Submodule.span_le (p := (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars
      ℤ[T;T⁻¹])).mpr (by rintro _ ⟨l, ⟨-, hl⟩, rfl⟩; exact (hword l hl).2) hp
  have hr0 : r = 0 := by
    have hrμ : r ∈ weightSpace D v (IrreducibleIntegrable D v lam) mu := by
      simpa using sub_mem hw.2 hpμ
    exact (Submodule.disjoint_def.mp ((iSupIndep_weightSpace hv).disjoint_biSup
      (Set.notMem_compl_iff.mpr rfl))) r hrμ hr
  rwa [hr0, add_zero]

/-- **Each `V_A(λ)_μ` is a finitely generated `ℤ[v, v⁻¹]`-module**, when `v` is not a root of
unity. -/
theorem fg_weylLatticeWeight (hv : IsGenericQuantumParameter v) (mu : X) :
    (weylLatticeWeight D K lam mu).FG := by
  rw [weylLatticeWeight_eq_span hv]
  exact Submodule.fg_def.mpr ⟨_, ((finite_setOf_wordWeight_eq D _).image _), rfl⟩

/-- **`V_A(λ)_λ = A v_λ`**, when `v` is not a root of unity: the only word of weight `0` in the
divided powers is the empty one. -/
theorem weylLatticeWeight_self (hv : IsGenericQuantumParameter v) :
    weylLatticeWeight D K lam lam = ℤ[T;T⁻¹] ∙ highestVector D v lam := by
  have h : {l : List (ι × ℕ) | (∀ p ∈ l, 0 < p.2) ∧ wordWeight D l = lam - lam} = {[]} :=
    Set.ext fun l => ⟨fun hl => eq_nil_of_wordWeight_eq_zero hl.1 (by rw [hl.2, sub_self]),
      by rintro rfl; simp [wordWeight]⟩
  rw [weylLatticeWeight_eq_span hv, h, Set.image_singleton]
  simp [fWord]

/-! ### The weight grading -/

section Grading

variable [DecidableEq X]

variable (D lam) in
/-- **The weight grading** `V_A(λ) = ⊕_μ V_A(λ)_μ` of the Weyl lattice, as an internal grading of
the `ℤ[v, v⁻¹]`-module `V_A(λ)`, when `v` is not a root of unity. -/
noncomputable def weylLatticeGrading (hv : IsGenericQuantumParameter v) :
    InternalGrading ℤ[T;T⁻¹] (weylLattice D K lam) X :=
  InternalGrading.map
    ⟨fun mu => (weylLatticeWeight D K lam mu).comap
        ((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]).subtype,
      DirectSum.isInternal_submodule_comap_subtype
        (iSupIndep_weylLatticeWeight hv)
        (iSup_weylLatticeWeight hv)⟩
    ((Submodule.restrictScalarsEquiv (S := ℤ[T;T⁻¹]) (p := weylLattice D K lam)).restrictScalars
      ℤ[T;T⁻¹])

/-- The degree-`μ` piece of `V_A(λ)` consists of its vectors of weight `μ`. -/
theorem mem_weylLatticeGrading_piece (hv : IsGenericQuantumParameter v) {mu : X}
    {w : weylLattice D K lam} :
    w ∈ (weylLatticeGrading D lam hv).piece mu ↔
      (w : IrreducibleIntegrable D v lam) ∈ weightSpace D v (IrreducibleIntegrable D v lam) mu := by
  rw [weylLatticeGrading, InternalGrading.mem_map_piece_iff]
  exact and_iff_right w.property

theorem highestVector_mem_weylLatticeGrading_piece (hv : IsGenericQuantumParameter v) :
    (⟨highestVector D v lam, highestVector_mem_weylLattice⟩ : weylLattice D K lam) ∈
      (weylLatticeGrading D lam hv).piece lam :=
  (mem_weylLatticeGrading_piece hv).mpr highestVector_mem_weightSpace

/-- The degree-`λ` piece of `V_A(λ)` is `A v_λ`. -/
theorem weylLatticeGrading_piece_self (hv : IsGenericQuantumParameter v) :
    (weylLatticeGrading D lam hv).piece lam =
      ℤ[T;T⁻¹] ∙
        (⟨highestVector D v lam, highestVector_mem_weylLattice⟩ : weylLattice D K lam) := by
  ext w
  rw [mem_weylLatticeGrading_piece, Submodule.mem_span_singleton]
  have h := congrArg (w.val ∈ ·) (weylLatticeWeight_self (D := D) (lam := lam) hv)
  simp only [mem_weylLatticeWeight, w.property, true_and, eq_iff_iff,
    Submodule.mem_span_singleton] at h
  rw [h]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩, fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩⟩

end Grading

/-! ### Torsion-freeness and base change to `K` -/

/-- `V(λ)`, and so every `V_A(λ)_μ`, is torsion-free over `ℤ[v, v⁻¹]` when `ℤ[v, v⁻¹] → K` is
injective. -/
instance [FaithfulSMul ℤ[T;T⁻¹] K] :
    Module.IsTorsionFree ℤ[T;T⁻¹] (IrreducibleIntegrable D v lam) :=
  Module.IsTorsionFree.trans (R := K)

/-- When `vᵢ ≠ vᵢ⁻¹` for every `i`, `V_A(λ)` spans `V(λ)` over `K`. -/
theorem span_weylLattice_eq_top
    (hv : ∀ i, v ^ D.symmetrizer i - (v ^ D.symmetrizer i)⁻¹ ≠ 0) :
    Submodule.span K (weylLattice D K lam : Set (IrreducibleIntegrable D v lam)) = ⊤ := by
  refine eq_top_iff.mpr ((span_list_prod_f_smul_highestVector_eq_top
    (laurentParameter_ne_zero K)).symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨l, rfl⟩
  refine mem_weylLattice_iff.mpr ⟨_, ?_, rfl⟩
  exact Subalgebra.list_prod_mem _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact f_mem_integralForm (hv i)

section FractionField

variable [IsFractionRing ℤ[T;T⁻¹] K]

variable (D K lam) in
/-- Over the field of fractions `K` of `ℤ[v, v⁻¹]`, the inclusion `V_A(λ) → V(λ)` exhibits `V(λ)`
as the base change of `V_A(λ)` to `K`. -/
theorem isBaseChange_weylLattice :
    IsBaseChange K ((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]).subtype :=
  Submodule.isBaseChange_subtype_of_span_eq_top _ (nonZeroDivisors ℤ[T;T⁻¹])
    (span_weylLattice_eq_top fun i =>
      ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)).sub_inv_ne_zero)

variable (D K lam) in
/-- **`K ⊗_A V_A(λ) ≅ V(λ)`**, `c ⊗ w ↦ c • w`, over the field of fractions `K` of
`A = ℤ[v, v⁻¹]`. -/
noncomputable def weylLatticeBaseChangeEquiv :
    K ⊗[ℤ[T;T⁻¹]] ↥((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]) ≃ₗ[K]
      IrreducibleIntegrable D v lam :=
  (isBaseChange_weylLattice D K lam).equiv

@[simp]
theorem weylLatticeBaseChangeEquiv_tmul (c : K)
    (w : (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]) :
    weylLatticeBaseChangeEquiv D K lam (c ⊗ₜ w) = c • (w : IrreducibleIntegrable D v lam) :=
  IsBaseChange.equiv_tmul _ c w

end FractionField

/-! ### `Eᵢ` on the divided powers `Fᵢ^(j) v_λ` -/

/-- `Eᵢ Fᵢ^(j+1) v_λ = [⟨λ, hᵢ⟩ - j]_(vᵢ) Fᵢ^(j) v_λ` for the divided powers in `vᵢ = v^(dᵢ)`, when
`v` is not a root of unity. -/
theorem e_smul_quantumDividedPower_f_succ_smul_highestVector (hv : IsGenericQuantumParameter v)
    (i : ι) (j : ℕ) :
    e D v i • quantumDividedPower (v ^ D.symmetrizer i) (f D v i) (j + 1) •
        highestVector D v lam =
      quantumInteger (v ^ D.symmetrizer i) (D.coweight lam i - j) •
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam := by
  have hj := quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) (j + 1)
  rw [quantumFactorial_succ] at hj
  rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc,
    smul_comm (e D v i), e_smul_f_pow_succ_smul highestVector_mem_weightSpace,
    e_smul_highestVector, smul_zero, zero_add, smul_smul, smul_smul, ← D.coweight_def,
    quantumFactorial_succ]
  congr 1
  have h1 := left_ne_zero_of_mul hj
  have h2 := right_ne_zero_of_mul hj
  field_simp

/-- On a vector `m` of weight `μ` killed by `Eᵢ`,
`Eᵢ^(r) Fᵢ^(j+r) m = [⟨μ, hᵢ⟩ - j choose r]_(vᵢ) Fᵢ^(j) m` for the divided powers in `vᵢ = v^(dᵢ)`,
when `[j+r]_(vᵢ)! ≠ 0`. -/
theorem quantumDividedPower_e_smul_quantumDividedPower_f_add_smul {M : Type*} [AddCommGroup M]
    [Module K M] [Module U M] [IsScalarTower K U M] {mu : X} {m : M}
    (hm : m ∈ weightSpace D v M mu) {i : ι} (he : e D v i • m = 0) {r j : ℕ}
    (hq : quantumFactorial (v ^ D.symmetrizer i) (j + r) ≠ 0) :
    quantumDividedPower (v ^ D.symmetrizer i) (e D v i) r •
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) (j + r) • m =
      laurentEval (R := ℤ) (laurentParameterUnit K ^ D.symmetrizer i)
          (signedLaurentQuantumBinomial (D.pairing mu (D.coroot i) - j) r) •
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • m := by
  have hk : k D v (D.simpleTorus i) • m =
      (((laurentParameterUnit K ^ D.symmetrizer i) ^ D.pairing mu (D.coroot i) : Kˣ) : K) • m := by
    rw [mem_weightSpace.mp hm, D.simpleTorus_def, map_nsmul, nsmul_eq_mul,
      Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, val_laurentParameterUnit,
      ← zpow_natCast, ← zpow_mul]
  have he' {s : ℕ} (hs : s ≠ 0) :
      quantumDividedPower (v ^ D.symmetrizer i) (e D v i) s • m = 0 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rw [quantumDividedPower_def, smul_assoc, pow_succ, mul_smul, he, smul_zero, smul_zero]
  have h := laurentEval_zpow_toralBinomialPolynomial (laurentParameterUnit K ^ D.symmetrizer i)
    (D.pairing mu (D.coroot i)) (-j) (m := r)
    (by simpa using quantumFactorial_ne_zero_of_le (Nat.le_add_left r j) hq)
  rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit, ← sub_eq_add_neg] at h
  rw [← mul_smul, quantumDividedPower_e_mul_quantumDividedPower_f i r (j + r)
      (by rwa [Nat.max_eq_right (Nat.le_add_left r j)]),
    Nat.min_eq_left (Nat.le_add_left r j), Finset.sum_range_succ, add_smul, Finset.sum_smul,
    Finset.sum_eq_zero fun t ht => by
      rw [mul_smul, he' (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp ht)), smul_zero], zero_add,
    Nat.sub_self, quantumDividedPower_zero, mul_one, Nat.add_sub_cancel, mul_smul,
    show 2 * (r : ℤ) - r - ((j + r : ℕ) : ℤ) = -j by push_cast; ring,
    toralBinomial_smul_of_k_smul D _ hk, h, smul_comm]

/-! ### The checks: `λ = 0` and rank one -/

section Zero

omit [Algebra ℤ[T;T⁻¹] K] in
/-- On `V(0)` every element of `U` acts by its counit. -/
theorem smul_highestVector_zero {q : K} (x : QuantizedEnvelopingAlgebra D q) :
    x • highestVector D q (0 : X) = counitAlgHom D q x • highestVector D q 0 := by
  let S : Subalgebra K (QuantizedEnvelopingAlgebra D q) :=
    { carrier := {x | x • highestVector D q (0 : X) = counitAlgHom D q x • highestVector D q 0}
      mul_mem' := fun {x y} (hx : _ = _) (hy : _ = _) => by
        change _ = _
        rw [mul_smul, hy, smul_comm x, hx, map_mul, smul_smul, mul_comm]
      add_mem' := fun {x y} (hx : _ = _) (hy : _ = _) => by
        change _ = _
        rw [add_smul, hx, hy, map_add, add_smul]
      algebraMap_mem' := fun c => by simp [algebraMap_smul] }
  suffices h : (⊤ : Subalgebra K (QuantizedEnvelopingAlgebra D q)) ≤ S from h trivial
  rw [← adjoin_range_generator, Algebra.adjoin_le_iff]
  rintro _ ⟨i | i | y, rfl⟩
  · simp [S]
  · have := f_pow_toNat_succ_smul_highestVector_eq_zero (D := D) (q := q) (lam := 0) i
    simp only [CartanDatum.coweight_zero, Int.toNat_zero, zero_add, pow_one] at this
    simp [S, this]
  · simp [S]

/-- **Check `λ = 0`**: `V_A(0) = A v_0`. -/
theorem weylLattice_zero :
    (weylLattice D K (0 : X)).restrictScalars ℤ[T;T⁻¹] =
      ℤ[T;T⁻¹] ∙ highestVector D (laurentParameter K) (0 : X) := by
  refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    highestVector_mem_weylLattice)
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hw
  obtain ⟨a, ha⟩ := counitAlgHom_mem_range_of_mem_integralForm hx
  rw [smul_highestVector_zero, ← ha, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `U_A` acts on `V_A(0)` by the counit `U_A → A`, which is defined when `A → K` is injective. -/
theorem smul_eq_integralFormCounit_smul_of_mem_weylLattice_zero [FaithfulSMul ℤ[T;T⁻¹] K]
    (x : integralForm D K) {w : IrreducibleIntegrable D (laurentParameter K) (0 : X)}
    (hw : w ∈ weylLattice D K 0) : x • w = integralFormCounit D K x • w := by
  obtain ⟨y, -, rfl⟩ := mem_weylLattice_iff.mp hw
  rw [Subalgebra.smul_def, ← mul_smul, smul_highestVector_zero, smul_highestVector_zero, map_mul,
    mul_smul, ← algebraMap_integralFormCounit (D := D) (K := K) x, algebraMap_smul]

end Zero

section RankOne

variable [Subsingleton ι]

private theorem exists_algebraMap_eq_quantumBinomial_pow (d m a : ℕ) :
    ∃ b : ℤ[T;T⁻¹], algebraMap ℤ[T;T⁻¹] K b = quantumBinomial (v ^ d) m a := by
  refine ⟨AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (d : ℤ))
    (laurentQuantumBinomial m a), ?_⟩
  rw [algebraMap_eq_laurentEval_laurentParameter, ← AlgHom.comp_apply,
    laurentEval_comp_mapDomainAlgHom_mulRight, laurentEval_laurentQuantumBinomial]
  simp

/-- In rank one, every word in the divided powers of `Fᵢ` is a Laurent multiple of a single
divided power. -/
private theorem exists_fWord_eq_smul (hv : IsGenericQuantumParameter v) (i : ι)
    (l : List (ι × ℕ)) : ∃ (b : ℤ[T;T⁻¹]) (N : ℕ),
      fWord D K l = algebraMap ℤ[T;T⁻¹] K b • quantumDividedPower (v ^ D.symmetrizer i)
        (f D v i) N := by
  induction l with
  | nil => exact ⟨1, 0, by simp [fWord]⟩
  | cons p l ih =>
    obtain ⟨b, N, h⟩ := ih
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_quantumBinomial_pow (K := K) (D.symmetrizer i)
      (p.2 + N) p.2
    refine ⟨c * b, p.2 + N, ?_⟩
    rw [fWord_cons, h, Subsingleton.elim p.1 i, mul_smul_comm,
      quantumDividedPower_mul_quantumDividedPower _
        (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) _), ← hc, smul_smul, map_mul,
      mul_comm]

/-- **Check (rank one)**: for a datum with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, the lattice
`V_A(λ)` is the `ℤ[v, v⁻¹]`-span of the divided powers `Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, when `v` is not
a root of unity. -/
theorem weylLattice_eq_span_of_subsingleton (hv : IsGenericQuantumParameter v) (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] = Submodule.span ℤ[T;T⁻¹]
      (Set.range fun j : Fin (n + 1) =>
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam) := by
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨x, hx, rfl⟩ := (mem_weylLattice_iff_negative hv).mp hw
    rw [mem_integralFormNegative_iff] at hx
    clear hw
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := exists_fWord_eq hx
      obtain ⟨b, N, h⟩ := exists_fWord_eq_smul (D := D) hv i l
      rw [h, smul_assoc, algebraMap_smul]
      refine Submodule.smul_mem _ b ?_
      rcases lt_or_ge N (n + 1) with hN | hN
      · exact Submodule.subset_span ⟨⟨N, hN⟩, rfl⟩
      · have hz := f_pow_toNat_succ_smul_highestVector_eq_zero (D := D) (q := v) (lam := lam) i
        rw [hn, Int.toNat_natCast] at hz
        rw [quantumDividedPower_def, smul_assoc, ← Nat.sub_add_cancel hN, pow_add, mul_smul, hz,
          smul_zero, smul_zero]
        exact zero_mem _
    | zero => rw [zero_smul]; exact zero_mem _
    | add x y _ _ ihx ihy => rw [add_smul]; exact add_mem ihx ihy
    | smul a x _ ih => rw [smul_assoc]; exact Submodule.smul_mem _ a ih
  · rintro _ ⟨j, rfl⟩
    exact mem_weylLattice_iff.mpr ⟨_, quantumDividedPower_f_mem_integralForm i j, rfl⟩

variable [FaithfulSMul ℤ[T;T⁻¹] K]

/-- In rank one, the divided powers `Fᵢ^(j) v_λ`, `0 ≤ j ≤ ⟨λ, hᵢ⟩ = n`, are linearly independent
over `ℤ[v, v⁻¹]`. -/
theorem linearIndependent_quantumDividedPower_f_smul_highestVector (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) :
    LinearIndependent ℤ[T;T⁻¹] fun j : Fin (n + 1) =>
      quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam := by
  have hv := isGenericQuantumParameter_laurentParameter K
  refine LinearIndependent.restrict_scalars' (K := K) _ ?_
  simp_rw [quantumDividedPower_def, smul_assoc]
  exact (linearIndependent_f_pow_smul_highestVector_of_subsingleton hv hn).units_smul
    fun j => Units.mk0 _ (inv_ne_zero (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) j))

/-- **Check (rank one)**: for a datum with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, `V_A(λ)` is
free over `ℤ[v, v⁻¹]` with basis `Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, whatever the lattices `X`, `Y`.
For `A₁` with `n = 2` this is `b₀, b₁ = F b₀, b₂ = F^(2) b₀`, and
`e_smul_quantumDividedPower_f_succ_smul_highestVector` gives `E b₁ = [2]_v b₀`. -/
noncomputable def weylLatticeBasisOfSubsingleton (i : ι) {n : ℕ} (hn : D.coweight lam i = n) :
    Basis (Fin (n + 1)) ℤ[T;T⁻¹] ((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]) :=
  (Basis.span (linearIndependent_quantumDividedPower_f_smul_highestVector i hn)).map
    (LinearEquiv.ofEq _ _ (weylLattice_eq_span_of_subsingleton
      (isGenericQuantumParameter_laurentParameter K) i hn).symm)

@[simp]
theorem coe_weylLatticeBasisOfSubsingleton_apply (i : ι) {n : ℕ} (hn : D.coweight lam i = n)
    (j : Fin (n + 1)) :
    (weylLatticeBasisOfSubsingleton (K := K) i hn j : IrreducibleIntegrable D v lam) =
      quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • highestVector D v lam := by
  simp [weylLatticeBasisOfSubsingleton, Basis.span_apply]

end RankOne

/-! ### Checks on `A₁` -/

section A₁

variable [FaithfulSMul ℤ[T;T⁻¹] K]

/-- Simply connected `A₁`, with `X = ℤω`: `V_A(nω)` is free over
`ℤ[v, v⁻¹]` on the divided powers `F^(j) v_(nω)`, `0 ≤ j ≤ n`. -/
example (n : ℕ) :
    let D₁ := CartanDatum.rankOne (2 • LinearMap.id : Module.Dual ℤ ℤ) 1 (by simp)
    ∃ b : Basis (Fin (n + 1)) ℤ[T;T⁻¹]
        ((weylLattice D₁ K (n • LinearMap.id)).restrictScalars ℤ[T;T⁻¹]),
      ∀ j, (b j : IrreducibleIntegrable D₁ v (n • LinearMap.id)) =
        quantumDividedPower v (f D₁ v ()) j • highestVector D₁ v (n • LinearMap.id) := by
  intro D₁
  have hn : D₁.coweight (n • LinearMap.id) () = n := by simp [D₁, CartanDatum.coweight_def]
  exact ⟨weylLatticeBasisOfSubsingleton () hn, fun j => by simp [D₁]⟩

/-- `A₁` with a central direction, `X = ℤω ⊕ ℤ` (`Y = ℤ²`, `h = e₁`, `α = 2e₁*`): `V_A(nω)` is
again free on the `F^(j) v_(nω)`, `0 ≤ j ≤ n`. -/
example (n : ℕ) :
    let D₂ := CartanDatum.rankOne
      (2 • LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0 : Module.Dual ℤ (Fin 2 → ℤ))
      (Pi.single 0 1) (by simp)
    let ω : Module.Dual ℤ (Fin 2 → ℤ) := LinearMap.proj 0
    ∃ b : Basis (Fin (n + 1)) ℤ[T;T⁻¹] ((weylLattice D₂ K (n • ω)).restrictScalars ℤ[T;T⁻¹]),
      ∀ j, (b j : IrreducibleIntegrable D₂ v (n • ω)) =
        quantumDividedPower v (f D₂ v ()) j • highestVector D₂ v (n • ω) := by
  intro D₂ ω
  have hn : D₂.coweight (n • ω) () = n := by simp [D₂, ω, CartanDatum.coweight_def]
  exact ⟨weylLatticeBasisOfSubsingleton () hn, fun j => by simp [D₂]⟩

/-- `A₁`, `λ = ω`: `E (F v_ω) = v_ω`. -/
example :
    let D₁ := CartanDatum.rankOne (2 • LinearMap.id : Module.Dual ℤ ℤ) 1 (by simp)
    e D₁ v () • quantumDividedPower v (f D₁ v ()) 1 • highestVector D₁ v LinearMap.id =
      highestVector D₁ v LinearMap.id := by
  intro D₁
  have hv := isGenericQuantumParameter_laurentParameter K
  have h := e_smul_quantumDividedPower_f_succ_smul_highestVector (D := D₁) (lam := LinearMap.id)
    hv () 0
  have hc : D₁.coweight LinearMap.id () = 1 := by simp [D₁, CartanDatum.coweight_def]
  have hs : D₁.symmetrizer () = 1 := CartanDatum.rankOne_symmetrizer _ _ _ _
  simpa [hc, hs, quantumInteger_one hv.sub_inv_ne_zero] using h

/-- `A₁`, `λ = 2ω`: on `b₀ = v_(2ω)`, `b₁ = F^(1) b₀`, `b₂ = F^(2) b₀`, `E b₁ = [2]_v b₀` and
`E b₂ = b₁`. -/
example :
    let D₁ := CartanDatum.rankOne (2 • LinearMap.id : Module.Dual ℤ ℤ) 1 (by simp)
    let b : ℕ → IrreducibleIntegrable D₁ v (2 • LinearMap.id) := fun j =>
      quantumDividedPower v (f D₁ v ()) j • highestVector D₁ v (2 • LinearMap.id)
    e D₁ v () • b 1 = quantumInteger v 2 • b 0 ∧ e D₁ v () • b 2 = b 1 := by
  intro D₁ b
  have hv := isGenericQuantumParameter_laurentParameter K
  have h (j : ℕ) := e_smul_quantumDividedPower_f_succ_smul_highestVector (D := D₁)
    (lam := 2 • LinearMap.id) hv () j
  have hc : D₁.coweight (2 • LinearMap.id) () = 2 := by simp [D₁, CartanDatum.coweight_def]
  have hs : D₁.symmetrizer () = 1 := CartanDatum.rankOne_symmetrizer _ _ _ _
  simp only [hc, hs, pow_one] at h
  exact ⟨by simpa [b] using h 0, by simpa [b, quantumInteger_one hv.sub_inv_ne_zero] using h 1⟩

end A₁

end TauCeti.QuantizedEnvelopingAlgebra
