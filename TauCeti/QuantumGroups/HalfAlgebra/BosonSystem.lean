/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DegreeWeight
public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Right
public import TauCeti.QuantumGroups.HalfAlgebra.TwoSidedBoson
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
public import TauCeti.QuantumGroups.TwoSidedBoson.System.Basic

import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Grading
import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Nilpotent.Basic

/-!
# The half algebra as a two-sided boson system

Let `f` be Lusztig's half algebra of a Cartan datum at `q`, graded by the multidegrees, such that
the quantum factorials `[n]!` are nonzero at every `qᵢ = q^(dᵢ)`. Multiplication by the generators
on the two sides, the two skew derivatives, and Kashiwara's operators for the strings on the left
and on the right make `f` a `TauCeti.BosonSystem` with parameters `qᵢ⁻¹` and `u = 1`.

Kashiwara's `f` is the half algebra at `q = v⁻¹`, for the bicharacter `v^(-(αᵢ, αⱼ))`. Its
parameters are the `vᵢ = v^(dᵢ)`, which are in the maximal ideal of the ring of rational functions
regular at `v = 0`. Lusztig's `f` is the half algebra at `q = v`, with parameters `vᵢ⁻¹`, which are
in the maximal ideal of the ring of rational functions regular at `v = ∞`.

The hypotheses on a `BosonSystem` are the commutation of the operators for the strings on the left
and on the right at different indices (`HalfAlgebra.Crystal.Right`), their multidegrees
(`HalfAlgebra.Crystal.Grading`), and the local nilpotence of the skew commutators with the
generators on the kernels of the skew derivatives (`HalfAlgebra.SkewDerivative.Nilpotent`).

## Main definitions

* `TauCeti.halfBosonSystem`: the system.

## Main results

* `TauCeti.isStringOperators_halfTwoSidedBoson`,
  `TauCeti.isStringOperators_flip_halfTwoSidedBoson`: `halfKashiwaraF`, `halfKashiwaraE` and
  `halfKashiwaraFRight`, `halfKashiwaraERight` are the operators for the strings of the two-sided
  boson action at one index, for every symmetric bicharacter.
* `TauCeti.isAdLocallyNilpotentOnKer_halfTwoSidedBoson`,
  `TauCeti.isAdLocallyNilpotentOnKer_flip_halfTwoSidedBoson`: the local nilpotence, for a Cartan
  datum.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3.
* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for the operators of both sides.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp (single)

/-! ### One index -/

section StringOperators

variable {K I : Type*} [Field K] [DecidableEq I] {χ : I → I → K} {hχ : ∀ i j, χ i j = χ j i}
  {i : I} {t : K}

variable (hp : χ i i = t⁻¹ ^ (-2 : ℤ)) (ht : χ i i = t ^ 2) (hgen : ∀ n, quantumFactorial t n ≠ 0)

/-- Let `χ` be a symmetric bicharacter with `χ i i = t²` such that the quantum factorials `[n]_t!`
are nonzero. Then `halfKashiwaraF` and `halfKashiwaraE` are Kashiwara's operators for the strings of
the left action on the half algebra. -/
theorem isStringOperators_halfTwoSidedBoson : (halfTwoSidedBoson χ hχ i hp).IsStringOperators
    (halfKashiwaraF χ hχ i ht hgen) (halfKashiwaraE χ hχ i ht hgen) where
  F_dividedLeft n x hx := by
    simp only [halfTwoSidedBoson_dividedLeft, LinearMap.mulLeft_apply, quantumDividedPower_inv]
    exact halfKashiwaraF_quantumDividedPower_mul ht hgen (by simpa using hx) n
  E_dividedLeft_succ n x hx := by
    simp only [halfTwoSidedBoson_dividedLeft, LinearMap.mulLeft_apply, quantumDividedPower_inv]
    exact halfKashiwaraE_quantumDividedPower_succ_mul ht hgen (by simpa using hx) n
  E_eq_zero x hx := halfKashiwaraE_eq_zero_of_mem_halfRemoveKer ht hgen (by simpa using hx)
  removeLeft_sub x := by
    have h : x - halfKashiwaraF χ hχ i ht hgen (halfKashiwaraE χ hχ i ht hgen x) ∈
        LinearMap.ker (halfKashiwaraE χ hχ i ht hgen) := by simp
    rw [ker_halfKashiwaraE, Subalgebra.mem_toSubmodule, mem_halfRemoveKer] at h
    simpa using h

/-- Let `χ` be a symmetric bicharacter with `χ i i = t²` such that the quantum factorials `[n]_t!`
are nonzero. Then `halfKashiwaraFRight` and `halfKashiwaraERight` are Kashiwara's operators for the
strings of the right action on the half algebra. -/
theorem isStringOperators_flip_halfTwoSidedBoson :
    (halfTwoSidedBoson χ hχ i hp).flip.IsStringOperators (halfKashiwaraFRight χ hχ i ht hgen)
      (halfKashiwaraERight χ hχ i ht hgen) where
  F_dividedLeft n x hx := by
    simp only [halfTwoSidedBoson_flip_dividedLeft, LinearMap.mulRight_apply,
      quantumDividedPower_inv]
    exact halfKashiwaraFRight_mul_quantumDividedPower ht hgen (by simpa using hx) n
  E_dividedLeft_succ n x hx := by
    simp only [halfTwoSidedBoson_flip_dividedLeft, LinearMap.mulRight_apply,
      quantumDividedPower_inv]
    exact halfKashiwaraERight_mul_quantumDividedPower_succ ht hgen (by simpa using hx) n
  E_eq_zero x hx :=
    halfKashiwaraERight_eq_zero_of_mem_halfRemoveRightKer ht hgen (by simpa using hx)
  removeLeft_sub x := by
    have h : x - halfKashiwaraFRight χ hχ i ht hgen (halfKashiwaraERight χ hχ i ht hgen x) ∈
        LinearMap.ker (halfKashiwaraERight χ hχ i ht hgen) := by simp
    rw [ker_halfKashiwaraERight, Subalgebra.mem_toSubmodule, mem_halfRemoveRightKer] at h
    simpa using h

end StringOperators

section Nilpotent

variable {K I : Type*} [Field K] [DecidableEq I] {χ : I → I → K} {hχ : ∀ i j, χ i j = χ j i}
  {i : I} {p : K} (hp : χ i i = p ^ (-2 : ℤ)) (h : ∀ j, i ≠ j → ∃ n, χ i i ^ n * χ i j ^ 2 = 1)
include h

/-- `x ↦ θᵢ x - σᵢ(x) θᵢ` is locally nilpotent on the kernel of `Rᵢ`, if for every `j ≠ i` there is
`n` with `χᵢᵢⁿ χᵢⱼ² = 1`. Here `χ` is a symmetric bicharacter with `χᵢᵢ = p⁻²`. -/
theorem isAdLocallyNilpotentOnKer_flip_halfTwoSidedBoson :
    (halfTwoSidedBoson χ hχ i hp).flip.IsAdLocallyNilpotentOnKer := by
  refine TwoSidedBoson.isAdLocallyNilpotentOnKer_iff.2 fun x hx => ?_
  obtain ⟨n, hn⟩ := exists_iterate_halfAd_eq_zero h (x := x) (by simpa using hx)
  refine ⟨n, ?_⟩
  rw [pow_apply_eq_iterate, ← hn]
  congr 1
  exact funext fun y => by simp [halfAd_apply]

/-- `x ↦ x θᵢ - θᵢ σᵢ(x)` is locally nilpotent on the kernel of `Lᵢ`, if for every `j ≠ i` there is
`n` with `χᵢᵢⁿ χᵢⱼ² = 1`. Here `χ` is a symmetric bicharacter with `χᵢᵢ = p⁻²`. -/
theorem isAdLocallyNilpotentOnKer_halfTwoSidedBoson :
    (halfTwoSidedBoson χ hχ i hp).IsAdLocallyNilpotentOnKer := by
  refine TwoSidedBoson.isAdLocallyNilpotentOnKer_iff.2 fun x hx => ?_
  obtain ⟨n, hn⟩ := exists_iterate_mul_halfGenerator_sub_eq_zero h (x := x) (by simpa using hx)
  refine ⟨n, ?_⟩
  rw [pow_apply_eq_iterate, ← hn]
  congr 1
  exact funext fun y => by simp

end Nilpotent

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒜" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

/-! ### The system -/

omit [DecidableEq ι] in
variable {D q} in
private theorem ne_zero_of_quantumFactorial_symmetrizer_ne_zero {i : ι}
    (h : quantumFactorial (q ^ D.symmetrizer i) 1 ≠ 0) : q ≠ 0 := fun hq =>
  ne_zero_of_quantumFactorial_ne_zero one_ne_zero h (by simp [hq, (D.symmetrizer_pos i).ne'])

variable {D q} in
/-- The scaling `θⱼ ↦ χ i j θⱼ` acts on the component of multidegree `β` by `qᵢ^⟨β, αᵢ^∨⟩`. -/
private theorem halfScale_eq_zpow_smul (hq : q ≠ 0) (i : ι) {β : ι →₀ ℕ} {x : H} (hx : x ∈ 𝒜 β) :
    halfScale χ hχ (χ i) x =
      (q ^ D.symmetrizer i) ^ D.pairing (D.degreeWeight β) (D.coroot i) • x := by
  rw [halfScale_eq_smul_of_mem_halfGradedPiece _ _ _ hx]
  congr 1
  clear hx
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add β γ hβ hγ =>
    rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hβ, hγ, map_add, map_add,
      LinearMap.add_apply, zpow_add₀ (pow_ne_zero _ hq)]
  | single j n => simp [zpow_mul, mul_comm (n : ℤ)]

variable (hgen : ∀ i n, quantumFactorial (q ^ D.symmetrizer i) n ≠ 0)

/-- **The half algebra as a two-sided boson system.** For a Cartan datum and a `q` such that the
quantum factorials are nonzero at every `qᵢ = q^(dᵢ)`, the half algebra with multiplication by the
generators, the skew derivatives, Kashiwara's operators for the strings on the left and on the
right, and the vector `1` is a `BosonSystem` with parameters `qᵢ⁻¹`. The weight of the degree `β` is
the weight `-∑ⱼ βⱼ αⱼ` of the negative half of the quantized enveloping algebra. -/
def halfBosonSystem : BosonSystem ι K H where
  param i := (q ^ D.symmetrizer i)⁻¹
  boson i := halfTwoSidedBoson χ hχ i (by simp)
  F i := halfKashiwaraF χ hχ i (cartanBraiding_self D q i) (hgen i)
  E i := halfKashiwaraE χ hχ i (cartanBraiding_self D q i) (hgen i)
  flipF i := halfKashiwaraFRight χ hχ i (cartanBraiding_self D q i) (hgen i)
  flipE i := halfKashiwaraERight χ hχ i (cartanBraiding_self D q i) (hgen i)
  piece := 𝒜
  wt i := -(D.pairing.flip (D.coroot i)).toAddMonoidHom.comp D.degreeWeight
  u := 1
  iSupIndep_piece := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep
  iSup_piece := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top
  isStringOperators i := isStringOperators_halfTwoSidedBoson _ _ _
  flip_isStringOperators i := isStringOperators_flip_halfTwoSidedBoson _ _ _
  isAdLocallyNilpotentOnKer i :=
    isAdLocallyNilpotentOnKer_halfTwoSidedBoson _ fun _ hij => ⟨_,
      cartanBraiding_self_pow_mul_sq D
        (ne_zero_of_quantumFactorial_symmetrizer_ne_zero (hgen i 1)) hij⟩
  flip_isAdLocallyNilpotentOnKer i :=
    isAdLocallyNilpotentOnKer_flip_halfTwoSidedBoson _ fun _ hij => ⟨_,
      cartanBraiding_self_pow_mul_sq D
        (ne_zero_of_quantumFactorial_symmetrizer_ne_zero (hgen i 1)) hij⟩
  F_flipF h := halfKashiwaraF_halfKashiwaraFRight _ _ h _ _
  E_flipF h := halfKashiwaraE_halfKashiwaraFRight _ _ h _ _
  flipE_F h x := (halfKashiwaraF_halfKashiwaraERight _ _ h.symm _ _ x).symm
  F_mem_piece hx := halfKashiwaraF_mem_halfGradedPiece _ _ hx
  flipF_mem_piece hx := by
    rw [halfKashiwaraFRight_apply, halfReverse_mem_halfGradedPiece_iff]
    exact halfKashiwaraF_mem_halfGradedPiece _ _ (halfReverse_mem_halfGradedPiece_iff.2 hx)
  scale_eq {i β x} hx := by
    have hq := ne_zero_of_quantumFactorial_symmetrizer_ne_zero (hgen i 1)
    rw [halfTwoSidedBoson_scale, AlgHom.toLinearMap_apply, halfScale_eq_zpow_smul hq i hx,
      inv_zpow']
    simp
  removeRight_pow {i β x} hx := by
    rw [halfTwoSidedBoson_removeRight, pow_apply_eq_iterate]
    exact iterate_halfRemoveRight_eq_zero_of_mem_halfGradedPiece (Nat.lt_succ_self _) hx
  removeLeft_pow {i β x} hx := by
    rw [halfTwoSidedBoson_removeLeft, pow_apply_eq_iterate]
    exact iterate_halfRemove_eq_zero_of_mem_halfGradedPiece (Nat.lt_succ_self _) hx
  wt_single_one_self i := by simp
  u_mem_piece := SetLike.one_mem_graded _

section Simp

variable (i : ι)

@[simp] theorem halfBosonSystem_param : (halfBosonSystem D q hgen).param i =
    (q ^ D.symmetrizer i)⁻¹ := (rfl)

@[simp] theorem halfBosonSystem_F : (halfBosonSystem D q hgen).F i =
    halfKashiwaraF χ hχ i (cartanBraiding_self D q i) (hgen i) := (rfl)

@[simp] theorem halfBosonSystem_E : (halfBosonSystem D q hgen).E i =
    halfKashiwaraE χ hχ i (cartanBraiding_self D q i) (hgen i) := (rfl)

@[simp] theorem halfBosonSystem_flipF : (halfBosonSystem D q hgen).flipF i =
    halfKashiwaraFRight χ hχ i (cartanBraiding_self D q i) (hgen i) := (rfl)

@[simp] theorem halfBosonSystem_flipE : (halfBosonSystem D q hgen).flipE i =
    halfKashiwaraERight χ hχ i (cartanBraiding_self D q i) (hgen i) := (rfl)

@[simp] theorem halfBosonSystem_piece : (halfBosonSystem D q hgen).piece = 𝒜 := (rfl)

@[simp] theorem halfBosonSystem_wt (β : ι →₀ ℕ) : (halfBosonSystem D q hgen).wt i β =
    -D.pairing (D.degreeWeight β) (D.coroot i) := (rfl)

@[simp] theorem halfBosonSystem_u : (halfBosonSystem D q hgen).u = 1 := (rfl)

@[simp] theorem halfBosonSystem_boson_mulLeft : ((halfBosonSystem D q hgen).boson i).mulLeft =
    LinearMap.mulLeft K (halfGenerator χ hχ i) := halfTwoSidedBoson_mulLeft ..

@[simp] theorem halfBosonSystem_boson_mulRight : ((halfBosonSystem D q hgen).boson i).mulRight =
    LinearMap.mulRight K (halfGenerator χ hχ i) := halfTwoSidedBoson_mulRight ..

@[simp] theorem halfBosonSystem_boson_removeLeft :
    ((halfBosonSystem D q hgen).boson i).removeLeft = (halfRemove χ hχ i).toLinearMap :=
  halfTwoSidedBoson_removeLeft ..

@[simp] theorem halfBosonSystem_boson_removeRight :
    ((halfBosonSystem D q hgen).boson i).removeRight = halfRemoveRight χ hχ i :=
  halfTwoSidedBoson_removeRight ..

@[simp] theorem halfBosonSystem_boson_scale : ((halfBosonSystem D q hgen).boson i).scale =
    (halfScale χ hχ (χ i)).toLinearMap := halfTwoSidedBoson_scale ..

end Simp

end TauCeti
