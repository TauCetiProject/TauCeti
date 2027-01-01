/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RestrictedWeight
public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.ShortStrings
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.TensorProduct
import TauCeti.QuantumGroups.Frobenius.SerreRelation
import TauCeti.QuantumGroups.Frobenius.SimpleModule
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Dominance
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.HighestComponent
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Torus
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Spanning

/-!
# The quantum Steinberg tensor product theorem

Let `k` be a field over `ℤ[v, v⁻¹]` in which the image `ζ` of `v` has `ζ²` of order `L`, and let
`U_k` be the specialized integral form of the quantized enveloping algebra of a Cartan datum. Let
`ℓᵢ` be the order of `ζ^(2 dᵢ)`, where `dᵢ` is the symmetrizer, and let `X*` be the modified weight
lattice: the weights `λ'` with `ℓᵢ ∣ ⟨λ', hᵢ⟩` for every `i`.

This file proves that `L(λ₀ + λ') ≅ L(λ₀) ⊗ L(λ')` if `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` for every `i` and
`λ' ∈ X*`. The inequalities imply `L ≥ 1`, unless there are no simple roots. The only condition on
the Cartan datum and the field is `IsIntegralFormTensorSeparated`, under which the coproduct of
`U_k`, and so the tensor product, is defined. It holds in finite type over every field, and for
every datum in characteristic zero. Lusztig's conditions on the orders `ℓᵢ` are not assumed.

If `L` is coprime to the symmetrizers, then `ℓᵢ = L`. Without this one cannot replace `ℓᵢ` by `L`:
in type `B₂` with `L = 2` and `α₁` short, `ω₂` satisfies `0 ≤ ⟨ω₂, hᵢ⟩ < 2`, but `L(ω₂ + 2ω₁)` is
not `L(ω₂) ⊗ L(2ω₁)`.

## The proof

Let `m` and `n` be the highest-weight vectors of `M = L(λ₀)` and `N = L(λ')`. The `Eᵢ` and `Fᵢ` with
`ℓᵢ ≥ 2` act by `0` on `N`.

* `m ⊗ n` generates `M ⊗ N`. Let `P` be a submodule that contains `m ⊗ n`. By the choice of `λ₀`,
  `Fᵢ^(r) m` is `0` for `r ≥ ℓᵢ` and a multiple of `Fᵢ^r m` for `r < ℓᵢ`. So the `y` with
  `m ⊗ y ∈ P` form a subspace stable under the `Eᵢ^(r)` and the `Fᵢ^(r)`, which is `N`. Then the
  `x` with `x ⊗ N ⊆ P` form a subspace stable under the `Fᵢ^(r)`, which is `M`.
* A vector `z` killed by the `Eᵢ^(r)`, `r > 0`, is `m ⊗ y` for such a vector `y`. Here `y` is the
  highest component of `z`. By `SatisfiesWeightLaws.injOn_contractFst_lineCoord_primitive` it is
  enough that the `Eᵢ^(r)` kill `y`. By the coproduct, `Eᵢ^(r) y` is, up to a nonzero scalar and
  sign, a sum of the highest components of the terms with `Eᵢ^(a)`, `0 < a ≤ r`, on the first
  factor. For `a < ℓᵢ` such a term is zero because `Eᵢ^(a)` is a multiple of `Eᵢ^a` and `Eᵢ ⊗ 1`
  kills `z`. For `a ≥ ℓᵢ` it is zero because `M_(λ₀ - a αᵢ) = k Fᵢ^(a) m = 0`.

This proof is not taken from the reference below. According to the Tau Ceti roadmap, the argument
there uses that `L(λ₀)` stays simple over the small quantum group.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `IsHighestWeightVector.span_tmul_eq_top`: `m ⊗ n` generates `M ⊗ N`.
* `IsHighestWeightVector.exists_eq_tmul_of_forall_dividedE_smul_eq_zero`: the vectors of `M ⊗ N`
  killed by the `Eᵢ^(r)`, `r > 0`, are the `m ⊗ y` with `y` killed by the `Eᵢ^(r)`, `r > 0`.
* `IsHighestWeightVector.isSimpleModule_tensor`: `M ⊗ N` is simple if `M` is simple with highest
  weight `λ₀` and `N` is simple with highest weight in `X*`.
* `existsUnique_simpleModule_add_linearEquiv_tensor`: the **Steinberg tensor product theorem**.
* `finrank_simpleModule_add`: the dimension formula.

## References

* H. H. Andersen, K. X. Wen, *Representations of quantum algebras. The mixed case*, J. reine angew.
  Math. 427 (1992), 35--50, §1.10. The Tau Ceti roadmap cites it for the simply connected datum over
  a field with a suitable root of unity, so it is not a source for the statement in this generality.
-/

public section

open LaurentPolynomial Finset
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

open BialgebraModule

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ}

local notation "𝒰" => IntegralFormBaseChange D k

omit [DecidableEq ι] in
/-- If `ζ²` has order `L` and `ℓᵢ ≥ 2`, then `ℓᵢ` is the least `r ≥ 1` with `[r]ᵢ = 0` in `k`. For
`ℓᵢ = 1` that number is the characteristic of `k`, or `∞`. -/
theorem stringBound_eq_frobeniusOrder (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) {i : ι}
    (hi : 2 ≤ D.frobeniusOrder L i) : stringBound D k i = D.frobeniusOrder L i := by
  have h1 : orderOf ((laurentParameterUnit k ^ D.symmetrizer i) ^ 2) = D.frobeniusOrder L i := by
    rw [← orderOf_units]
    simpa using
      (isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq (D := D) hζ i).eq_orderOf.symm
  have h2 : IsOfFinOrder ((laurentParameterUnit k ^ D.symmetrizer i) ^ 2) :=
    orderOf_pos_iff.1 (by omega)
  rw [stringBound_eq_orderOf (fun h0 => ?_) (h2.of_pow two_ne_zero), h1]
  rw [h0, orderOf_one] at h1
  omega

variable [IsIntegralFormTensorSeparated D k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module (IntegralFormBaseChange D k) N]
  [IsScalarTower k (IntegralFormBaseChange D k) N]

omit [IsIntegralFormTensorSeparated D k] in
private theorem k_pow_smul_eq {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) {ν : X} {x : M} (hx : x ∈ w ν) (y : Y) (r : ℕ) :
    specializedK D k y ^ r • x = (laurentParameter k ^ D.pairing ν y) ^ r • x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_smul, h.k_smul hx, smul_algebra_smul_comm, ih, smul_smul, ← pow_succ']

/-- `Eᵢ^(r) (m ⊗ y)` is a nonzero multiple of `m ⊗ Eᵢ^(r) y` for a highest-weight vector `m`. -/
private theorem dividedE_smul_tmul {w : X → Submodule k M} {lam : X} {m : M}
    (h : SatisfiesWeightLaws D M w) (hm : IsHighestWeightVector D w lam m) (i : ι) (r : ℕ) (y : N) :
    specializedDividedE D k i r • tmul k 𝒰 m y =
      (laurentParameter k ^ D.pairing lam (D.simpleTorus i)) ^ r •
        tmul k 𝒰 m (specializedDividedE D k i r • y) := by
  rw [specializedDividedE_smul_tmul, sum_range_succ', sum_eq_zero, zero_add]
  · simp only [zero_mul, Nat.sub_zero, Nat.cast_zero, mul_zero, T_zero, map_one, one_smul,
      specializedDividedE_zero, k_pow_smul_eq h hm.mem, ← smul_tmul']
  · intro a _
    rw [k_pow_smul_eq h hm.mem, smul_algebra_smul_comm, hm.dividedE_succ_smul, smul_zero,
      zero_tmul, smul_zero]

/-! ### Generation -/

section Generation

variable {w : X → Submodule k M} {w' : X → Submodule k N} {lam mu : X} {m : M} {n : N}
  {P : Submodule (IntegralFormBaseChange D k) (Tensor k (IntegralFormBaseChange D k) M N)}

private theorem smul_tmul_mem_iff {a : k} (ha : a ≠ 0) {x : M} {y : N} :
    tmul k 𝒰 (a • x) y ∈ P ↔ tmul k 𝒰 x y ∈ P := by
  rw [← smul_tmul']
  exact (P.restrictScalars k).smul_mem_iff ha

/-- If `Fᵢ` kills `N`, then `Fᵢ ⊗ 1` maps `x ⊗ y ∈ P` into `P`, for a weight vector `x`. -/
private theorem dividedF_one_smul_tmul_mem (h : SatisfiesWeightLaws D M w) {i : ι}
    (hF : ∀ y : N, specializedDividedF D k i 1 • y = 0) {ν : X} {x : M} (hx : x ∈ w ν) {y : N}
    (hxy : tmul k 𝒰 x y ∈ P) : tmul k 𝒰 (specializedDividedF D k i 1 • x) y ∈ P := by
  have h2 := P.smul_mem (specializedK D k (D.simpleTorus i))
    (P.smul_mem (specializedDividedF D k i 1) hxy)
  have hK : specializedK D k (D.simpleTorus i) • specializedK D k (-D.simpleTorus i) • y = y := by
    rw [← mul_smul, ← specializedK_add, add_neg_cancel, specializedK_zero, one_smul]
  rw [specializedDividedF_smul_tmul, sum_range_succ, sum_range_one] at h2
  simp only [zero_mul, mul_zero, Nat.sub_self, Nat.sub_zero, Nat.cast_zero, T_zero, map_one,
    one_smul, pow_zero, pow_one, hF, tmul_zero, zero_add, specializedDividedF_zero] at h2
  rw [specializedK_smul_tmul, hK, h.k_smul (h.dividedF_smul_mem hx i 1)] at h2
  exact (smul_tmul_mem_iff (zpow_ne_zero _ (laurentParameter_ne_zero k))).1 h2

/-- If `m ⊗ y ∈ P`, then `Fᵢ^(r) m ⊗ y ∈ P`, when `Fᵢ` kills `N` if `ℓᵢ ≥ 2` and `Fᵢ^(r)` kills `m`
for `r ≥ ℓᵢ`. -/
private theorem dividedF_smul_tmul_mem (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M w) (hm : m ∈ w lam) {i : ι}
    (hF : 2 ≤ D.frobeniusOrder L i → ∀ y : N, specializedDividedF D k i 1 • y = 0)
    (hFm : ∀ r, D.frobeniusOrder L i ≤ r → specializedDividedF D k i r • m = 0) (r : ℕ) {y : N}
    (hy : tmul k 𝒰 m y ∈ P) : tmul k 𝒰 (specializedDividedF D k i r • m) y ∈ P := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · rwa [specializedDividedF_zero, one_smul]
  obtain hlt | hle := lt_or_ge r (D.frobeniusOrder L i)
  swap
  · rw [hFm r hle, zero_tmul]
    exact zero_mem _
  have hi : 2 ≤ D.frobeniusOrder L i := by omega
  have h3 (s : ℕ) : tmul k 𝒰 (specializedDividedF D k i 1 ^ s • m) y ∈ P ∧
      ∃ ν, specializedDividedF D k i 1 ^ s • m ∈ w ν := by
    induction s with
    | zero => simpa using ⟨hy, lam, hm⟩
    | succ s ih =>
      obtain ⟨ih, ν, hν⟩ := ih
      rw [pow_succ', mul_smul]
      exact ⟨dividedF_one_smul_tmul_mem h (hF hi) hν ih, _, h.dividedF_smul_mem hν i 1⟩
  rw [specializedDividedF_eq_inv_smul_pow
    (by rw [stringBound_eq_frobeniusOrder hζ hi]; exact_mod_cast hlt), smul_assoc, ← smul_tmul']
  exact (P.restrictScalars k).smul_mem _ (h3 r).1

/-- If `m ⊗ y ∈ P`, then `m ⊗ Fᵢ^(r) y ∈ P`, under the hypotheses of `dividedF_smul_tmul_mem`. -/
private theorem tmul_dividedF_smul_mem (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M w) (hm : m ∈ w lam) {i : ι}
    (hF : 2 ≤ D.frobeniusOrder L i → ∀ y : N, specializedDividedF D k i 1 • y = 0)
    (hFm : ∀ r, D.frobeniusOrder L i ≤ r → specializedDividedF D k i r • m = 0) (r : ℕ) {y : N}
    (hy : tmul k 𝒰 m y ∈ P) : tmul k 𝒰 m (specializedDividedF D k i r • y) ∈ P := by
  have hK (t : Y) (a : ℕ) {y : N} (hy : tmul k 𝒰 m y ∈ P) :
      tmul k 𝒰 m (specializedK D k t ^ a • y) ∈ P := by
    induction a with
    | zero => simpa using hy
    | succ a ih =>
      have h4 := P.smul_mem (specializedK D k t) ih
      rw [specializedK_smul_tmul, h.k_smul hm] at h4
      rw [pow_succ', mul_smul]
      exact (smul_tmul_mem_iff (zpow_ne_zero _ (laurentParameter_ne_zero k))).1 h4
  induction r using Nat.strong_induction_on generalizing y with
  | _ r ih =>
  have h4 := P.smul_mem (specializedDividedF D k i r) hy
  rw [specializedDividedF_smul_tmul, sum_range_succ'] at h4
  simp only [zero_mul, mul_zero, Nat.sub_zero, Nat.cast_zero, T_zero, map_one, one_smul,
    pow_zero, specializedDividedF_zero] at h4
  refine (Submodule.add_mem_iff_right P (sum_mem fun a ha =>
    (P.restrictScalars k).smul_mem _ ?_)).1 h4
  rw [mem_range] at ha
  exact dividedF_smul_tmul_mem hζ h hm hF hFm _ (ih _ (by omega) (hK _ _ hy))

/-- The `x` with `x ⊗ N ⊆ P` form a subspace stable under the `Fᵢ^(r)`. -/
private theorem dividedF_smul_tmul_mem_of_forall {x : M} (hx : ∀ y : N, tmul k 𝒰 x y ∈ P) (i : ι)
    (r : ℕ) (y : N) : tmul k 𝒰 (specializedDividedF D k i r • x) y ∈ P := by
  induction r using Nat.strong_induction_on generalizing y with
  | _ r ih =>
  have h5 := P.smul_mem (specializedDividedF D k i r)
    (hx (specializedK D k (D.simpleTorus i) ^ r • y))
  have h6 : specializedK D k (-D.simpleTorus i) ^ r •
      specializedK D k (D.simpleTorus i) ^ r • y = y := by
    have h7 : Commute (specializedK D k (-D.simpleTorus i))
        (specializedK D k (D.simpleTorus i)) := by
      rw [commute_iff_eq, ← specializedK_add, ← specializedK_add, add_comm]
    rw [← mul_smul, ← h7.mul_pow, ← specializedK_add, neg_add_cancel, specializedK_zero, one_pow,
      one_smul]
  rw [specializedDividedF_smul_tmul, sum_range_succ] at h5
  simp only [mul_zero, Nat.sub_self, Nat.cast_zero, T_zero, map_one, one_smul,
    specializedDividedF_zero, h6] at h5
  exact (Submodule.add_mem_iff_right P (sum_mem fun a ha =>
    (P.restrictScalars k).smul_mem _ (ih a (mem_range.1 ha) _))).1 h5

/-- **`m ⊗ n` generates `M ⊗ N`** if the highest-weight vector `m` generates `M`, the weight vector
`n` generates `N`, the `Fᵢ` with `ℓᵢ ≥ 2` kill `N`, and `Fᵢ^(r)` kills `m` for `r ≥ ℓᵢ`. Here `ζ²`
has order `L` and `ℓᵢ` is the order of `ζ^(2 dᵢ)`. -/
theorem IsHighestWeightVector.span_tmul_eq_top (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M w) (hm : IsHighestWeightVector D w lam m)
    (hgen : Submodule.span 𝒰 {m} = ⊤) (h' : SatisfiesWeightLaws D N w')
    (hn : n ∈ w' mu) (hgen' : Submodule.span 𝒰 {n} = ⊤)
    (hF : ∀ i, 2 ≤ D.frobeniusOrder L i → ∀ y : N, specializedDividedF D k i 1 • y = 0)
    (hFm : ∀ i r, D.frobeniusOrder L i ≤ r → specializedDividedF D k i r • m = 0) :
    Submodule.span 𝒰 {BialgebraModule.tmul k 𝒰 m n} = ⊤ := by
  set P := Submodule.span 𝒰 {BialgebraModule.tmul k 𝒰 m n}
  let S : Submodule k N :=
    { carrier := {y | BialgebraModule.tmul k 𝒰 m y ∈ P}
      add_mem' := fun hy hy' => by
        rw [Set.mem_ofPred_eq, tmul_add]
        exact add_mem hy hy'
      zero_mem' := by
        rw [Set.mem_ofPred_eq, tmul_zero]
        exact zero_mem _
      smul_mem' := fun a y hy => by
        rw [Set.mem_ofPred_eq, tmul_smul]
        exact (P.restrictScalars k).smul_mem a hy }
  have hS (y : N) : y ∈ S ↔ BialgebraModule.tmul k 𝒰 m y ∈ P := Iff.rfl
  have h3 (y : N) : BialgebraModule.tmul k 𝒰 m y ∈ P := by
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 (hgen' ▸ Submodule.mem_top : y ∈ _)
    refine (hS _).1 (smul_mem_of_dividedPower_smul_mem (fun i r y hy => (hS _).2 ?_)
      (fun i r y hy => (hS _).2 (tmul_dividedF_smul_mem hζ h hm.mem (hF i) (hFm i) (r + 1)
        ((hS y).1 hy))) (h'.le_toralWeightSpace mu hn)
      ((hS n).2 (Submodule.mem_span_singleton_self _)) u)
    have h1 := P.smul_mem (specializedDividedE D k i (r + 1)) ((hS y).1 hy)
    rw [dividedE_smul_tmul h hm] at h1
    exact ((P.restrictScalars k).smul_mem_iff
      (pow_ne_zero _ (zpow_ne_zero _ (laurentParameter_ne_zero k)))).1 h1
  let S' : Submodule k M :=
    { carrier := {x | ∀ y : N, BialgebraModule.tmul k 𝒰 x y ∈ P}
      add_mem' := fun hx hx' y => by
        rw [add_tmul]
        exact add_mem (hx y) (hx' y)
      zero_mem' := fun y => by
        rw [zero_tmul]
        exact zero_mem _
      smul_mem' := fun a x hx y => by
        rw [← smul_tmul']
        exact (P.restrictScalars k).smul_mem a (hx y) }
  refine eq_top_iff.2 fun z _ => ?_
  induction z using Tensor.inductionOn with
  | htmul x y =>
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 (hgen ▸ Submodule.mem_top : x ∈ _)
    exact hm.smul_mem_of_dividedF_smul_mem h (S := S') h3
      (fun i r x hx => dividedF_smul_tmul_mem_of_forall hx i (r + 1)) u y
  | hadd z z' hz hz' => exact add_mem (hz trivial) (hz' trivial)

end Generation

/-! ### The vectors killed by the `Eᵢ^(r)` -/

section Primitive

/-- If `Eᵢ` kills `z` and `N`, then it kills the contractions of `z`. -/
private theorem dividedE_one_smul_contractSnd {i : ι}
    (hE : ∀ y : N, specializedDividedE D k i 1 • y = 0) {z : Tensor k 𝒰 M N}
    (hz : specializedDividedE D k i 1 • z = 0) (η : Module.Dual k N) :
    specializedDividedE D k i 1 • contractSnd 𝒰 η z = 0 := by
  have h1 := contractSnd_specializedDividedE_smul η i 1 z
  have hη : η ∘ₗ Algebra.lsmul k k N (specializedDividedE D k i 1) = 0 :=
    LinearMap.ext fun y => by simp [hE y]
  have hη' : η ∘ₗ (1 : Module.End k N) = η := LinearMap.ext fun _ => rfl
  have h0 : contractSnd (M := M) 𝒰 (0 : Module.Dual k N) z = 0 := by
    rw [contractSnd_apply, map_zero, LinearMap.zero_apply]
  rw [hz, map_zero, sum_range_succ, sum_range_one] at h1
  simpa [hη, hη', h0] using h1.symm

variable [DecidableEq X] {G : InternalGrading k M X} {lam : X} {m : M}

omit [IsIntegralFormTensorSeparated D k] in
/-- The coordinate of `m` in `Eᵢ^(a) K^n x` is a multiple of the one in `Eᵢ^(a) x`. -/
private theorem lineCoord_dividedE_smul_k_pow_smul (h : SatisfiesWeightLaws D M G.piece)
    (hline : G.piece lam = k ∙ m) (hm0 : m ≠ 0) (i : ι) (a n : ℕ) (y : Y) (x : M) :
    G.lineCoord hline hm0 (specializedDividedE D k i a • specializedK D k y ^ n • x) =
      (laurentParameter k ^ D.pairing (lam - a • D.root i) y) ^ n *
        G.lineCoord hline hm0 (specializedDividedE D k i a • x) := by
  have hx : x ∈ ⨆ μ, G.piece μ := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x x' _ _ hx hx' => simp only [smul_add, map_add, hx, hx', mul_add]
  | mem μ x hx =>
    rw [k_pow_smul_eq h hx, smul_algebra_smul_comm _ (specializedDividedE D k i a), map_smul,
      smul_eq_mul]
    obtain rfl | hμ := eq_or_ne μ (lam - a • D.root i)
    · rfl
    · rw [G.lineCoord_of_mem_ne hline hm0 (fun h0 => hμ (eq_sub_of_add_eq h0))
        (h.dividedE_smul_mem hx i a), mul_zero, mul_zero]

omit [IsIntegralFormTensorSeparated D k] in
/-- The coordinate of `m` in `Eᵢ^(a) x` is zero if `λ - a αᵢ` is not a weight. -/
private theorem lineCoord_dividedE_smul_eq_zero (h : SatisfiesWeightLaws D M G.piece)
    (hline : G.piece lam = k ∙ m) (hm0 : m ≠ 0) {i : ι} {a : ℕ}
    (hbot : G.piece (lam - a • D.root i) = ⊥) (x : M) :
    G.lineCoord hline hm0 (specializedDividedE D k i a • x) = 0 := by
  have hx : x ∈ ⨆ μ, G.piece μ := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x x' _ _ hx hx' => rw [smul_add, map_add, hx, hx', add_zero]
  | mem μ x hx =>
    obtain rfl | hμ := eq_or_ne μ (lam - a • D.root i)
    · rw [hbot, Submodule.mem_bot] at hx
      rw [hx, smul_zero, map_zero]
    · exact G.lineCoord_of_mem_ne hline hm0 (fun h0 => hμ (eq_sub_of_add_eq h0))
        (h.dividedE_smul_mem hx i a)

/-- **The vectors of `M ⊗ N` killed by every `Eᵢ^(r)`, `r > 0`, are the `m ⊗ y` with `y` killed by
every `Eᵢ^(r)`, `r > 0`**, if the highest-weight vector `m` generates `M`, every primitive vector of
`M` is a multiple of `m`, `Fᵢ^(r)` kills `m` for `r ≥ ℓᵢ`, and the `Eᵢ` with `ℓᵢ ≥ 2` kill `N`. Here
`ζ²` has order `L` and `ℓᵢ` is the order of `ζ^(2 dᵢ)`. -/
theorem IsHighestWeightVector.exists_eq_tmul_of_forall_dividedE_smul_eq_zero
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (hm : IsHighestWeightVector D G.piece lam m) (hgen : Submodule.span 𝒰 {m} = ⊤)
    (hprim : ∀ μ, primitiveVectors D G μ ≤ k ∙ m)
    (hFm : ∀ i r, D.frobeniusOrder L i ≤ r → specializedDividedF D k i r • m = 0)
    (hE : ∀ i, 2 ≤ D.frobeniusOrder L i → ∀ y : N, specializedDividedE D k i 1 • y = 0)
    {z : Tensor k 𝒰 M N} (hz : ∀ i r, specializedDividedE D k i (r + 1) • z = 0) :
    ∃ y : N, (∀ i r, specializedDividedE D k i (r + 1) • y = 0) ∧
      z = BialgebraModule.tmul k 𝒰 m y := by
  have hline := hm.piece_eq_span h hgen
  -- The coordinate of `m` in `Eᵢ^(a) s`, `a > 0`, is zero for each contraction `s` of `z`.
  have hs (i : ι) (a : ℕ) (η : Module.Dual k N) : G.lineCoord hline hm.ne_zero
      (specializedDividedE D k i (a + 1) • contractSnd 𝒰 η z) = 0 := by
    obtain hlt | hle := lt_or_ge (a + 1) (D.frobeniusOrder L i)
    · have hi : 2 ≤ D.frobeniusOrder L i := by omega
      rw [specializedDividedE_smul_eq_zero_of_lt
        (dividedE_one_smul_contractSnd (hE i hi) (hz i 0) η) a.succ_ne_zero
        (by rw [stringBound_eq_frobeniusOrder hζ hi]; exact_mod_cast hlt), map_zero]
    · exact lineCoord_dividedE_smul_eq_zero h hline hm.ne_zero
        (by rw [hm.piece_sub_nsmul_root h hgen, hFm i _ hle, Submodule.span_zero_singleton]) _
  have hy (i : ι) (r : ℕ) : specializedDividedE D k i (r + 1) •
      contractFst 𝒰 (G.lineCoord hline hm.ne_zero) z = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun η => ?_
    have h1 := congrArg (G.lineCoord hline hm.ne_zero)
      (contractSnd_specializedDividedE_smul η i (r + 1) z)
    rw [hz, map_zero, map_zero, map_sum, sum_range_succ', sum_eq_zero fun a _ => by
      rw [map_smul, lineCoord_dividedE_smul_k_pow_smul h, hs, mul_zero, smul_zero], zero_add,
      map_smul, lineCoord_dividedE_smul_k_pow_smul h, specializedDividedE_zero, one_smul,
      apply_contractSnd] at h1
    simp only [zero_mul, mul_zero, Nat.cast_zero, T_zero, map_one, one_smul, Nat.sub_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left
      (pow_ne_zero _ (zpow_ne_zero _ (laurentParameter_ne_zero k)))
  refine ⟨_, hy, h.injOn_contractFst_lineCoord_primitive hline hm.ne_zero hprim hz
    (fun i r => ?_) ?_⟩
  · rw [dividedE_smul_tmul h hm, hy, tmul_zero, smul_zero]
  · rw [contractFst_tmul, G.lineCoord_self, one_smul]

end Primitive

/-! ### Simplicity -/

/-- **`M ⊗ N` is simple** if `M` is a simple type-1 module with a highest-weight vector of weight
`λ₀`, where `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` for every `i`, and `N` is a simple type-1 module with a
highest-weight vector of weight `μ`, where `ℓᵢ ∣ ⟨μ, hᵢ⟩` for every `i`. Here `ζ²` has order `L` and
`ℓᵢ` is the order of `ζ^(2 dᵢ)`. -/
theorem IsHighestWeightVector.isSimpleModule_tensor [DecidableEq X] {G : InternalGrading k M X}
    {H : InternalGrading k N X} {lam mu : X} {m : M} {n : N}
    [IsSimpleModule (IntegralFormBaseChange D k) M] [IsSimpleModule (IntegralFormBaseChange D k) N]
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (hm : IsHighestWeightVector D G.piece lam m) (hlam : D.IsRestricted (D.frobeniusOrder L) lam)
    (h' : SatisfiesWeightLaws D N H.piece) (hn : IsHighestWeightVector D H.piece mu n)
    (hmu : mu ∈ D.modifiedWeightLattice L) : IsSimpleModule 𝒰 (Tensor k 𝒰 M N) := by
  have hdvd (i : ι) (hi : 2 ≤ D.frobeniusOrder L i) : ¬ D.frobeniusOrder L i ∣ 1 := fun h1 => by
    have := Nat.le_of_dvd one_pos h1
    omega
  have hFm (i : ι) (r : ℕ) (hr : D.frobeniusOrder L i ≤ r) :
      specializedDividedF D k i r • m = 0 :=
    have h1 := D.isRestricted_iff.1 hlam i
    hm.dividedF_smul_eq_zero_of_lt h h1.1 (h1.2.trans_le (Int.ofNat_le.2 hr))
  refine (hm.tmul hn).isSimpleModule_of_primitiveVectors_le_span (h.tensorProduct h')
    (hm.span_tmul_eq_top hζ h hm.span_eq_top h' hn.mem hn.span_eq_top
      (fun i hi => hn.dividedF_smul_eq_zero_of_not_dvd hζ h' hmu (hdvd i hi)) hFm) fun ν z hz => ?_
  obtain ⟨y, hy, rfl⟩ := hm.exists_eq_tmul_of_forall_dividedE_smul_eq_zero hζ h hm.span_eq_top
    (hm.primitiveVectors_le_span h) hFm
    (fun i hi => hn.dividedE_smul_eq_zero_of_not_dvd hζ h' hmu (hdvd i hi))
    (mem_primitiveVectors.1 hz).2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
    (h'.mem_of_forall_dividedE_smul_eq_zero (hn.primitiveVectors_le_span h') hy)
  rw [tmul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-! ### The Steinberg tensor product theorem -/

section Steinberg

variable {lam₀ lam' : X} (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
  (h₀ : D.IsRestricted (D.frobeniusOrder L) lam₀) (hmem : lam' ∈ D.modifiedWeightLattice L)

include hζ h₀ hmem

/-- **`L(λ₀) ⊗ L(λ')` is simple** if `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` and `ℓᵢ ∣ ⟨λ', hᵢ⟩` for every `i`
and `λ'` is dominant, where `ζ²` has order `L` and `ℓᵢ` is the order of `ζ^(2 dᵢ)`. -/
theorem isSimpleModule_tensor_simpleModule (hlam' : D.IsDominant lam') :
    IsSimpleModule 𝒰 (Tensor k 𝒰 (simpleModule D k lam₀) (simpleModule D k lam')) := by
  classical
  have := isSimpleModule_simpleModule k h₀.isDominant
  have := isSimpleModule_simpleModule k hlam'
  exact (isHighestWeightVector_simpleModuleHighestVector k h₀.isDominant).isSimpleModule_tensor
    hζ satisfiesWeightLaws_simpleModule h₀ satisfiesWeightLaws_simpleModule
    (isHighestWeightVector_simpleModuleHighestVector k hlam') hmem

/-- **The Steinberg tensor product theorem at a root of unity**: `L(λ₀ + λ') ≅ L(λ₀) ⊗ L(λ')`, by
exactly one isomorphism that maps the highest-weight vector to the tensor product of the
highest-weight vectors, if `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` and `ℓᵢ ∣ ⟨λ', hᵢ⟩` for every `i`.
Here `ζ²` has order `L` and `ℓᵢ` is the order of `ζ^(2 dᵢ)`. If `λ'` is not dominant, both sides
are zero. -/
theorem existsUnique_simpleModule_add_linearEquiv_tensor :
    ∃! e : simpleModule D k (lam₀ + lam') ≃ₗ[𝒰]
        Tensor k 𝒰 (simpleModule D k lam₀) (simpleModule D k lam'),
      e (simpleModuleHighestVector D k (lam₀ + lam')) =
        tmul k 𝒰 (simpleModuleHighestVector D k lam₀) (simpleModuleHighestVector D k lam') := by
  classical
  by_cases hlam' : D.IsDominant lam'
  · have hdom : D.IsDominant (lam₀ + lam') := D.isDominant_iff.2 fun i => by
      rw [D.coweight_add]
      exact add_nonneg (D.isRestricted_iff.1 h₀ i).1 (D.isDominant_iff.1 hlam' i)
    have := isSimpleModule_simpleModule k hdom
    have := isSimpleModule_tensor_simpleModule hζ h₀ hmem hlam'
    exact (isHighestWeightVector_simpleModuleHighestVector k hdom).existsUnique_linearEquiv
      ((isHighestWeightVector_simpleModuleHighestVector k h₀.isDominant).tmul
        (isHighestWeightVector_simpleModuleHighestVector k hlam'))
      satisfiesWeightLaws_simpleModule
      (satisfiesWeightLaws_simpleModule.tensorProduct satisfiesWeightLaws_simpleModule)
  · have hdom : ¬ D.IsDominant (lam₀ + lam') := fun h1 => hlam' (h₀.isDominant_of_add
      (by simpa only [D.coweight_def] using (D.mem_modifiedWeightLattice_iff L lam').1 hmem) h1)
    have := subsingleton_simpleModule_of_not_isDominant (k := k) hlam'
    have := subsingleton_simpleModule_of_not_isDominant (k := k) hdom
    have : Subsingleton (Tensor k 𝒰 (simpleModule D k lam₀) (simpleModule D k lam')) :=
      (tensorEquiv k 𝒰 _ _).toEquiv.subsingleton
    exact ⟨0, Subsingleton.elim _ _, fun _ _ => LinearEquiv.ext fun _ => Subsingleton.elim _ _⟩

/-- **The dimension formula** `dim L(λ₀ + λ') = dim L(λ₀) · dim L(λ')` of the Steinberg tensor
product theorem. Here `finrank` is `0` for a module of infinite dimension. -/
theorem finrank_simpleModule_add :
    Module.finrank k (simpleModule D k (lam₀ + lam')) =
      Module.finrank k (simpleModule D k lam₀) * Module.finrank k (simpleModule D k lam') := by
  obtain ⟨e, -, -⟩ := existsUnique_simpleModule_add_linearEquiv_tensor hζ h₀ hmem
  rw [(e.restrictScalars k).finrank_eq, (tensorEquiv k 𝒰 _ _).finrank_eq,
    Module.finrank_tensorProduct]

end Steinberg

end TauCeti.QuantizedEnvelopingAlgebra
