/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.ShortStrings
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.HighestWeight
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Primitive
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Generators

/-!
# Ordinary generators on modules with short strings

Let `U_k` be the specialized integral form over a field `k`, at an arbitrary `q ∈ kˣ`, and let `rᵢ`
(`stringBound D k i`) be the least `n ≥ 1` with `[n]_(qᵢ) = 0` in `k`, or `∞`. A `U_k`-module has
short strings (`HasShortStrings`) if `Eᵢ^(n)` and `Fᵢ^(n)` act on it by `0` for every `i` and every
`n ≥ rᵢ`.

Let `M` be a type-1 module with short strings, graded by its weight spaces `M_μ`: the grading
satisfies the weight laws `SatisfiesWeightLaws`. Then the ordinary generators `Eᵢ` and `Fᵢ` detect
the whole structure:
* a weight vector killed by all `Eᵢ` is primitive;
* a subspace that is homogeneous for the weight grading and stable under all `Eᵢ` and `Fᵢ` is stable
  under `U_k`;
* if `M'` also has short strings, with weight spaces `M'_μ` that satisfy the weight laws, a linear
  map `M → M'` that maps every `M_μ` to `M'_μ` and commutes with all `Eᵢ` and `Fᵢ` is `U_k`-linear.

No finiteness is assumed. Short strings are needed. For `SL₂` and `q² = -1` one has `r = 2`, and on
the simple module of highest weight `2` both `E` and `F` act by `0`, while `E^(2)` and `F^(2)` do
not. A grading that does not satisfy the weight laws is not enough either, because the torus then
need not preserve the homogeneous subspaces.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`, for weight spaces that satisfy the weight
laws where the torus is involved:

* `SatisfiesWeightLaws.isHighestWeightVector_of_dividedE_one_smul`: a nonzero vector of weight `ν`
  killed by all `Eᵢ` is a highest-weight vector if `M_(ν + nαᵢ) = 0` for all `i` and all `n ≥ rᵢ`.
* `HasShortStrings.isHighestWeightVector`, `HasShortStrings.mem_primitiveVectors_iff`: with short
  strings, the primitive vectors are the weight vectors killed by all `Eᵢ`.
* `HasShortStrings.smul_mem`: with short strings, homogeneous subspaces stable under the `Eᵢ` and
  `Fᵢ` are `U_k`-stable. `SatisfiesWeightLaws.smul_mem_of_dividedE_one_smul_mem` is the version
  without short strings, for subspaces also stable under the `Eᵢ^(n)` and `Fᵢ^(n)` with `n ≥ rᵢ`.
* `HasShortStrings.map_smul`: if both modules have short strings, linear maps that preserve the
  weight spaces and commute with the `Eᵢ` and `Fᵢ` are `U_k`-linear.
  `SatisfiesWeightLaws.map_smul_of_dividedE_one_smul` is the version without short strings, for
  maps that also commute with the `Eᵢ^(n)` and `Fᵢ^(n)` with `n ≥ rᵢ`.
* `SatisfiesWeightLaws.hasShortStrings`: a module that is the sum of its weight spaces has short
  strings if no two of its weights differ by `nαᵢ` with `n ≥ rᵢ`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  [DecidableEq ι] {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]

/-- In a module with short strings, a nonzero weight vector killed by all `Eᵢ` is a highest-weight
vector. -/
theorem HasShortStrings.isHighestWeightVector (hM : HasShortStrings D k M) {w : X → Submodule k M}
    {ν : X} {x : M} (hx : x ∈ w ν) (hx₀ : x ≠ 0)
    (hE : ∀ i, specializedDividedE D k i 1 • x = 0) : IsHighestWeightVector D w ν x :=
  ⟨hx, fun i r => hM.dividedE_smul_eq_zero (hE i) r.succ_ne_zero, hx₀⟩

variable [IsScalarTower k (IntegralFormBaseChange D k) M]

/-- **Primitive vectors, pointwise.** A nonzero vector of weight `ν` killed by all `Eᵢ` is a
highest-weight vector if `M_(ν + nαᵢ) = 0` for all `i` and all `n ≥ rᵢ`. No condition is put on the
other weight spaces. -/
theorem SatisfiesWeightLaws.isHighestWeightVector_of_dividedE_one_smul {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) {ν : X} {x : M} (hx : x ∈ w ν) (hx₀ : x ≠ 0)
    (hE : ∀ i, specializedDividedE D k i 1 • x = 0)
    (hw : ∀ i (n : ℕ), stringBound D k i ≤ n → w (ν + n • D.root i) = ⊥) :
    IsHighestWeightVector D w ν x where
  mem := hx
  ne_zero := hx₀
  dividedE_succ_smul i r := by
    rcases lt_or_ge ((r + 1 : ℕ) : ℕ∞) (stringBound D k i) with hr | hr
    · exact specializedDividedE_smul_eq_zero_of_lt (hE i) r.succ_ne_zero hr
    · simpa [hw i _ hr] using h.dividedE_smul_mem hx i (r + 1)

/-- **Criterion for short strings**: a module that is the sum of its weight spaces `M_μ` has short
strings if no two of its weights differ by `nαᵢ` with `n ≥ rᵢ`. -/
theorem SatisfiesWeightLaws.hasShortStrings {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) (htop : ⨆ μ, w μ = ⊤)
    (hw : ∀ i (n : ℕ), stringBound D k i ≤ n → ∀ μ, w μ ≠ ⊥ → w (μ + n • D.root i) = ⊥) :
    HasShortStrings D k M := by
  -- An operator that shifts the weights by `σ` is `0` if no weight is shifted to a weight.
  have key {u : IntegralFormBaseChange D k} {σ : X → X} (hu : ∀ μ, ∀ x ∈ w μ, u • x ∈ w (σ μ))
      (hσ : ∀ μ, w μ ≠ ⊥ → w (σ μ) = ⊥) (x : M) : u • x = 0 := by
    suffices hle : ⨆ μ, w μ ≤ LinearMap.ker (Algebra.lsmul k k M u) from
      hle (htop ▸ Submodule.mem_top)
    refine iSup_le fun μ x hx => ?_
    rw [LinearMap.mem_ker, Algebra.lsmul_apply]
    by_cases hμ : w μ = ⊥
    · rw [(Submodule.eq_bot_iff _).mp hμ x hx, smul_zero]
    · exact (Submodule.eq_bot_iff _).mp (hσ μ hμ) _ (hu μ x hx)
  exact
    { dividedE_smul := fun i n hn => key (fun μ x hx => h.dividedE_smul_mem hx i n) (hw i n hn)
      dividedF_smul := fun i n hn => key (fun μ x hx => h.dividedF_smul_mem hx i n)
        fun μ hμ => by_contra fun h' => hμ (by simpa using hw i n hn _ h') }

variable [DecidableEq X] {G : InternalGrading k M X}

/-- **With short strings, the primitive vectors of weight `μ` are the vectors of weight `μ` killed
by all `Eᵢ`.** -/
theorem HasShortStrings.mem_primitiveVectors_iff (hM : HasShortStrings D k M) {μ : X} {x : M} :
    x ∈ primitiveVectors D G μ ↔ x ∈ G.piece μ ∧ ∀ i, specializedDividedE D k i 1 • x = 0 :=
  mem_primitiveVectors.trans <| and_congr_right fun _ =>
    ⟨fun h i => h i 0, fun h i r => hM.dividedE_smul_eq_zero (h i) r.succ_ne_zero⟩

/-- Let `S` be a subspace of a type-1 module that is homogeneous for the weight grading. **If `S` is
stable under all `Eᵢ` and `Fᵢ`, and under the `Eᵢ^(n)` and `Fᵢ^(n)` with `n ≥ rᵢ`, it is stable
under `U_k`.** The second condition holds if the module has short strings, see
`HasShortStrings.smul_mem`. -/
theorem SatisfiesWeightLaws.smul_mem_of_dividedE_one_smul_mem (h : SatisfiesWeightLaws D M G.piece)
    {S : Submodule k M} (hS : DirectSum.SetLike.IsHomogeneous G.piece S)
    (hE : ∀ i, ∀ s ∈ S, specializedDividedE D k i 1 • s ∈ S)
    (hF : ∀ i, ∀ s ∈ S, specializedDividedF D k i 1 • s ∈ S)
    (hE' : ∀ i (n : ℕ), stringBound D k i ≤ n → ∀ s ∈ S, specializedDividedE D k i n • s ∈ S)
    (hF' : ∀ i (n : ℕ), stringBound D k i ≤ n → ∀ s ∈ S, specializedDividedF D k i n • s ∈ S)
    (x : IntegralFormBaseChange D k) {s : M} (hs : s ∈ S) : x • s ∈ S := by
  refine smul_mem_of_specializedGenerators_subset ((specializedGenerators_subset_iff D k).2
    ⟨fun i n s hs => ?_, fun i n s hs => ?_, fun y c n s hs => ?_⟩) x hs
  · exact (lt_or_ge _ _).elim (specializedDividedE_smul_mem_of_lt (hE i) · hs) (hE' i n · s hs)
  · exact (lt_or_ge _ _).elim (specializedDividedF_smul_mem_of_lt (hF i) · hs) (hF' i n · s hs)
  · classical
    rw [← DirectSum.sum_support_decompose G.piece s, Finset.smul_sum]
    refine S.sum_mem fun μ _ => ?_
    rw [h.toralBinomial_smul (SetLike.coe_mem _)]
    exact S.smul_mem _ (hS μ hs)

/-- **In a type-1 module with short strings, a subspace that is homogeneous for the weight grading
and stable under all `Eᵢ` and `Fᵢ` is stable under `U_k`.** -/
theorem HasShortStrings.smul_mem (hM : HasShortStrings D k M) (h : SatisfiesWeightLaws D M G.piece)
    {S : Submodule k M} (hS : DirectSum.SetLike.IsHomogeneous G.piece S)
    (hE : ∀ i, ∀ s ∈ S, specializedDividedE D k i 1 • s ∈ S)
    (hF : ∀ i, ∀ s ∈ S, specializedDividedF D k i 1 • s ∈ S)
    (x : IntegralFormBaseChange D k) {s : M} (hs : s ∈ S) : x • s ∈ S :=
  h.smul_mem_of_dividedE_one_smul_mem hS hE hF
    (fun i _ hn s _ => hM.dividedE_smul i hn s ▸ S.zero_mem)
    (fun i _ hn s _ => hM.dividedF_smul i hn s ▸ S.zero_mem) x hs

variable {M' : Type*} [AddCommGroup M'] [Module k M'] [Module (IntegralFormBaseChange D k) M']
  [IsScalarTower k (IntegralFormBaseChange D k) M']

/-- Let `f : M → M'` be a linear map that maps every weight space of a type-1 module `M` to the
subspace `M'_μ` of `M'`, where the `M'_μ` satisfy the weight laws. **If `f` commutes with all `Eᵢ`
and `Fᵢ`, and with the `Eᵢ^(n)` and `Fᵢ^(n)` with `n ≥ rᵢ`, it is `U_k`-linear.** The second
condition holds if both modules have short strings, see `HasShortStrings.map_smul`. -/
theorem SatisfiesWeightLaws.map_smul_of_dividedE_one_smul (h : SatisfiesWeightLaws D M G.piece)
    {w : X → Submodule k M'} (h' : SatisfiesWeightLaws D M' w) (f : M →ₗ[k] M')
    (hf : ∀ μ, ∀ m ∈ G.piece μ, f m ∈ w μ)
    (hE : ∀ i m, f (specializedDividedE D k i 1 • m) = specializedDividedE D k i 1 • f m)
    (hF : ∀ i m, f (specializedDividedF D k i 1 • m) = specializedDividedF D k i 1 • f m)
    (hE' : ∀ i (n : ℕ), stringBound D k i ≤ n → ∀ m,
      f (specializedDividedE D k i n • m) = specializedDividedE D k i n • f m)
    (hF' : ∀ i (n : ℕ), stringBound D k i ≤ n → ∀ m,
      f (specializedDividedF D k i n • m) = specializedDividedF D k i n • f m)
    (x : IntegralFormBaseChange D k) (m : M) : f (x • m) = x • f m := by
  have hpow {u : IntegralFormBaseChange D k} (hu : ∀ m, f (u • m) = u • f m) (n : ℕ) (m : M) :
      f (u ^ n • m) = u ^ n • f m := by
    simpa only [smul_iterate] using Function.Semiconj.iterate_right hu n m
  refine h.map_smul_of_map_mem h' f hf (fun i n m => ?_) (fun i n m => ?_) x m
  · refine (lt_or_ge _ _).elim (fun hn => ?_) (hE' i n · m)
    rw [specializedDividedE_eq_inv_smul_pow hn, smul_assoc, map_smul, hpow (hE i), smul_assoc]
  · refine (lt_or_ge _ _).elim (fun hn => ?_) (hF' i n · m)
    rw [specializedDividedF_eq_inv_smul_pow hn, smul_assoc, map_smul, hpow (hF i), smul_assoc]

/-- **Let `M` and `M'` have short strings. A linear map `f : M → M'` that maps every weight space
`M_μ` to `M'_μ` and commutes with all `Eᵢ` and `Fᵢ` is `U_k`-linear.** Here `M` is type-1, and the
subspaces `M'_μ` of `M'` satisfy the weight laws. -/
theorem HasShortStrings.map_smul (hM : HasShortStrings D k M) (hM' : HasShortStrings D k M')
    (h : SatisfiesWeightLaws D M G.piece) {w : X → Submodule k M'}
    (h' : SatisfiesWeightLaws D M' w) (f : M →ₗ[k] M') (hf : ∀ μ, ∀ m ∈ G.piece μ, f m ∈ w μ)
    (hE : ∀ i m, f (specializedDividedE D k i 1 • m) = specializedDividedE D k i 1 • f m)
    (hF : ∀ i m, f (specializedDividedF D k i 1 • m) = specializedDividedF D k i 1 • f m)
    (x : IntegralFormBaseChange D k) (m : M) : f (x • m) = x • f m :=
  h.map_smul_of_dividedE_one_smul h' f hf hE hF
    (fun i _ hn m => by rw [hM.dividedE_smul i hn, hM'.dividedE_smul i hn, map_zero])
    (fun i _ hn m => by rw [hM.dividedF_smul i hn, hM'.dividedF_smul i hn, map_zero]) x m

end QuantizedEnvelopingAlgebra

end TauCeti
