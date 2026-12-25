/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.LinearIndependent.NatSpan
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Grading
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IntegralForm

/-!
# The integral form on a highest-weight vector

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form of the quantized enveloping algebra, with
negative part `U_A⁻`, and let `m` be a vector of weight `λ` in a `U`-module `M` that is killed by
every `Eᵢ`. Then `U_A m = U_A⁻ m`, for every `v`. If `v` is not a root of unity, the vectors of
weight `λ - γ` in `U_A m` are the `z⁻ m` with `z ∈ f` homogeneous of degree `γ` and `z⁻ ∈ U_A⁻`.

The second statement follows from the first, because the homogeneous components of an integral
element of `f` are integral, and because `x⁻ m = (x_γ)⁻ m` when `x⁻ m` has weight `λ - γ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_mem_integralFormNegative_smul_eq`: `U_A m = U_A⁻ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalf_decompose_smul_eq`: `(x_γ)⁻ m = x⁻ m` when
  `x⁻ m` has weight `λ - γ`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_mem_halfGradedPiece_negativeHalf_smul_eq`: the vectors
  of weight `λ - γ` in `U_A m`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open DirectSum Finset LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y}

/-! ### Components of a weight vector -/

section Components

variable {q : K} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {lam mu : X} {m : M}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒢" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

/-- Let `m` have weight `λ`. If `x⁻ m` has weight `μ` and `x` has no component in a degree `γ` with
`μ + γ = λ`, then `x⁻ m = 0`. -/
theorem negativeHalf_smul_eq_zero_of_forall_decompose_eq_zero (hq : IsGenericQuantumParameter q)
    (hm : m ∈ weightSpace D q M lam) {x : H} (hx : negativeHalf D q x • m ∈ weightSpace D q M mu)
    (h : ∀ γ, mu + Finsupp.linearCombination ℕ D.root γ = lam → (decompose 𝒢 x γ : H) = 0) :
    negativeHalf D q x • m = 0 := by
  classical
  have hd := (iSupIndep_weightSpace (D := D) (M := M) hq).disjoint_biSup
    (x := mu) (y := {nu | nu ≠ mu}) (by simp)
  refine Submodule.disjoint_def.1 hd _ hx ?_
  rw [← sum_support_decompose 𝒢 x, map_sum, sum_smul]
  refine sum_mem fun γ _ => ?_
  by_cases hγ : mu + Finsupp.linearCombination ℕ D.root γ = lam
  · rw [h γ hγ, map_zero, zero_smul]
    exact zero_mem _
  · have hne : lam - Finsupp.linearCombination ℕ D.root γ ≠ mu :=
      fun h' => hγ (by rw [← h', sub_add_cancel])
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne
      (negativeHalf_smul_mem_weightSpace hm (SetLike.coe_mem _) (sub_add_cancel lam _)))

/-- Let `m` have weight `λ`. If `x⁻ m` has weight `λ - γ`, then `x⁻ m = (x_γ)⁻ m` for the component
`x_γ` of degree `γ`. -/
theorem negativeHalf_decompose_smul_eq (hq : IsGenericQuantumParameter q)
    (hm : m ∈ weightSpace D q M lam) {x : H} (hx : negativeHalf D q x • m ∈ weightSpace D q M mu)
    {γ : ι →₀ ℕ} (hγ : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    negativeHalf D q (decompose 𝒢 x γ : H) • m = negativeHalf D q x • m := by
  have hsub : negativeHalf D q (x - decompose 𝒢 x γ) • m =
      negativeHalf D q x • m - negativeHalf D q (decompose 𝒢 x γ : H) • m := by
    rw [map_sub, sub_smul]
  refine (sub_eq_zero.1 (hsub.symm.trans ?_)).symm
  refine negativeHalf_smul_eq_zero_of_forall_decompose_eq_zero hq hm (mu := mu) ?_ fun δ hδ => ?_
  · rw [hsub]
    exact sub_mem hx (negativeHalf_smul_mem_weightSpace hm (SetLike.coe_mem _) hγ)
  · obtain rfl : δ = γ :=
      (D.linearIndependent_root.restrict_scalars' ℕ) (add_left_cancel (hδ.trans hγ.symm))
    rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      decompose_of_mem_same _ (SetLike.coe_mem _), sub_self]

end Components

/-! ### The integral form -/

section Integral

variable [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)
local notation "H" => Half (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "𝒢" => halfGradedPiece (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "E^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (e D (laurentParameter K) i) n
local notation "F^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (f D (laurentParameter K) i) n

/-- The homogeneous components of an integral element of `f` are integral. -/
theorem negativeHalf_decompose_mem_integralFormNegative {x : H}
    (hx : negativeHalf D v x ∈ integralFormNegative D K) (γ : ι →₀ ℕ) :
    negativeHalf D v (decompose 𝒢 x γ : H) ∈ integralFormNegative D K := by
  rw [negativeHalf_mem_integralFormNegative_iff] at hx ⊢
  have h := map_decompose_shift 𝒢 (gradedPiece D v) (positiveHalf D v : H →+ U)
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
    (Finsupp.mapRange_injective Int.ofNat rfl Int.ofNat_injective)
    (fun _ _ hy => positiveHalf_mem_gradedPiece hy) γ x
  rw [AddMonoidHom.coe_ofClass] at h
  rw [h]
  exact (mem_integralFormPositivePiece.1 (decompose_mem_integralFormPositivePiece D K hx _)).1

variable (D K) in
/-- The words in the `Fᵢ^(n)`. -/
private noncomputable def words : Submonoid U :=
  .closure (Set.range fun p : ι × ℕ => F^(p.1, p.2))

private theorem mem_integralFormNegative_iff_mem_span_words {x : U} :
    x ∈ integralFormNegative D K ↔ x ∈ Submodule.span ℤ[T;T⁻¹] (words K D : Set U) := by
  rw [words, mem_integralFormNegative_iff]

/-- Induction on the words in the `Fᵢ^(n)`, adding letters on the left. -/
private theorem words_induction {P : U → Prop} (one : P 1)
    (cons : ∀ i n, ∀ w ∈ words K D, P w → P (F^(i, n) * w)) {w : U} (hw : w ∈ words K D) : P w := by
  rw [words] at hw
  induction hw using Submonoid.closure_induction_left with
  | one => exact one
  | mul_left x hx w hw ih =>
    obtain ⟨p, rfl⟩ := hx
    exact cons p.1 p.2 w (by rwa [words]) ih

variable {M : Type*} [AddCommGroup M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M] {lam mu : X} {m : M}

/-- The elements of `U` that act on `m` as an element of `U_A⁻`. -/
private noncomputable def actsNegatively (m : M) : Submodule ℤ[T;T⁻¹] U where
  carrier := {x | ∃ y ∈ integralFormNegative D K, y • m = x • m}
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y + y', add_mem hy hy', by rw [add_smul, add_smul, h, h']⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, h⟩
    exact ⟨c • y, Subalgebra.smul_mem _ hy c, by
      rw [Algebra.smul_def, Algebra.smul_def, mul_smul, mul_smul, h]⟩

private theorem mem_actsNegatively {x : U} :
    x ∈ actsNegatively m ↔ ∃ y ∈ integralFormNegative D K, y • m = x • m := Iff.rfl

private theorem mem_actsNegatively_of_smul_eq {x y : U} (h : x • m = y • m)
    (hy : y ∈ actsNegatively m) : x ∈ actsNegatively m := by
  obtain ⟨z, hz, hz'⟩ := mem_actsNegatively.1 hy
  exact mem_actsNegatively.2 ⟨z, hz, hz'.trans h.symm⟩

/-- `U_A⁻` preserves the elements that act on `m` as an element of `U_A⁻`. -/
private theorem mul_mem_actsNegatively {x y : U} (hx : x ∈ integralFormNegative D K)
    (hy : y ∈ actsNegatively m) : x * y ∈ actsNegatively m := by
  obtain ⟨z, hz, h⟩ := mem_actsNegatively.1 hy
  exact mem_actsNegatively.2 ⟨x * z, mul_mem hx hz, by rw [mul_smul, mul_smul, h]⟩

/-- To show that `g` preserves the elements that act on `m` as an element of `U_A⁻`, it is enough to
look at the words in the `Fᵢ^(n)`. -/
private theorem mul_mem_actsNegatively_of_forall_word {g : U}
    (hg : ∀ w ∈ words K D, g * w ∈ actsNegatively m) {x : U} (hx : x ∈ actsNegatively m) :
    g * x ∈ actsNegatively m := by
  obtain ⟨y, hy, h⟩ := mem_actsNegatively.1 hx
  refine mem_actsNegatively_of_smul_eq (y := g * y) (by rw [mul_smul, mul_smul, h]) ?_
  rw [mem_integralFormNegative_iff_mem_span_words] at hy
  exact (Submodule.span_le (p := (actsNegatively m).comap (LinearMap.mulLeft ℤ[T;T⁻¹] g))).2
    (fun w hw => Submodule.mem_comap.2 (by rw [LinearMap.mulLeft_apply]; exact hg w hw)) hy

variable [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]

/-- If `g` acts on `y m` by a scalar from `A`, then `x g y` acts on `m` as an element of `U_A⁻`, for
`x ∈ U_A⁻`. -/
private theorem mul_mul_mem_actsNegatively {x g y : U} (hx : x ∈ integralFormNegative D K)
    (hy : y ∈ actsNegatively m)
    (hg : ∃ a : ℤ[T;T⁻¹], g • y • m = algebraMap ℤ[T;T⁻¹] K a • y • m) :
    x * g * y ∈ actsNegatively m := by
  obtain ⟨a, ha⟩ := hg
  refine mem_actsNegatively_of_smul_eq ?_
    ((actsNegatively m).smul_mem a (mul_mem_actsNegatively hx hy))
  rw [mul_smul, mul_smul, ha, smul_comm x, ← mul_smul x, ← smul_assoc, algebraMap_smul]

/-- A word in the `Fᵢ^(n)` maps weight vectors to weight vectors. -/
private theorem exists_smul_mem_weightSpace_of_mem_words (hm : m ∈ weightSpace D v M lam) {w : U}
    (hw : w ∈ words K D) : ∃ mu, w • m ∈ weightSpace D v M mu := by
  refine words_induction (P := fun w => ∃ mu, w • m ∈ weightSpace D v M mu)
    ⟨lam, by rwa [one_smul]⟩ (fun i n w _ ⟨mu, hmu⟩ => ⟨mu - n • D.root i, ?_⟩) hw
  rw [mul_smul]
  exact quantumDividedPower_f_smul_mem_weightSpace hmu i n _

/-- `Eᵢ^(a) w` acts on `m` as an element of `U_A⁻`, for a word `w` in the `Fⱼ^(n)`. -/
private theorem quantumDividedPower_e_mul_mem_actsNegatively (hm : m ∈ weightSpace D v M lam)
    (he : ∀ i, e D v i • m = 0) (i : ι) {w : U} (hw : w ∈ words K D) (a : ℕ) :
    E^(i, a) * w ∈ actsNegatively m := by
  refine words_induction (P := fun w => ∀ a, E^(i, a) * w ∈ actsNegatively m) (fun a => ?_)
    (fun j b w hw ih a => ?_) hw a
  · rw [mul_one]
    cases a with
    | zero => exact mem_actsNegatively.2 ⟨1, one_mem _, by rw [quantumDividedPower_zero]⟩
    | succ a => exact mem_actsNegatively.2 ⟨0, zero_mem _, by
        rw [zero_smul, quantumDividedPower_e_succ_smul_eq_zero (he i)]⟩
  obtain ⟨mu, hmu⟩ := exists_smul_mem_weightSpace_of_mem_words hm hw
  rw [← mul_assoc]
  rcases eq_or_ne i j with rfl | hij
  · rcases quantumDividedPower_cases (v ^ D.symmetrizer i) (e D v i) (f D v i) a b with
      h0 | h0 | h0
    · rw [h0, zero_mul, zero_mul]
      exact zero_mem _
    · rw [h0, mul_zero, zero_mul]
      exact zero_mem _
    · rw [quantumDividedPower_e_mul_quantumDividedPower_f i a b h0, sum_mul]
      refine sum_mem fun t _ => ?_
      rw [mul_assoc _ (E^(i, a - t))]
      refine mul_mul_mem_actsNegatively (quantumDividedPower_f_mem_integralFormNegative i _)
        (ih _) (exists_toralBinomial_simpleTorus_smul_eq (mu := mu + (a - t) • D.root i) ?_ i _ t)
      rw [mul_smul]
      exact quantumDividedPower_e_smul_mem_weightSpace hmu i _ _
  · rw [quantumDividedPower_e_mul_quantumDividedPower_f_of_ne hij, mul_assoc]
    exact mul_mem_actsNegatively (quantumDividedPower_f_mem_integralFormNegative j b) (ih a)

/-- **`U_A m = U_A⁻ m`** for a weight vector `m` killed by every `Eᵢ`. This holds for every `v`. -/
theorem exists_mem_integralFormNegative_smul_eq (hm : m ∈ weightSpace D v M lam)
    (he : ∀ i, e D v i • m = 0) {x : U} (hx : x ∈ integralForm D K) :
    ∃ y ∈ integralFormNegative D K, y • m = x • m := by
  have hscalar {g : U} (hg : ∀ mu, ∀ w ∈ weightSpace D v M mu,
      ∃ a : ℤ[T;T⁻¹], g • w = algebraMap ℤ[T;T⁻¹] K a • w) {z : U}
      (hz : z ∈ actsNegatively m) : g * z ∈ actsNegatively m := by
    refine mul_mem_actsNegatively_of_forall_word (fun w hw => ?_) hz
    obtain ⟨mu, hmu⟩ := exists_smul_mem_weightSpace_of_mem_words hm hw
    have hwA : w ∈ integralFormNegative D K :=
      mem_integralFormNegative_iff_mem_span_words.2 (Submodule.subset_span hw)
    have h := mul_mul_mem_actsNegatively (one_mem (integralFormNegative D K))
      (mem_actsNegatively.2 ⟨w, hwA, rfl⟩) (hg mu _ hmu)
    rwa [one_mul] at h
  suffices h : ∀ z ∈ actsNegatively m, x * z ∈ actsNegatively m by
    have h1 := h 1 (mem_actsNegatively.2 ⟨1, one_mem _, rfl⟩)
    rwa [mul_one, mem_actsNegatively] at h1
  refine integralForm_induction (P := fun x => ∀ z ∈ actsNegatively m, x * z ∈ actsNegatively m)
    (fun i a _ => ?_) (fun i a _ => ?_) (fun y _ => ?_) (fun i a _ => ?_) (fun y c a _ => ?_)
    (fun a z hz => ?_) (fun x y hx hy z hz => ?_) (fun x y hx hy z hz => ?_) hx
  · exact mul_mem_actsNegatively_of_forall_word fun w hw =>
      quantumDividedPower_e_mul_mem_actsNegatively hm he i hw a
  · exact mul_mem_actsNegatively (quantumDividedPower_f_mem_integralFormNegative i a)
  · exact hscalar fun mu w hw =>
      exists_smul_eq_of_mem_integralFormTorus hw (k_mem_integralFormTorus D y)
  · rw [simpleToralBinomial_def]
    exact hscalar fun mu w hw => exists_toralBinomial_simpleTorus_smul_eq hw i 0 a
  · exact hscalar fun mu w hw =>
      exists_smul_eq_of_mem_integralFormTorus hw (toralBinomial_mem_integralFormTorus D y c a)
  · rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ a hz
  · rw [add_mul]
    exact add_mem (hx z hz) (hy z hz)
  · rw [mul_assoc]
    exact hx _ (hy z hz)

/-- **The vectors of weight `λ - γ` in `U_A m`**, for a vector `m` of weight `λ` killed by every
`Eᵢ`, are the `z⁻ m` with `z ∈ f` homogeneous of degree `γ` and `z⁻ ∈ U_A⁻`, when `v` is not a root
of unity. -/
theorem exists_mem_halfGradedPiece_negativeHalf_smul_eq (hv : IsGenericQuantumParameter v)
    (hm : m ∈ weightSpace D v M lam) (he : ∀ i, e D v i • m = 0) {x : U}
    (hx : x ∈ integralForm D K) (hxm : x • m ∈ weightSpace D v M mu) {γ : ι →₀ ℕ}
    (hγ : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    ∃ z ∈ 𝒢 γ, negativeHalf D v z ∈ integralFormNegative D K ∧ negativeHalf D v z • m = x • m := by
  obtain ⟨y, hy, h⟩ := exists_mem_integralFormNegative_smul_eq hm he hx
  obtain ⟨z, rfl⟩ : ∃ z : H, negativeHalf D v z = y := by
    have hy' := integralFormNegative_le_adjoin_f D K hy
    rw [Subalgebra.mem_restrictScalars, ← range_negativeHalf] at hy'
    exact (AlgHom.mem_range _).1 hy'
  exact ⟨_, SetLike.coe_mem (decompose 𝒢 z γ), negativeHalf_decompose_mem_integralFormNegative hy γ,
    (negativeHalf_decompose_smul_eq hv hm (h ▸ hxm) hγ).trans h⟩

end Integral

end TauCeti.QuantizedEnvelopingAlgebra
