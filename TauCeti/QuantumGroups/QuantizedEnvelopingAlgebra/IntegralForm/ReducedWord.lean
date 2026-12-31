/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Demazure
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ExtremalVector
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.GroupTheory.Coxeter.StrongExchange
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dominant
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dot.Action
import TauCeti.QuantumGroups.HalfAlgebra.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.Vector
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IntegralForm
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Separation

/-!
# The halves of the integral form along a word of the longest element

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure, and let `U_A^-` be the
negative part of the integral form of a quantized enveloping algebra over `K`. For a word
`ω = i₁ ⋯ i_r` let `U_A^-(ω)` be the `A`-span of the products `F_(i₁)^(n₁) ⋯ F_(i_r)^(n_r)`. The
results below are for `v` generic in `K`.

Let `u` be a highest-weight vector of weight `λ` in an integrable module. If `ω` is a reduced word,
then `U_A^-(ω) u = U_A^+ u_ω` for the extremal vector `u_ω` obtained from `u` along `ω`, whose
weight is `wλ` for the product `w` of `ω` (`map_integralFormNegativeWord`). So the Demazure module
of `w` is spanned by monomials. Here `u_ω` is in Lusztig's normalization (`extremalMonomial`). The
one of Kashiwara (`normalizedExtremalMonomial`) differs from it by a power of `v`, which is a unit
of `A`, so it generates the same module (`map_integralFormNegativeWord_eq_normalized`).

If the product of `ω` is the longest element, then `U_A^-(ω) = U_A^-`
(`integralFormNegativeWord_eq`). Neither has `ω` to be reduced, nor is it assumed that there are
finitely many simple roots, which follows. For the proof one can replace `ω` by a reduced subword
with the same product. Then `u_ω` is killed by every `Fᵢ`, so `U_A^-(ω) u` is stable under `U_A^-`,
and for the module `V(λ)` with `λ` large the map `x ↦ x u` is injective in a given degree. No basis
of `U_A^-` is used. The Chevalley involution gives the same statement for `U_A^+`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeWord`: the `A`-module `U_A^-(ω)`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveWord`: the same for the `Eᵢ^(n)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.map_integralFormNegativeWord`: `U_A^-(ω) u = U_A^+ u_ω` for a
  reduced word `ω`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeWord_mono`: `U_A^-(σ) ⊆ U_A^-(ω)` for a
  subword `σ` of `ω`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeWord_eq`,
  `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveWord_eq`: `U_A^-(ω) = U_A^-` and
  `U_A^+(ω) = U_A^+` for a word `ω` whose product is the longest element.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke Math.
  J. 71 (1993), 839--858.
* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)
local notation "E^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (e D (laurentParameter K) i) n
local notation "F^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (f D (laurentParameter K) i) n

/-! ### The span of the monomials along a word -/

variable (D K) in
/-- For a word `ω = i₁ ⋯ i_r`, the `ℤ[v, v⁻¹]`-span of the products `F_(i₁)^(n₁) ⋯ F_(i_r)^(n_r)`,
as a product of submodules of `U`. -/
noncomputable def integralFormNegativeWord (ω : List ι) : Submodule ℤ[T;T⁻¹] U :=
  (ω.map fun i => Submodule.span ℤ[T;T⁻¹] (Set.range fun n => F^(i, n))).prod

variable (D K) in
@[simp]
theorem integralFormNegativeWord_nil : integralFormNegativeWord D K [] = 1 := by
  rw [integralFormNegativeWord, List.map_nil, List.prod_nil]

theorem integralFormNegativeWord_cons (i : ι) (ω : List ι) :
    integralFormNegativeWord D K (i :: ω) =
      Submodule.span ℤ[T;T⁻¹] (Set.range fun n => F^(i, n)) * integralFormNegativeWord D K ω := by
  rw [integralFormNegativeWord, List.map_cons, List.prod_cons, integralFormNegativeWord]

/-- `U_A^-(ω)` lies in `U_A^-`. -/
theorem integralFormNegativeWord_le (ω : List ι) :
    integralFormNegativeWord D K ω ≤ Subalgebra.toSubmodule (integralFormNegative D K) := by
  induction ω with
  | nil =>
    rw [integralFormNegativeWord_nil, Submodule.one_le, Subalgebra.mem_toSubmodule]
    exact one_mem _
  | cons i ω ih =>
    rw [integralFormNegativeWord_cons, Submodule.mul_le]
    have hi : Submodule.span ℤ[T;T⁻¹] (Set.range fun n => F^(i, n)) ≤
        Subalgebra.toSubmodule (integralFormNegative D K) :=
      Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun n =>
        quantumDividedPower_f_mem_integralFormNegative i n
    intro x hx y hy
    rw [Subalgebra.mem_toSubmodule]
    exact mul_mem ((Subalgebra.mem_toSubmodule _).mp (hi hx))
      ((Subalgebra.mem_toSubmodule _).mp (ih hy))

/-- If `σ` is a subword of `ω`, then `U_A^-(σ) ⊆ U_A^-(ω)`, since `Fᵢ^(0) = 1`. -/
theorem integralFormNegativeWord_mono {σ ω : List ι} (h : σ.Sublist ω) :
    integralFormNegativeWord D K σ ≤ integralFormNegativeWord D K ω := by
  rw [integralFormNegativeWord, integralFormNegativeWord]
  refine (h.map _).prod_le_prod fun N hN => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hN
  exact Submodule.one_le.mpr (Submodule.subset_span ⟨0, quantumDividedPower_zero _ _⟩)

/-! ### Monomials applied to a highest weight vector -/

section Module

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
  [IsScalarTower ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]

/-- `U_A^-(i ω) u = ∑ₙ Fᵢ^(n) U_A^-(ω) u`. -/
private theorem map_integralFormNegativeWord_cons (i : ι) (ω : List ι) (u : M) :
    (integralFormNegativeWord D K (i :: ω)).map
        ((LinearMap.toSpanSingleton U M u).restrictScalars ℤ[T;T⁻¹]) =
      ⨆ n : ℕ, ((integralFormNegativeWord D K ω).map
        ((LinearMap.toSpanSingleton U M u).restrictScalars ℤ[T;T⁻¹])).map
          (Algebra.lsmul ℤ[T;T⁻¹] ℤ[T;T⁻¹] M F^(i, n)) := by
  rw [integralFormNegativeWord_cons, Submodule.span_range_eq_iSup, Submodule.iSup_mul,
    Submodule.map_iSup]
  refine iSup_congr fun n => ?_
  ext z
  simp [Submodule.mem_span_singleton_mul, mul_smul]

variable [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]

/-- **Demazure modules are spanned by monomials.** Let `v` be generic, let `u` be a vector of weight
`λ` of an integrable module that is killed by every `Eⱼ`, and let `ω` be a reduced word. Then
`U_A^-(ω) u = U_A^+ u_ω` for the extremal vector `u_ω`. -/
theorem map_integralFormNegativeWord (hv : IsGenericQuantumParameter v) (hM : IsIntegrable D v M)
    {lam : X} {u : M} (hu : u ∈ weightSpace D v M lam)
    (he : ∀ j, e D v j • u = 0) {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω) :
    (integralFormNegativeWord D K ω).map
        ((LinearMap.toSpanSingleton U M u).restrictScalars ℤ[T;T⁻¹]) =
      integralFormPositiveSpan D K (extremalMonomial D v lam ω • u) := by
  have hgen (i : ι) := hv.pow (D.symmetrizer_pos i)
  have : IsScalarTower ℤ[T;T⁻¹] K M := .to₁₂₄ _ _ U _
  induction ω with
  | nil =>
    rw [extremalMonomial_nil, one_smul, integralFormNegativeWord_nil, Submodule.one_eq_span,
      Submodule.map_span, Set.image_singleton, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, one_smul]
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (self_mem_integralFormPositiveSpan D K u)) fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := mem_integralFormPositiveSpan.mp hz
    obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_integralFormPositive he hx
    rw [ha, algebraMap_smul]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u)
  | cons i ω ih =>
    have hω' : D.weylCoxeterSystem.IsReduced ω := by simpa using hω.drop 1
    have hd := hω.not_isLeftDescent_wordProd
    rw [map_integralFormNegativeWord_cons, ih hω', extremalMonomial_cons, mul_smul]
    rcases eq_or_ne u 0 with rfl | hu0
    · have h0 : integralFormPositiveSpan D K (0 : M) = ⊥ := by
        refine le_bot_iff.mp (integralFormPositiveSpan_le (zero_mem _) fun j n z hz => ?_)
        rw [(Submodule.mem_bot _).mp hz, smul_zero]
        exact zero_mem _
      simp only [smul_zero, h0, Submodule.map_bot, iSup_bot]
    have hlam := hM.isDominant hgen hu he hu0
    have hp := hlam.coweight_weightAction_nonneg hd
    rw [D.coweight_def] at hp
    have hy := extremalMonomial_smul_mem_weightSpace hlam hω' hu
    have hE := hM.e_smul_extremalMonomial_smul_eq_zero hgen hu he hω' hd
    have hf := f_pow_smul_eq_zero_of_e_smul_eq_zero i (hgen i) hy hE
      (hM.exists_pow_f_smul_eq_zero i _)
    rw [Int.toNat_add hp zero_le_one, Int.toNat_one] at hf
    exact (integralFormPositiveSpan_quantumDividedPower_f_smul hy hE (Int.toNat_of_nonneg hp).symm
      (quantumDividedPower_smul_eq_zero_of_le hf le_rfl _)
      (quantumFactorial_ne_zero (hgen i) _)).symm

/-- The statement `U_A^-(ω) u = U_A^+ u_ω` of `map_integralFormNegativeWord` for the extremal vector
in Kashiwara's normalization, which is a power of `v` times the one in Lusztig's. -/
theorem map_integralFormNegativeWord_eq_normalized (hv : IsGenericQuantumParameter v)
    (hM : IsIntegrable D v M) {lam : X} {u : M} (hu : u ∈ weightSpace D v M lam)
    (he : ∀ j, e D v j • u = 0) {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω) :
    (integralFormNegativeWord D K ω).map
        ((LinearMap.toSpanSingleton U M u).restrictScalars ℤ[T;T⁻¹]) =
      integralFormPositiveSpan D K (normalizedExtremalMonomial D v lam ω • u) := by
  rw [map_integralFormNegativeWord hv hM hu he hω]
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [smul_zero, smul_zero]
  have hgen (i : ι) := hv.pow (D.symmetrizer_pos i)
  have : IsScalarTower ℤ[T;T⁻¹] K M := .to₁₂₄ _ _ U _
  have hlam := hM.isDominant hgen hu he hu0
  have hsmul (n : ℤ) (m : M) : v ^ n • m = (T n : ℤ[T;T⁻¹]) • m := by
    rw [← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul]
  have h := normalizedExtremalMonomial_smul hlam hω hu
  rw [← zpow_natCast, hsmul] at h
  refine le_antisymm (integralFormPositiveSpan_le_of_mem ?_) (integralFormPositiveSpan_le_of_mem ?_)
  · have h' : extremalMonomial D v lam ω • u =
        (T (-(extremalExponent D lam ω : ℤ)) : ℤ[T;T⁻¹]) •
          normalizedExtremalMonomial D v lam ω • u := by
      rw [h, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
    rw [h']
    exact Submodule.smul_mem _ _ (self_mem_integralFormPositiveSpan D K _)
  · rw [h]
    exact Submodule.smul_mem _ _ (self_mem_integralFormPositiveSpan D K _)

/-- In the situation of `map_integralFormNegativeWord`, let `ω` be a word whose product has every
simple reflection as a left descent. Then `U_A^- u ⊆ U_A^-(ω) u`. -/
private theorem smul_mem_map_integralFormNegativeWord (hv : IsGenericQuantumParameter v)
    (hM : IsIntegrable D v M) {lam : X} {u : M} (hu : u ∈ weightSpace D v M lam)
    (he : ∀ j, e D v j • u = 0) {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω)
    (hω₀ : ∀ i, D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i)
    {x : U} (hx : x ∈ integralFormNegative D K) :
    x • u ∈ (integralFormNegativeWord D K ω).map
        ((LinearMap.toSpanSingleton U M u).restrictScalars ℤ[T;T⁻¹]) := by
  have hgen (i : ι) := hv.pow (D.symmetrizer_pos i)
  have hone : (1 : U) ∈ integralFormNegativeWord D K ω := by
    refine Submodule.one_le.mp ?_
    rw [← integralFormNegativeWord_nil D K]
    exact integralFormNegativeWord_mono ω.nil_sublist
  rw [integralFormNegative_def] at hx
  refine Submodule.smul_mem_of_mem_adjoin _ ?_ hx ⟨1, hone, one_smul _ u⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rintro _ - _ ⟨z, _, rfl⟩
    simp
  have hlam := hM.isDominant hgen hu he hu0
  rw [map_integralFormNegativeWord hv hM hu he hω]
  rintro _ ⟨⟨i, n⟩, rfl⟩ y hy
  exact quantumDividedPower_f_smul_mem_integralFormPositiveSpan
    (extremalMonomial_smul_mem_weightSpace hlam hω hu)
    (hM.f_smul_extremalMonomial_smul_eq_zero hgen hu he hω (hω₀ i)) n hy

end Module

/-! ### Words of the longest element -/

local notation "H" => Half (cartanBraiding D v) (cartanBraiding_symm D v)
local notation "𝒜" => halfGradedPiece (cartanBraiding D v) (cartanBraiding_symm D v)

/-- `Fᵢ^(n)` is the image of an element of degree `n αᵢ` of the half algebra. -/
private theorem exists_negativeHalf_eq_quantumDividedPower (i : ι) (n : ℕ) :
    ∃ x ∈ 𝒜 (Finsupp.single i n), negativeHalf D v x = F^(i, n) :=
  ⟨_, quantumDividedPower_halfGenerator_mem_halfGradedPiece _ _ i (v ^ D.symmetrizer i) n, by
    rw [map_quantumDividedPower, negativeHalf_generator]⟩

/-- The images of the elements of the half algebra whose homogeneous components all map to `N`. -/
private noncomputable def homogeneousCore (N : Submodule ℤ[T;T⁻¹] U) : Submodule ℤ[T;T⁻¹] U where
  carrier := {y | ∃ x : H, negativeHalf D v x = y ∧
    ∀ ν, negativeHalf D v (DirectSum.decompose 𝒜 x ν) ∈ N}
  zero_mem' := ⟨0, map_zero _, fun ν => by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨x', rfl, hx'⟩
    refine ⟨x + x', map_add _ _ _, fun ν => ?_⟩
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
    exact add_mem (hx ν) (hx' ν)
  smul_mem' := by
    rintro a _ ⟨x, rfl, hx⟩
    refine ⟨algebraMap ℤ[T;T⁻¹] K a • x, by rw [map_smul, algebraMap_smul], fun ν => ?_⟩
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, map_smul,
      algebraMap_smul]
    exact Submodule.smul_mem _ a (hx ν)

/-- The elements of `U_A^-(ω)` are images of elements of the half algebra whose homogeneous
components also map to `U_A^-(ω)`. -/
private theorem integralFormNegativeWord_le_homogeneousCore (ω : List ι) :
    integralFormNegativeWord D K ω ≤ homogeneousCore (integralFormNegativeWord D K ω) := by
  classical
  induction ω with
  | nil =>
    rw [integralFormNegativeWord_nil, Submodule.one_le]
    refine ⟨1, map_one _, fun ν => ?_⟩
    rw [DirectSum.decompose_of_mem 𝒜 (SetLike.one_mem_graded 𝒜), DirectSum.coe_of_apply]
    split_ifs
    · rw [map_one]
      exact Submodule.one_le.mp le_rfl
    · rw [Submodule.coe_zero, map_zero]
      exact zero_mem _
  | cons i ω ih =>
    rw [integralFormNegativeWord_cons, Submodule.mul_le]
    intro a ha z hz
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨n, rfl⟩ := ha
      obtain ⟨t, ht, htn⟩ := exists_negativeHalf_eq_quantumDividedPower (D := D) (K := K) i n
      obtain ⟨x, rfl, hx⟩ := ih hz
      refine ⟨t * x, by rw [map_mul, htn], fun ν => ?_⟩
      rw [DirectSum.coe_decompose_mul_of_left_mem 𝒜 ν ht]
      split_ifs
      · rw [map_mul, htn]
        exact Submodule.mul_mem_mul (Submodule.subset_span ⟨n, rfl⟩) (hx _)
      · rw [map_zero]
        exact zero_mem _
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- A word in the `Fᵢ^(n)` is the image of a homogeneous element of the half algebra. -/
private theorem exists_negativeHalf_eq_of_mem_closure {x : U}
    (hx : x ∈ Submonoid.closure (Set.range fun p : ι × ℕ => F^(p.1, p.2))) :
    ∃ ν, ∃ y ∈ 𝒜 ν, negativeHalf D v y = x := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    exact ⟨_, exists_negativeHalf_eq_quantumDividedPower i n⟩
  | one => exact ⟨0, 1, SetLike.one_mem_graded 𝒜, map_one _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ν, x, hx, rfl⟩ := hx
    obtain ⟨μ, y, hy, rfl⟩ := hy
    exact ⟨ν + μ, x * y, SetLike.mul_mem_graded hx hy, map_mul _ _ _⟩

/-- **The negative part of the integral form is spanned by the monomials along a word**: if `v` is
generic and the product of `ω = i₁ ⋯ i_r` has every simple reflection as a left descent, then the
products `F_(i₁)^(n₁) ⋯ F_(i_r)^(n_r)` span `U_A^-` over `ℤ[v, v⁻¹]`. The word need not be
reduced. -/
theorem integralFormNegativeWord_eq_of_forall_isLeftDescent
    (hv : IsGenericQuantumParameter v) {ω : List ι}
    (hω₀ : ∀ i, D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i) :
    integralFormNegativeWord D K ω = Subalgebra.toSubmodule (integralFormNegative D K) := by
  -- every simple reflection occurs in `ω`, so there are finitely many
  have : Finite ι := by
    refine Set.finite_univ_iff.mp (ω.finite_toSet.subset fun i _ => ?_)
    by_contra hi
    exact D.weylCoxeterSystem.not_isLeftDescent_wordProd_of_notMem hi (hω₀ i)
  -- a reduced subword with the same product suffices
  obtain ⟨σ, hσω, hσ, hprod⟩ := D.weylCoxeterSystem.exists_isReduced_sublist ω
  rw [← hprod] at hω₀
  refine le_antisymm (integralFormNegativeWord_le ω)
    (le_trans ?_ (integralFormNegativeWord_mono hσω))
  intro x hx
  rw [Subalgebra.mem_toSubmodule] at hx
  refine Submodule.span_le.mpr (fun x hx => ?_) (mem_integralFormNegative_iff.mp hx)
  have hxA : x ∈ integralFormNegative D K :=
    mem_integralFormNegative_iff.mpr (Submodule.subset_span hx)
  obtain ⟨ν, x, hxν, rfl⟩ := exists_negativeHalf_eq_of_mem_closure hx
  -- choose `λ` with `⟨λ, hᵢ⟩ ≥ νᵢ` and compare `x` with an element of `U_A^-(σ)` on `V(λ)`
  obtain ⟨lam, hlam⟩ := D.exists_forall_le_coweight ν.degree
  have hdom : D.IsDominant lam :=
    D.isDominant_iff.mpr fun i => (Int.natCast_nonneg _).trans (hlam i)
  obtain ⟨y, hy, hxy⟩ := smul_mem_map_integralFormNegativeWord hv
    (isIntegrable_irreducibleIntegrable hv)
    (highestVector_mem_weightSpace (D := D) (q := v) (lam := lam)) e_smul_highestVector hσ hω₀ hxA
  obtain ⟨y, rfl, hyσ⟩ := integralFormNegativeWord_le_homogeneousCore σ hy
  rw [LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, ← sub_eq_zero, ← sub_smul,
    ← map_sub, negativeHalf_smul_highestVector_eq_zero_iff hv.ne_zero hdom] at hxy
  have h := decompose_eq_zero_of_mem_integrableKernel hxy (ν := ν) fun i => by
    have h1 := hlam i
    have h2 := Finsupp.le_degree i ν
    omega
  rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, sub_eq_zero,
    DirectSum.decompose_of_mem_same 𝒜 hxν] at h
  exact h ▸ hyσ ν

/-- **The negative part of the integral form is spanned by the monomials along a word of the longest
element**: `U_A^- = U_A^-(ω)` for generic `v` and every word `ω` whose product is the longest
element. The word need not be reduced. -/
theorem integralFormNegativeWord_eq (hv : IsGenericQuantumParameter v) {ω : List ι}
    (hω₀ : D.weylCoxeterSystem.IsLongest (D.weylCoxeterSystem.wordProd ω)) :
    integralFormNegativeWord D K ω = Subalgebra.toSubmodule (integralFormNegative D K) :=
  integralFormNegativeWord_eq_of_forall_isLeftDescent hv hω₀.isLeftDescent

/-! ### The positive part -/

variable (D K) in
/-- For a word `ω = i₁ ⋯ i_r`, the `ℤ[v, v⁻¹]`-span of the products `E_(i₁)^(n₁) ⋯ E_(i_r)^(n_r)`,
as a product of submodules of `U`. -/
noncomputable def integralFormPositiveWord (ω : List ι) : Submodule ℤ[T;T⁻¹] U :=
  (ω.map fun i => Submodule.span ℤ[T;T⁻¹] (Set.range fun n => E^(i, n))).prod

variable (D K) in
@[simp]
theorem integralFormPositiveWord_nil : integralFormPositiveWord D K [] = 1 := by
  rw [integralFormPositiveWord, List.map_nil, List.prod_nil]

theorem integralFormPositiveWord_cons (i : ι) (ω : List ι) :
    integralFormPositiveWord D K (i :: ω) =
      Submodule.span ℤ[T;T⁻¹] (Set.range fun n => E^(i, n)) * integralFormPositiveWord D K ω := by
  rw [integralFormPositiveWord, List.map_cons, List.prod_cons, integralFormPositiveWord]

variable (D K) in
/-- The Chevalley involution maps `U_A^-(ω)` onto `U_A^+(ω)`. -/
theorem map_chevalleyInvolution_integralFormNegativeWord (ω : List ι) :
    (integralFormNegativeWord D K ω).map
        ((chevalleyInvolution D v).toAlgHom.restrictScalars ℤ[T;T⁻¹]).toLinearMap =
      integralFormPositiveWord D K ω := by
  induction ω with
  | nil => rw [integralFormNegativeWord_nil, integralFormPositiveWord_nil, Submodule.map_one]
  | cons i ω ih =>
    rw [integralFormNegativeWord_cons, integralFormPositiveWord_cons, Submodule.map_mul, ih,
      Submodule.map_span, ← Set.range_comp]
    refine congrArg (fun s => Submodule.span ℤ[T;T⁻¹] (Set.range s) * _) (funext fun n => ?_)
    simp

/-- **The positive part of the integral form is spanned by the monomials along a word of the longest
element**: `U_A^+ = U_A^+(ω)` for generic `v` and every word `ω` whose product is the longest
element. The word need not be reduced. -/
theorem integralFormPositiveWord_eq (hv : IsGenericQuantumParameter v) {ω : List ι}
    (hω₀ : D.weylCoxeterSystem.IsLongest (D.weylCoxeterSystem.wordProd ω)) :
    integralFormPositiveWord D K ω = Subalgebra.toSubmodule (integralFormPositive D K) := by
  rw [← map_chevalleyInvolution_integralFormNegativeWord, integralFormNegativeWord_eq hv hω₀,
    ← Subalgebra.map_toSubmodule, map_chevalleyInvolution_integralFormNegative]

end TauCeti.QuantizedEnvelopingAlgebra
