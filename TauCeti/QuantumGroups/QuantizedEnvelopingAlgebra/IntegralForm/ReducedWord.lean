/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Demazure
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ExtremalVector
import TauCeti.Algebra.Algebra.SMulMem
import TauCeti.Algebra.DirectSum.RestrictScalars
import TauCeti.Algebra.Module.GradedModule.Quotient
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

Let `u` be a highest-weight vector of weight `λ` on which every `Fᵢ` acts nilpotently, for example
any highest-weight vector of an integrable module. If `ω` is a reduced word, then
`U_A^-(ω) u = U_A^+ u_ω` for the extremal vector `u_ω` obtained from `u` along `ω`, whose weight is
`wλ` for the product `w` of `ω`. So the Demazure module of `w` is spanned by monomials. Here `u_ω`
is in Lusztig's normalization (`extremalMonomial`). The one of Kashiwara
(`normalizedExtremalMonomial`) differs from it by a power of `v`, which is a unit of `A`, so it
generates the same module.

If the product of `ω` is the longest element, then `U_A^-(ω) = U_A^-`. The word `ω` need not be
reduced, and it follows that there are finitely many simple roots. For the proof one can replace `ω`
by a reduced subword with the same product. Then `u_ω` is killed by every `Fᵢ`, so `U_A^-(ω) u` is
stable under `U_A^-`, and for the module `V(λ)` with `λ` large the map `x ↦ x u` is injective in a
given degree. No basis of `U_A^-` is used. The Chevalley involution gives the same statements for
the span `U_A^+(ω)` of the products `E_(i₁)^(n₁) ⋯ E_(i_r)^(n_r)`.

## Main definitions

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `integralFormNegativeWord`: the `A`-module `U_A^-(ω)`.
* `integralFormPositiveWord`: the `A`-module `U_A^+(ω)`.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `integralFormNegativeWord_eq_span`, `integralFormPositiveWord_eq_span`: `U_A^±(ω)` is the span of
  the products of divided powers along `ω`.
* `map_chevalleyInvolution_integralFormNegativeWord`,
  `map_chevalleyInvolution_integralFormPositiveWord`: the Chevalley involution exchanges `U_A^-(ω)`
  and `U_A^+(ω)`.
* `map_toSpanSingleton_integralFormNegativeWord`: `U_A^-(ω) u = U_A^+ u_ω` for a reduced word `ω`.
* `map_toSpanSingleton_integralFormNegativeWord_eq_normalizedExtremalMonomial`: the same for
  Kashiwara's normalization of `u_ω`.
* `integralFormNegativeWord_eq_of_forall_isLeftDescent`,
  `integralFormPositiveWord_eq_of_forall_isLeftDescent`: `U_A^±(ω) = U_A^±` if every simple
  reflection is a left descent of the product of `ω`.
* `integralFormNegativeWord_eq`, `integralFormPositiveWord_eq`: `U_A^±(ω) = U_A^±` for a word `ω`
  whose product is the longest element.

In the namespace `List.Sublist`:

* `integralFormNegativeWord_mono`, `integralFormPositiveWord_mono`: `U_A^±(σ) ⊆ U_A^±(ω)` for a
  subword `σ` of `ω`.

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
/-- `U_A^-(i₁ ⋯ i_r)` is the product of the spans of the `F_(i_k)^(n)`, `n ≥ 0`. -/
theorem integralFormNegativeWord_def (ω : List ι) : integralFormNegativeWord D K ω =
    (ω.map fun i => Submodule.span ℤ[T;T⁻¹] (Set.range fun n => F^(i, n))).prod :=
  (rfl)

variable (D K) in
@[simp]
theorem integralFormNegativeWord_nil : integralFormNegativeWord D K [] = 1 := by
  rw [integralFormNegativeWord, List.map_nil, List.prod_nil]

theorem integralFormNegativeWord_cons (i : ι) (ω : List ι) :
    integralFormNegativeWord D K (i :: ω) =
      Submodule.span ℤ[T;T⁻¹] (Set.range fun n => F^(i, n)) * integralFormNegativeWord D K ω := by
  rw [integralFormNegativeWord, List.map_cons, List.prod_cons, integralFormNegativeWord]

variable (D K) in
theorem integralFormNegativeWord_append (ω ω' : List ι) :
    integralFormNegativeWord D K (ω ++ ω') =
      integralFormNegativeWord D K ω * integralFormNegativeWord D K ω' := by
  simp only [integralFormNegativeWord, List.map_append, List.prod_append]

variable (D K) in
/-- `U_A^-(i₁ ⋯ i_r)` is the span of the products `F_(i₁)^(n₁) ⋯ F_(i_r)^(n_r)`. These are the
products over the lists `(i₁, n₁), …, (i_r, n_r)` whose first entries form the given word. -/
theorem integralFormNegativeWord_eq_span (ω : List ι) :
    integralFormNegativeWord D K ω = Submodule.span ℤ[T;T⁻¹]
      ((fun w : List (ι × ℕ) => (w.map fun p => F^(p.1, p.2)).prod) ''
        {w | w.map Prod.fst = ω}) := by
  induction ω with
  | nil => simp [Submodule.one_eq_span]
  | cons i ω ih =>
    rw [integralFormNegativeWord_cons, ih, Submodule.span_mul_span]
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨n, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨(i, n) :: w, congrArg (i :: ·) hw, List.prod_cons⟩
    · rintro ⟨_ | ⟨⟨j, n⟩, w⟩, hw, rfl⟩
      · exact absurd hw (List.cons_ne_nil i ω).symm
      · obtain ⟨rfl, hw'⟩ := List.cons.inj hw
        exact ⟨_, ⟨n, rfl⟩, _, ⟨w, hw', rfl⟩, List.prod_cons.symm⟩

/-- The product `F_(i₁)^(n₁) ⋯ F_(i_r)^(n_r)` lies in `U_A^-(i₁ ⋯ i_r)`. -/
theorem _root_.List.prod_quantumDividedPower_f_mem_integralFormNegativeWord
    (w : List (ι × ℕ)) :
    (w.map fun p => F^(p.1, p.2)).prod ∈ integralFormNegativeWord D K (w.map Prod.fst) := by
  rw [integralFormNegativeWord_eq_span]
  exact Submodule.subset_span ⟨w, rfl, rfl⟩

/-- `U_A^-(ω)` lies in `U_A^-`. -/
theorem _root_.List.integralFormNegativeWord_le (ω : List ι) :
    integralFormNegativeWord D K ω ≤ Subalgebra.toSubmodule (integralFormNegative D K) := by
  rw [integralFormNegativeWord_eq_span, Submodule.span_le]
  rintro _ ⟨w, -, rfl⟩
  refine (Subalgebra.mem_toSubmodule _).mpr (list_prod_mem fun x hx => ?_)
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  exact quantumDividedPower_f_mem_integralFormNegative p.1 p.2

/-- If `σ` is a subword of `ω`, then `U_A^-(σ) ⊆ U_A^-(ω)`, since `Fᵢ^(0) = 1`. -/
theorem _root_.List.Sublist.integralFormNegativeWord_mono {σ ω : List ι} (h : σ.Sublist ω) :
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
private theorem map_toSpanSingleton_integralFormNegativeWord_cons (i : ι) (ω : List ι) (u : M) :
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
`λ` that is killed by every `Eⱼ` and by a power of every `Fⱼ`, and let `ω` be a reduced word. Then
`U_A^-(ω) u = U_A^+ u_ω` for the extremal vector `u_ω`. The module need not be integrable. -/
theorem map_toSpanSingleton_integralFormNegativeWord (hv : IsGenericQuantumParameter v)
    {lam : X} {u : M} (hu : u ∈ weightSpace D v M lam) (he : ∀ j, e D v j • u = 0)
    (hf : ∀ j, ∃ n : ℕ, f D v j ^ n • u = 0) {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω) :
    (integralFormNegativeWord D K ω).map
        ((LinearMap.toSpanSingleton U M u).restrictScalars ℤ[T;T⁻¹]) =
      integralFormPositiveSpan D K (extremalMonomial D v lam ω • u) := by
  have hgen (i : ι) := hv.pow (D.symmetrizer_pos i)
  have : IsScalarTower ℤ[T;T⁻¹] K M := .to₁₂₄ _ _ U _
  -- `u` is the image of the highest vector under a map from the integrable module `V(λ)`
  obtain ⟨g, hg, -⟩ := existsUnique_irreducibleIntegrable_hom hgen hu he hf
  have hV := isIntegrable_irreducibleIntegrable (D := D) (lam := lam) hv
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
    rw [map_toSpanSingleton_integralFormNegativeWord_cons, ih hω', extremalMonomial_cons, mul_smul]
    rcases eq_or_ne u 0 with rfl | hu0
    · have h0 : integralFormPositiveSpan D K (0 : M) = ⊥ := by
        refine le_bot_iff.mp (integralFormPositiveSpan_le (zero_mem _) fun j n z hz => ?_)
        rw [(Submodule.mem_bot _).mp hz, smul_zero]
        exact zero_mem _
      simp only [smul_zero, h0, Submodule.map_bot, iSup_bot]
    have hlam := isDominant_of_forall_e_smul_eq_zero hgen hu he hu0 hf
    have hp := hlam.coweight_weightAction_nonneg hd
    rw [D.coweight_def] at hp
    have hy := extremalMonomial_smul_mem_weightSpace hlam hω' hu
    have hE : e D v i • extremalMonomial D v lam ω • u = 0 := by
      rw [← hg, ← map_smul, ← map_smul, hV.e_smul_extremalMonomial_smul_eq_zero hgen
        highestVector_mem_weightSpace e_smul_highestVector hω' hd, map_zero]
    have hF := f_pow_smul_eq_zero_of_e_smul_eq_zero i (hgen i) hy hE <| by
      obtain ⟨n, hn⟩ := hV.exists_pow_f_smul_eq_zero i
        (extremalMonomial D v lam ω • highestVector D v lam)
      exact ⟨n, by rw [← hg, ← map_smul, ← map_smul, hn, map_zero]⟩
    rw [Int.toNat_add hp zero_le_one, Int.toNat_one] at hF
    exact (integralFormPositiveSpan_quantumDividedPower_f_smul hy hE (Int.toNat_of_nonneg hp).symm
      (quantumDividedPower_smul_eq_zero_of_le hF le_rfl _)
      (quantumFactorial_ne_zero (hgen i) _)).symm

/-- The statement `U_A^-(ω) u = U_A^+ u_ω` of `map_toSpanSingleton_integralFormNegativeWord`, for
the extremal vector in Kashiwara's normalization. It is a power of `v` times the one in Lusztig's
normalization. -/
theorem map_toSpanSingleton_integralFormNegativeWord_eq_normalizedExtremalMonomial
    (hv : IsGenericQuantumParameter v) {lam : X} {u : M} (hu : u ∈ weightSpace D v M lam)
    (he : ∀ j, e D v j • u = 0) (hf : ∀ j, ∃ n : ℕ, f D v j ^ n • u = 0) {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) :
    (integralFormNegativeWord D K ω).map
        ((LinearMap.toSpanSingleton U M u).restrictScalars ℤ[T;T⁻¹]) =
      integralFormPositiveSpan D K (normalizedExtremalMonomial D v lam ω • u) := by
  rw [map_toSpanSingleton_integralFormNegativeWord hv hu he hf hω]
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [smul_zero, smul_zero]
  have hgen (i : ι) := hv.pow (D.symmetrizer_pos i)
  have : IsScalarTower ℤ[T;T⁻¹] K M := .to₁₂₄ _ _ U _
  have hlam := isDominant_of_forall_e_smul_eq_zero hgen hu he hu0 hf
  have h {S : Submodule ℤ[T;T⁻¹] M} {m : M} :
      v ^ (extremalExponent D lam ω : ℤ) • m ∈ S ↔ m ∈ S := by
    simpa [algebraMap_T_eq_laurentParameter_zpow] using
      Units.algebraMap_zpow_smul_mem_iff (K := K) (S := S) (x := m) (isUnit_T (R := ℤ) 1).unit
        (extremalExponent D lam ω)
  rw [normalizedExtremalMonomial_smul hlam hω hu, ← zpow_natCast]
  exact le_antisymm
    (integralFormPositiveSpan_le_of_mem (h.mp (self_mem_integralFormPositiveSpan D K _)))
    (integralFormPositiveSpan_le_of_mem (h.mpr (self_mem_integralFormPositiveSpan D K _)))

end Module

/-! ### Words of the longest element -/

local notation "H" => Half (cartanBraiding D v) (cartanBraiding_symm D v)
local notation "𝒜" => halfGradedPiece (cartanBraiding D v) (cartanBraiding_symm D v)

/-- `Fᵢ^(n)` is the image of an element of degree `n αᵢ` of the half algebra. -/
private theorem exists_negativeHalf_eq_quantumDividedPower (i : ι) (n : ℕ) :
    ∃ x ∈ 𝒜 (Finsupp.single i n), negativeHalf D v x = F^(i, n) :=
  ⟨_, quantumDividedPower_halfGenerator_mem_halfGradedPiece _ _ i (v ^ D.symmetrizer i) n, by
    rw [map_quantumDividedPower, negativeHalf_generator]⟩

/-- A product of elements `Fᵢ^(n)` is the image of a homogeneous element of the half algebra. -/
private theorem exists_negativeHalf_eq_of_mem_closure {x : U}
    (hx : x ∈ Submonoid.closure (Set.range fun p : ι × ℕ => F^(p.1, p.2))) :
    ∃ ν, ∃ y ∈ 𝒜 ν, negativeHalf D v y = x := by
  have h : Submonoid.closure (Set.range fun p : ι × ℕ => F^(p.1, p.2)) ≤
      (SetLike.homogeneousSubmonoid 𝒜).map (negativeHalf D v) := by
    rw [Submonoid.closure_le]
    rintro _ ⟨⟨i, n⟩, rfl⟩
    obtain ⟨y, hy, h⟩ := exists_negativeHalf_eq_quantumDividedPower (D := D) (K := K) i n
    exact ⟨y, ⟨_, hy⟩, h⟩
  obtain ⟨y, ⟨ν, hy⟩, rfl⟩ := h hx
  exact ⟨ν, y, hy, rfl⟩

/-- An element of `U_A^-(ω)` is the image of an element of the half algebra whose homogeneous
components also map to `U_A^-(ω)`. -/
private theorem exists_negativeHalf_eq_of_mem_integralFormNegativeWord {ω : List ι} {y : U}
    (hy : y ∈ integralFormNegativeWord D K ω) : ∃ x : H, negativeHalf D v x = y ∧
      ∀ ν, negativeHalf D v (DirectSum.decompose 𝒜 x ν) ∈ integralFormNegativeWord D K ω := by
  classical
  -- the homogeneous elements that map to `U_A^-(ω)`; their span maps onto `U_A^-(ω)`
  let s : Set H := {x | (∃ ν, x ∈ 𝒜 ν) ∧ negativeHalf D v x ∈ integralFormNegativeWord D K ω}
  have hs : (Submodule.span ℤ[T;T⁻¹] s).map
      ((negativeHalf D v).restrictScalars ℤ[T;T⁻¹]).toLinearMap =
        integralFormNegativeWord D K ω := by
    refine le_antisymm (Submodule.map_span_le _ _ _ |>.mpr fun x hx => hx.2) ?_
    conv_lhs => rw [integralFormNegativeWord_eq_span]
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl, rfl⟩
    obtain ⟨ν, x, hx, h⟩ := exists_negativeHalf_eq_of_mem_closure (D := D) (K := K)
      (x := (w.map fun p => F^(p.1, p.2)).prod) <| list_prod_mem fun x hx => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
        exact Submonoid.subset_closure ⟨p, rfl⟩
    refine ⟨x, Submodule.subset_span ⟨⟨ν, hx⟩, ?_⟩, h⟩
    rw [h]
    exact w.prod_quantumDividedPower_f_mem_integralFormNegativeWord
  have hhom : DirectSum.SetLike.IsHomogeneous 𝒜 (Submodule.span ℤ[T;T⁻¹] s) :=
    (DirectSum.isHomogeneous_restrictScalars_iff (R := ℤ[T;T⁻¹]) 𝒜 _).mp <|
      (InternalGrading.isHomogeneous_ofDecomposition_piece_iff _ _).mp <|
        InternalGrading.isHomogeneous_span _ s fun x hx => by
          rw [InternalGrading.ofDecomposition_piece]
          exact hx.1
  rw [← hs] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, rfl, fun ν => ⟨_, hhom ν hx, rfl⟩⟩

/-- If `νᵢ ≤ ⟨λ, hᵢ⟩` for all `i`, then the map `x ↦ x u_λ` into `V(λ)` is injective in degree `ν`.
So an element of degree `ν` lies in `U_A^-(ω)` as soon as it maps into `U_A^-(ω) u_λ`. -/
private theorem negativeHalf_mem_integralFormNegativeWord_of_smul_highestVector_mem {lam : X}
    {ν : ι →₀ ℕ} (hν : ∀ i, (ν i : ℤ) ≤ D.coweight lam i) {ω : List ι} {x : H} (hx : x ∈ 𝒜 ν)
    (h : negativeHalf D v x • highestVector D v lam ∈ (integralFormNegativeWord D K ω).map
      ((LinearMap.toSpanSingleton U _ (highestVector D v lam)).restrictScalars ℤ[T;T⁻¹])) :
    negativeHalf D v x ∈ integralFormNegativeWord D K ω := by
  have hdom : D.IsDominant lam :=
    D.isDominant_iff.mpr fun i => (Int.natCast_nonneg _).trans (hν i)
  obtain ⟨y, hy, hxy⟩ := h
  obtain ⟨y, rfl, hyω⟩ := exists_negativeHalf_eq_of_mem_integralFormNegativeWord hy
  rw [LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, ← sub_eq_zero, ← sub_smul,
    ← map_sub, negativeHalf_smul_highestVector_eq_zero_iff (laurentParameter_ne_zero K) hdom] at hxy
  have h := decompose_eq_zero_of_mem_integrableKernel hxy (ν := ν) fun i => by
    have h1 := hν i
    omega
  rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, sub_eq_zero,
    DirectSum.decompose_of_mem_same 𝒜 hx] at h
  exact h ▸ hyω ν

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
  refine le_antisymm ω.integralFormNegativeWord_le
    (le_trans ?_ hσω.integralFormNegativeWord_mono)
  intro x hx
  rw [Subalgebra.mem_toSubmodule] at hx
  refine Submodule.span_le.mpr (fun x hx => ?_) (mem_integralFormNegative_iff.mp hx)
  have hxA : x ∈ integralFormNegative D K :=
    mem_integralFormNegative_iff.mpr (Submodule.subset_span hx)
  obtain ⟨ν, x, hxν, rfl⟩ := exists_negativeHalf_eq_of_mem_closure hx
  -- choose `λ` with `⟨λ, hᵢ⟩ ≥ νᵢ`; then it suffices that `x u_λ ∈ U_A^-(σ) u_λ`
  obtain ⟨lam, hlam⟩ := D.exists_forall_le_coweight ν.degree
  have hdom : D.IsDominant lam :=
    D.isDominant_iff.mpr fun i => (Int.natCast_nonneg _).trans (hlam i)
  -- every `Fᵢ` kills the extremal vector, so `U_A^-(σ) u` is stable under `U_A`
  have hgen (i : ι) := hv.pow (D.symmetrizer_pos i)
  have hM := isIntegrable_irreducibleIntegrable (D := D) (lam := lam) hv
  have hu := highestVector_mem_weightSpace (D := D) (q := v) (lam := lam)
  have hone : (1 : U) ∈ integralFormNegativeWord D K σ := by
    simpa using σ.nil_sublist.integralFormNegativeWord_mono (D := D) (K := K)
  have hmap := map_toSpanSingleton_integralFormNegativeWord hv hu e_smul_highestVector
    (fun i => hM.exists_pow_f_smul_eq_zero i _) hσ
  refine negativeHalf_mem_integralFormNegativeWord_of_smul_highestVector_mem (lam := lam)
    (fun i => ?_) hxν ?_
  · have h1 := hlam i
    have h2 := Finsupp.le_degree i ν
    omega
  rw [hmap]
  refine smul_mem_integralFormPositiveSpan_of_mem_integralForm
    (extremalMonomial_smul_mem_weightSpace hdom hσ hu)
    (fun i => hM.f_smul_extremalMonomial_smul_eq_zero hgen hu e_smul_highestVector hσ (hω₀ i))
    (integralFormNegative_le_integralForm D K hxA) ?_
  rw [← hmap]
  exact ⟨1, hone, by
    rw [LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, one_smul]⟩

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
/-- `U_A^+(i₁ ⋯ i_r)` is the product of the spans of the `E_(i_k)^(n)`, `n ≥ 0`. -/
theorem integralFormPositiveWord_def (ω : List ι) : integralFormPositiveWord D K ω =
    (ω.map fun i => Submodule.span ℤ[T;T⁻¹] (Set.range fun n => E^(i, n))).prod :=
  (rfl)

variable (D K) in
@[simp]
theorem integralFormPositiveWord_nil : integralFormPositiveWord D K [] = 1 := by
  rw [integralFormPositiveWord, List.map_nil, List.prod_nil]

theorem integralFormPositiveWord_cons (i : ι) (ω : List ι) :
    integralFormPositiveWord D K (i :: ω) =
      Submodule.span ℤ[T;T⁻¹] (Set.range fun n => E^(i, n)) * integralFormPositiveWord D K ω := by
  rw [integralFormPositiveWord, List.map_cons, List.prod_cons, integralFormPositiveWord]

variable (D K) in
/-- **The Chevalley involution maps `U_A^-(ω)` onto `U_A^+(ω)`.** -/
@[simp]
theorem map_chevalleyInvolution_integralFormNegativeWord (ω : List ι) :
    (integralFormNegativeWord D K ω).map
        ((chevalleyInvolution D v).toLinearEquiv.toLinearMap.restrictScalars ℤ[T;T⁻¹]) =
      integralFormPositiveWord D K ω := by
  rw [← AlgEquiv.toAlgHom_toLinearMap, ← AlgHom.toLinearMap_restrictScalars]
  induction ω with
  | nil => rw [integralFormNegativeWord_nil, integralFormPositiveWord_nil, Submodule.map_one]
  | cons i ω ih =>
    rw [integralFormNegativeWord_cons, integralFormPositiveWord_cons, Submodule.map_mul, ih,
      Submodule.map_span, ← Set.range_comp]
    refine congrArg (fun s => Submodule.span ℤ[T;T⁻¹] (Set.range s) * _) (funext fun n => ?_)
    simp

variable (D K) in
/-- **The Chevalley involution maps `U_A^+(ω)` onto `U_A^-(ω)`.** -/
@[simp]
theorem map_chevalleyInvolution_integralFormPositiveWord (ω : List ι) :
    (integralFormPositiveWord D K ω).map
        ((chevalleyInvolution D v).toLinearEquiv.toLinearMap.restrictScalars ℤ[T;T⁻¹]) =
      integralFormNegativeWord D K ω := by
  have h : ((chevalleyInvolution D v).toLinearEquiv.toLinearMap.restrictScalars ℤ[T;T⁻¹]) ∘ₗ
      ((chevalleyInvolution D v).toLinearEquiv.toLinearMap.restrictScalars ℤ[T;T⁻¹]) =
        LinearMap.id := LinearMap.ext fun x => by simp
  rw [← map_chevalleyInvolution_integralFormNegativeWord, ← Submodule.map_comp, h,
    Submodule.map_id]

variable (D K) in
theorem integralFormPositiveWord_append (ω ω' : List ι) :
    integralFormPositiveWord D K (ω ++ ω') =
      integralFormPositiveWord D K ω * integralFormPositiveWord D K ω' := by
  simp only [integralFormPositiveWord, List.map_append, List.prod_append]

variable (D K) in
/-- `U_A^+(i₁ ⋯ i_r)` is the span of the products `E_(i₁)^(n₁) ⋯ E_(i_r)^(n_r)`. These are the
products over the lists `(i₁, n₁), …, (i_r, n_r)` whose first entries form the given word. -/
theorem integralFormPositiveWord_eq_span (ω : List ι) :
    integralFormPositiveWord D K ω = Submodule.span ℤ[T;T⁻¹]
      ((fun w : List (ι × ℕ) => (w.map fun p => E^(p.1, p.2)).prod) ''
        {w | w.map Prod.fst = ω}) := by
  rw [← map_chevalleyInvolution_integralFormNegativeWord, integralFormNegativeWord_eq_span,
    Submodule.map_span, Set.image_image]
  refine congrArg _ (Set.image_congr fun w _ => ?_)
  simp [map_list_prod, Function.comp_def]

/-- The product `E_(i₁)^(n₁) ⋯ E_(i_r)^(n_r)` lies in `U_A^+(i₁ ⋯ i_r)`. -/
theorem _root_.List.prod_quantumDividedPower_e_mem_integralFormPositiveWord
    (w : List (ι × ℕ)) :
    (w.map fun p => E^(p.1, p.2)).prod ∈ integralFormPositiveWord D K (w.map Prod.fst) := by
  rw [integralFormPositiveWord_eq_span]
  exact Submodule.subset_span ⟨w, rfl, rfl⟩

/-- `U_A^+(ω)` lies in `U_A^+`. -/
theorem _root_.List.integralFormPositiveWord_le (ω : List ι) :
    integralFormPositiveWord D K ω ≤ Subalgebra.toSubmodule (integralFormPositive D K) := by
  rw [← map_chevalleyInvolution_integralFormNegativeWord,
    ← map_chevalleyInvolution_integralFormNegative, Subalgebra.map_toSubmodule,
    AlgHom.toLinearMap_restrictScalars, AlgEquiv.toAlgHom_toLinearMap]
  exact Submodule.map_mono ω.integralFormNegativeWord_le

/-- If `σ` is a subword of `ω`, then `U_A^+(σ) ⊆ U_A^+(ω)`, since `Eᵢ^(0) = 1`. -/
theorem _root_.List.Sublist.integralFormPositiveWord_mono {σ ω : List ι} (h : σ.Sublist ω) :
    integralFormPositiveWord D K σ ≤ integralFormPositiveWord D K ω := by
  rw [← map_chevalleyInvolution_integralFormNegativeWord,
    ← map_chevalleyInvolution_integralFormNegativeWord]
  exact Submodule.map_mono h.integralFormNegativeWord_mono

/-- **The positive part of the integral form is spanned by the monomials along a word**: if `v` is
generic and the product of `ω = i₁ ⋯ i_r` has every simple reflection as a left descent, then the
products `E_(i₁)^(n₁) ⋯ E_(i_r)^(n_r)` span `U_A^+` over `ℤ[v, v⁻¹]`. The word need not be
reduced. -/
theorem integralFormPositiveWord_eq_of_forall_isLeftDescent
    (hv : IsGenericQuantumParameter v) {ω : List ι}
    (hω₀ : ∀ i, D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i) :
    integralFormPositiveWord D K ω = Subalgebra.toSubmodule (integralFormPositive D K) := by
  rw [← map_chevalleyInvolution_integralFormNegativeWord,
    integralFormNegativeWord_eq_of_forall_isLeftDescent hv hω₀,
    ← AlgEquiv.toAlgHom_toLinearMap, ← AlgHom.toLinearMap_restrictScalars,
    ← Subalgebra.map_toSubmodule, map_chevalleyInvolution_integralFormNegative]

/-- **The positive part of the integral form is spanned by the monomials along a word of the longest
element**: `U_A^+ = U_A^+(ω)` for generic `v` and every word `ω` whose product is the longest
element. The word need not be reduced. -/
theorem integralFormPositiveWord_eq (hv : IsGenericQuantumParameter v) {ω : List ι}
    (hω₀ : D.weylCoxeterSystem.IsLongest (D.weylCoxeterSystem.wordProd ω)) :
    integralFormPositiveWord D K ω = Subalgebra.toSubmodule (integralFormPositive D K) :=
  integralFormPositiveWord_eq_of_forall_isLeftDescent hv hω₀.isLeftDescent

end TauCeti.QuantizedEnvelopingAlgebra
