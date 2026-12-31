/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Continuity
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.SymbolMap
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Changes of coordinates of weakly parameter-dependent symbols

Let `a(x, ξ, r)` be a weakly parameter-dependent symbol of frequency order `m` and anisotropy `d`,
holomorphic in the reciprocal spectral parameter `r ∈ R` (`TauCeti.WeakParameterSymbol`), let `κ` be
a diffeomorphism between open sets of `ℝⁿ`, and let `φ`, `ψ` be cutoffs with compact supports in the
source of `κ`. At each parameter the transported operator

`u ↦ φ · Op(a(r)) ((ψ u) ∘ κ⁻¹) ∘ κ`

is `Op(b(r))` for a unique symbol `b(r)` of order `m`, the change of coordinates
`TauCeti.Symbol.coordinateChangeCLM` of `a(r)`. This file proves that `b(x, ξ, r)` is again weakly
parameter-dependent, of frequency order `m` and anisotropy `d`, and that its complete expansion

`b(r) ∼ ∑ₖ φ Tₖ(a(r))`

holds in the weakly parameter-dependent symbols: the term `φ Tₖ(a)` has frequency order `m - k`, and
so has the remainder after `k` terms, with all parameter derivatives and uniformly in `r`. So the
class of operators with weakly parametric symbols of Grubb and Seeley is invariant under changes of
coordinates.

The leading term is `φ(x) ψ(x) a(κ x, (Dκ(x)*)⁻¹ ξ, r)`, a cutoff of the pullback
`TauCeti.WeakParameterSymbol.pullback` for a diffeomorphism `κ` of the whole space.

## Main definitions and results

* `TauCeti.WeakParameterSymbol.coordinateChange`: the change of coordinates, with values the
  changes of coordinates of the values, and
  `TauCeti.WeakParameterSymbol.quantizeSchwartzValue_coordinateChange`: its quantization is the
  transported operator at each parameter.
* `TauCeti.WeakParameterSymbol.coordinateChangeTerm`: the terms `φ Tₖ(a)`, with leading term
  `TauCeti.WeakParameterSymbol.coefficient_coordinateChangeTerm_zero`.
* `TauCeti.WeakParameterSymbol.isAsymptoticSum_coordinateChange`: the complete expansion.
* `TauCeti.WeakParameterSymbol.exists_coefficient_eq_coordinateChange_of_disjoint`: between cutoffs
  with disjoint supports, the change of coordinates has every frequency order.
* `TauCeti.WeakParameterSymbol.exists_quantizeSchwartzValue_eq_smul_of_disjoint`: for cutoffs `φ`,
  `ψ` with disjoint supports, `φ Op(a(r)) ψ` is a quantization of every frequency order.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.coordinateChange`: asymptotic sums are preserved.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.coordinateChange_diagonalTerms`: the expansion of the
  changed symbol in terms of an expansion of the symbol.
* `TauCeti.WeakParameterSymbol.coordinateChange_coordinateChange`: changes of coordinates compose.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.17.
-/

public section

noncomputable section

open Set
open scoped ContDiff SchwartzMap Distributions

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {d d' m m' : ℝ} {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)}
  (hκ : ContDiffOn ℝ ∞ κ κ.source) (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
  (φ ψ : 𝓓(⟨κ.source, κ.open_source⟩, ℝ))

/-! ### The change of coordinates -/

/-- **The change of coordinates of weakly parameter-dependent symbols.** For a diffeomorphism `κ`
from an open set of `ℝⁿ` onto another and cutoffs `φ`, `ψ` with compact supports in the source of
`κ`, the value at the parameter `r` is the symbol of the transported operator
`u ↦ φ · Op(a(r)) ((ψ u) ∘ κ⁻¹) ∘ κ`
(`TauCeti.WeakParameterSymbol.quantizeSchwartzValue_coordinateChange`). The frequency order and the
anisotropy do not change. -/
def coordinateChange : WeakParameterSymbol n R V W d m →ₗ[ℂ] WeakParameterSymbol n R V W d m :=
  symbolMap (s := fun μ ↦ μ) (fun _ ↦ Symbol.coordinateChangeCLM hκ hκ' φ ψ)
    (fun _ _ h b ↦ by simp) fun _ ↦ le_rfl

@[simp]
theorem eval_coordinateChange (a : WeakParameterSymbol n R V W d m) (r : ℂ) :
    (coordinateChange hκ hκ' φ ψ a).eval r = Symbol.coordinateChangeCLM hκ hκ' φ ψ (a.eval r) :=
  eval_symbolMap ..

@[simp]
theorem coefficient_coordinateChange (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (coordinateChange hκ hκ' φ ψ a).coefficient p r =
      (Symbol.coordinateChangeCLM hκ hκ' φ ψ (a.eval r)).coefficient p :=
  coefficient_symbolMap ..

@[simp]
theorem toSymbol_coordinateChange (a : WeakParameterSymbol n R V W d m) {r : ℂ} (hr : r ∈ R) :
    (coordinateChange hκ hκ' φ ψ a).toSymbol hr =
      Symbol.coordinateChangeCLM hκ hκ' φ ψ (a.toSymbol hr) :=
  toSymbol_symbolMap ..

/-- The parameter derivatives of the change of coordinates are the changes of coordinates of the
parameter derivatives. -/
@[simp]
theorem iteratedDerivSymbol_coordinateChange (a : WeakParameterSymbol n R V W d m) (j : ℕ) {r : ℂ}
    (hr : r ∈ R) :
    (coordinateChange hκ hκ' φ ψ a).iteratedDerivSymbol j hr =
      Symbol.coordinateChangeCLM hκ hκ' φ ψ (a.iteratedDerivSymbol j hr) :=
  (iteratedDerivSymbol_symbolMap ..).trans (Symbol.inclusion_self _)

/-- **The quantization of a change of coordinates** is the transported operator at each parameter:
`Op(b(r)) u = φ · Op(a(r)) v ∘ κ` for the change of coordinates `b` of `a`, where `v` is
`(ψ u) ∘ κ⁻¹` on the target of `κ` and `0` off it. -/
theorem quantizeSchwartzValue_coordinateChange (a : WeakParameterSymbol n R V W d m) (r : ℂ)
    {u v : 𝓢(CoordinateSpace n, V)} (hv : ∀ y ∈ κ.source, v (κ y) = ψ y • u y)
    (hv0 : ∀ z ∉ κ.target, v z = 0) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((coordinateChange hκ hκ' φ ψ a).eval r).coefficient u x =
      φ x • quantizeSchwartzValue (a.eval r).coefficient v (κ x) := by
  rw [eval_coordinateChange, Symbol.quantizeSchwartzValue_coordinateChangeCLM hκ hκ' φ ψ _ hv hv0]

/-- The change of coordinates commutes with the inclusions of orders and anisotropies. -/
@[simp]
theorem coordinateChange_inclusion (hm : m ≤ m') (hd : d ≤ d')
    (a : WeakParameterSymbol n R V W d m) :
    coordinateChange hκ hκ' φ ψ (inclusion hm hd a) =
      inclusion hm hd (coordinateChange hκ hκ' φ ψ a) :=
  WeakParameterSymbol.ext (funext fun p ↦ funext fun r ↦ by simp)

/-- The change of coordinates of a parameter-independent symbol is the change of coordinates of
ordinary symbols. -/
@[simp]
theorem coordinateChange_ofSymbol (b : Symbol n V W m) :
    coordinateChange hκ hκ' φ ψ (ofSymbol b : WeakParameterSymbol n R V W d m) =
      ofSymbol (Symbol.coordinateChangeCLM hκ hκ' φ ψ b) :=
  symbolMap_ofSymbol ..

/-- The change of coordinates vanishes at the positions where the output cutoff `φ` does. -/
theorem coefficient_coordinateChange_of_eq_zero (a : WeakParameterSymbol n R V W d m)
    {x : CoordinateSpace n} (hx : φ x = 0) (ξ : CoordinateSpace n) (r : ℂ) :
    (coordinateChange hκ hκ' φ ψ a).coefficient (x, ξ) r = 0 := by
  rw [coefficient_coordinateChange,
    Symbol.coefficient_coordinateChangeCLM_of_eq_zero hκ hκ' φ ψ _ hx]

/-- **The change of coordinates of an asymptotic sum** is the asymptotic sum of the changes of
coordinates. -/
theorem IsAsymptoticSum.coordinateChange {m : ℕ → ℝ} {b : WeakParameterSymbol n R V W d (m 0)}
    {a : ∀ k, WeakParameterSymbol n R V W d (m k)} (h : b.IsAsymptoticSum a) :
    (coordinateChange hκ hκ' φ ψ b).IsAsymptoticSum fun k ↦ coordinateChange hκ hκ' φ ψ (a k) :=
  h.symbolMap (s := fun μ ↦ μ) (fun _ ↦ Symbol.coordinateChangeCLM hκ hκ' φ ψ)
    (fun _ _ h b ↦ by simp) fun _ _ ↦ le_rfl

/-- **Changes of coordinates compose.** Changing coordinates by `κ₂` with the cutoffs `φ₂`, `ψ₂` and
then by `κ₁` with the cutoffs `φ₁`, `ψ₁` is the change of coordinates by any diffeomorphism `κ`
extending `κ₂ ∘ κ₁`, with the cutoffs `φ₁ · (φ₂ ∘ κ₁)` and `ψ₁ · (ψ₂ ∘ κ₁)`. This is an exact
identity of symbols, at every parameter. -/
theorem coordinateChange_coordinateChange
    {κ₁ κ₂ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)}
    (hκ₁ : ContDiffOn ℝ ∞ κ₁ κ₁.source) (hκ₁' : ContDiffOn ℝ ∞ κ₁.symm κ₁.target)
    (hκ₂ : ContDiffOn ℝ ∞ κ₂ κ₂.source) (hκ₂' : ContDiffOn ℝ ∞ κ₂.symm κ₂.target)
    (hs : (κ₁.trans κ₂).source ⊆ κ.source) (hE : EqOn κ (κ₁.trans κ₂) (κ₁.trans κ₂).source)
    (φ₁ ψ₁ : 𝓓(⟨κ₁.source, κ₁.open_source⟩, ℝ)) (φ₂ ψ₂ : 𝓓(⟨κ₂.source, κ₂.open_source⟩, ℝ))
    (hφ : ∀ x, φ x = φ₁ x * φ₂ (κ₁ x)) (hψ : ∀ x, ψ x = ψ₁ x * ψ₂ (κ₁ x))
    (a : WeakParameterSymbol n R V W d m) :
    coordinateChange hκ₁ hκ₁' φ₁ ψ₁ (coordinateChange hκ₂ hκ₂' φ₂ ψ₂ a) =
      coordinateChange hκ hκ' φ ψ a :=
  WeakParameterSymbol.ext <| funext fun p ↦ funext fun r ↦ by
    rw [coefficient_coordinateChange, eval_coordinateChange,
      Symbol.coordinateChangeCLM_coordinateChangeCLM hκ hκ' φ ψ hκ₁ hκ₁' hκ₂ hκ₂' hs hE φ₁ ψ₁ φ₂ ψ₂
        hφ hψ, coefficient_coordinateChange]

/-! ### The expansion -/

/-- **The terms of the change of coordinates**: the weakly parameter-dependent symbol
`φ(x) Tₖ(a(r))(x, ξ)` of frequency order `m - k`, for the `k`-th term `Tₖ` of the expansion of the
change of coordinates (`TauCeti.kuranishiTerm`). -/
def coordinateChangeTerm (k : ℕ) :
    WeakParameterSymbol n R V W d m →ₗ[ℂ] WeakParameterSymbol n R V W d (m - k) :=
  symbolMap (s := fun μ ↦ μ - k) (fun _ ↦ Symbol.coordinateChangeTermCLM hκ hκ' φ ψ k)
    (fun _ _ h b ↦ funext fun p ↦ by simp) fun j ↦ by linarith

@[simp]
theorem eval_coordinateChangeTerm (k : ℕ) (a : WeakParameterSymbol n R V W d m) (r : ℂ) :
    (coordinateChangeTerm hκ hκ' φ ψ k a).eval r =
      Symbol.coordinateChangeTermCLM hκ hκ' φ ψ k (a.eval r) :=
  eval_symbolMap ..

@[simp]
theorem coefficient_coordinateChangeTerm (k : ℕ) (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (coordinateChangeTerm hκ hκ' φ ψ k a).coefficient p r =
      φ p.1 • kuranishiTerm κ ψ (a.eval r).coefficient k p :=
  (coefficient_symbolMap ..).trans (Symbol.coefficient_coordinateChangeTermCLM ..)

@[simp]
theorem toSymbol_coordinateChangeTerm (k : ℕ) (a : WeakParameterSymbol n R V W d m) {r : ℂ}
    (hr : r ∈ R) :
    (coordinateChangeTerm hκ hκ' φ ψ k a).toSymbol hr =
      Symbol.coordinateChangeTermCLM hκ hκ' φ ψ k (a.toSymbol hr) :=
  toSymbol_symbolMap ..

/-- The parameter derivatives of the terms of the change of coordinates are the terms for the
parameter derivatives. -/
@[simp]
theorem iteratedDerivSymbol_coordinateChangeTerm (k : ℕ) (a : WeakParameterSymbol n R V W d m)
    (j : ℕ) {r : ℂ} (hr : r ∈ R) :
    (coordinateChangeTerm hκ hκ' φ ψ k a).iteratedDerivSymbol j hr =
      Symbol.inclusion (le_of_eq (by ring))
        (Symbol.coordinateChangeTermCLM hκ hκ' φ ψ k (a.iteratedDerivSymbol j hr)) :=
  iteratedDerivSymbol_symbolMap ..

/-- **The leading term of the change of coordinates** is the pullback by the cotangent map, cut off:
`φ(x) ψ(x) a(κ x, (Dκ(x)*)⁻¹ ξ, r)`. -/
theorem coefficient_coordinateChangeTerm_zero (a : WeakParameterSymbol n R V W d m)
    (x ξ : CoordinateSpace n) (r : ℂ) :
    (coordinateChangeTerm hκ hκ' φ ψ 0 a).coefficient (x, ξ) r = (φ x * ψ x) •
      a.coefficient (κ x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ x)) ξ) r := by
  by_cases hx : φ x = 0
  · simp [hx]
  · have hxs : x ∈ κ.source := φ.tsupport_subset (subset_tsupport _ hx)
    rw [coefficient_coordinateChangeTerm, kuranishiTerm_zero _ _ _
      (ContinuousLinearMap.isInvertible_iff_isUnit.1
        (κ.isInvertible_fderiv_of_contDiffOn hκ hκ' (by simp) hxs)), smul_smul, coefficient_eval]

/-- **The complete expansion of the change of coordinates**: the change of coordinates of a weakly
parameter-dependent symbol `a` is an asymptotic sum of the terms `φ Tₖ(a)` of frequency orders
`m - k`. The remainders are weakly parameter-dependent, so their estimates hold uniformly in the
parameter, and so do those of their parameter derivatives. -/
theorem isAsymptoticSum_coordinateChange (a : WeakParameterSymbol n R V W d m) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m - k)
      (inclusion (by simp) le_rfl (coordinateChange hκ hκ' φ ψ a))
      fun k ↦ coordinateChangeTerm hκ hκ' φ ψ k a :=
  isAsymptoticSum_iff.2 fun N ↦
    ⟨symbolMap (s := fun μ ↦ μ - N) (fun _ ↦ Symbol.coordinateChangeRemainderCLM hκ hκ' φ ψ N)
      (fun _ _ h b ↦ funext fun p ↦ by simp) (fun j ↦ by linarith) a,
      funext fun p ↦ funext fun r ↦ by simp⟩

/-- **Changes of coordinates between separated cutoffs.** If the supports of the cutoffs `φ` and `ψ`
are disjoint, every term `φ Tₖ(a)` of the expansion vanishes, so the change of coordinates of `a` is
a weakly parameter-dependent symbol of every frequency order `m'`, with the same anisotropy. This is
pseudolocality, uniformly in the parameter and for every parameter derivative. -/
theorem exists_coefficient_eq_coordinateChange_of_disjoint
    (hφψ : Disjoint (tsupport φ) (tsupport ψ)) (a : WeakParameterSymbol n R V W d m) (m' : ℝ) :
    ∃ b : WeakParameterSymbol n R V W d m',
      b.coefficient = (coordinateChange hκ hκ' φ ψ a).coefficient := by
  obtain ⟨N, hN⟩ := exists_nat_ge (m - m')
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 (isAsymptoticSum_coordinateChange hκ hκ' φ ψ a) N
  have hterm (k : ℕ) : (coordinateChangeTerm hκ hκ' φ ψ k a).coefficient = 0 := by
    funext p r
    rw [coefficient_coordinateChangeTerm]
    by_cases hp : p.1 ∈ tsupport φ
    · rw [kuranishiTerm_eq_zero_of_notMem_tsupport _ _ _ (hφψ.notMem_of_mem_left hp), smul_zero]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
      rfl
  refine ⟨inclusion (by linarith) le_rfl c, ?_⟩
  rw [coefficient_inclusion, ← hc]
  simp [hterm]

/-- **Pseudolocality of the quantization.** If the supports of the cutoffs `φ` and `ψ` are disjoint,
the operators `u ↦ φ · Op(a(r)) (ψ u)` are the quantizations of a weakly parameter-dependent symbol
of every frequency order `m'`, with the same anisotropy: the change of coordinates of `a` by the
identity of `ℝⁿ`. -/
theorem exists_quantizeSchwartzValue_eq_smul_of_disjoint
    {Ω : TopologicalSpace.Opens (CoordinateSpace n)} {φ ψ : 𝓓(Ω, ℝ)}
    (hφψ : Disjoint (tsupport φ) (tsupport ψ)) (a : WeakParameterSymbol n R V W d m) (m' : ℝ) :
    ∃ b : WeakParameterSymbol n R V W d m',
      ∀ (r : ℂ) {u v : 𝓢(CoordinateSpace n, V)}, (∀ y, v y = ψ y • u y) →
        ∀ x, quantizeSchwartzValue (b.eval r).coefficient u x =
          φ x • quantizeSchwartzValue (a.eval r).coefficient v x := by
  -- Read `φ` and `ψ` as cutoffs in the source `ℝⁿ` of the identity.
  set κ := OpenPartialHomeomorph.refl (CoordinateSpace n)
  have hκ : ContDiffOn ℝ ∞ κ κ.source := contDiff_id.contDiffOn
  have hκ' : ContDiffOn ℝ ∞ κ.symm κ.target := contDiff_id.contDiffOn
  let φ' : 𝓓(⟨κ.source, κ.open_source⟩, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  let ψ' : 𝓓(⟨κ.source, κ.open_source⟩, ℝ) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  obtain ⟨b, hb⟩ := exists_coefficient_eq_coordinateChange_of_disjoint hκ hκ' φ' ψ' hφψ a m'
  refine ⟨b, fun r u v hv x ↦ ?_⟩
  have hbr : (b.eval r).coefficient = ((coordinateChange hκ hκ' φ' ψ' a).eval r).coefficient :=
    funext fun p ↦ by rw [coefficient_eval, coefficient_eval, hb]
  rw [hbr]
  exact quantizeSchwartzValue_coordinateChange hκ hκ' φ' ψ' a r (fun y _ ↦ hv y)
    (fun z hz ↦ absurd (mem_univ z) hz) x

/-- **The change of coordinates of an expansion.** If `a ∼ ∑ⱼ aⱼ` with `aⱼ` of order `m - j`, the
change of coordinates of `a` is an asymptotic sum of the symbols `∑_{j + k = l} φ Tₖ(aⱼ)` of orders
`m - l`. -/
theorem IsAsymptoticSum.coordinateChange_diagonalTerms {a : WeakParameterSymbol n R V W d m}
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}
    (h : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl a) t) :
    IsAsymptoticSum (m := fun l : ℕ ↦ m - l)
      (inclusion (by simp) le_rfl (WeakParameterSymbol.coordinateChange hκ hκ' φ ψ a))
      (WeakParameterSymbol.diagonalTerms fun j k ↦ coordinateChangeTerm hκ hκ' φ ψ k (t j)) :=
  IsAsymptoticSum.diagonalTerms
    (by simpa only [coordinateChange_inclusion] using h.coordinateChange hκ hκ' φ ψ)
    fun j ↦ isAsymptoticSum_coordinateChange hκ hκ' φ ψ (t j)

end WeakParameterSymbol

end TauCeti
