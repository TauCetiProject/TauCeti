/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Continuity
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.CoordinateChange

/-!
# Changes of frame of weakly parameter-dependent symbols

Let `a(x, ξ, r) : V → W` be a weakly parameter-dependent symbol of frequency order `m` and
anisotropy `d`, holomorphic in the reciprocal spectral parameter `r ∈ R`
(`TauCeti.WeakParameterSymbol`). Changing the frames of the two bundles by smooth families
`Φ(x) : W → W'` and `Ψ(x) : V' → V`, with `Ψ` compactly supported, replaces `Op(a(r))` by the
operator `u ↦ Φ · Op(a(r)) (Ψ u)`, the quantization of the frame change `Φ (a(r) # Ψ)`
(`TauCeti.Symbol.frameChange`). This file proves that the frame change is again weakly
parameter-dependent, of frequency order `m` and anisotropy `d`, and that its expansion

`Φ (a # Ψ) ∼ ∑ₖ ((-i)^k / k!) ∑_{|w| = k} Φ ∘ ∂_ξ^w a ∘ ∂_x^w Ψ`

holds in the weakly parameter-dependent symbols, with terms and remainders of frequency orders
`m - k`.

With the changes of coordinates `TauCeti.WeakParameterSymbol.coordinateChange` this gives the
transformation law of the weakly parametric operators between sections of vector bundles, in local
trivializations: after a change of coordinates `κ` and a change of frames, the operators with symbol
`a` have a weakly parameter-dependent symbol of the same frequency order and anisotropy
(`TauCeti.WeakParameterSymbol.quantizeSchwartzValue_frameChange_coordinateChange`).

## Main definitions and results

* `TauCeti.WeakParameterSymbol.frameChange`: the frame change, with values the frame changes of the
  values, and `TauCeti.WeakParameterSymbol.quantizeSchwartzValue_frameChange`: its quantization is
  the operator in the new frames at each parameter.
* `TauCeti.WeakParameterSymbol.frameChangeTerm`,
  `TauCeti.WeakParameterSymbol.isAsymptoticSum_frameChange`: the frame transformation formula.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.frameChange`: asymptotic sums are preserved.
* `TauCeti.WeakParameterSymbol.IsAsymptoticSum.frameChange_diagonalTerms`: the expansion of the
  changed symbol in terms of an expansion of the symbol.
* `TauCeti.WeakParameterSymbol.frameChange_frameChange`: changes of frame compose.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.5)–(2.7)
  and §8.
-/

public section

noncomputable section

open scoped ContDiff SchwartzMap Distributions

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V V' W W' : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup W'] [NormedSpace ℂ W'] {d d' m m' : ℝ}
  {Φ : CoordinateSpace n → W →L[ℂ] W'} {Ψ : CoordinateSpace n → V' →L[ℂ] V}
  (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)

/-! ### The frame change -/

/-- **The frame change of weakly parameter-dependent symbols** by a smooth family `Φ(x) : W → W'`
and a compactly supported smooth family `Ψ(x) : V' → V`: the symbol whose value at the parameter `r`
is the frame change `Φ (a(r) # Ψ)`, with quantization `u ↦ Φ · Op(a(r)) (Ψ u)`
(`TauCeti.WeakParameterSymbol.quantizeSchwartzValue_frameChange`). The frequency order and the
anisotropy do not change. -/
def frameChange : WeakParameterSymbol n R V W d m →ₗ[ℂ] WeakParameterSymbol n R V' W' d m :=
  symbolMap (s := fun μ ↦ μ) (fun _ ↦ Symbol.frameChangeCLM hΦ hΨ hΨc)
    (fun _ _ h b ↦ by simp [Symbol.inclusion_frameChange]) fun _ ↦ le_rfl

@[simp]
theorem eval_frameChange (a : WeakParameterSymbol n R V W d m) (r : ℂ) :
    (frameChange hΦ hΨ hΨc a).eval r = (a.eval r).frameChange Φ Ψ hΦ hΨ hΨc :=
  (eval_symbolMap ..).trans (Symbol.frameChangeCLM_apply ..)

@[simp]
theorem coefficient_frameChange (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (frameChange hΦ hΨ hΨc a).coefficient p r =
      ((a.eval r).frameChange Φ Ψ hΦ hΨ hΨc).coefficient p := by
  rw [← eval_frameChange, coefficient_eval]

@[simp]
theorem toSymbol_frameChange (a : WeakParameterSymbol n R V W d m) {r : ℂ} (hr : r ∈ R) :
    (frameChange hΦ hΨ hΨc a).toSymbol hr = (a.toSymbol hr).frameChange Φ Ψ hΦ hΨ hΨc :=
  (toSymbol_symbolMap ..).trans (Symbol.frameChangeCLM_apply ..)

/-- The parameter derivatives of the frame change are the frame changes of the parameter
derivatives. -/
@[simp]
theorem iteratedDerivSymbol_frameChange (a : WeakParameterSymbol n R V W d m) (j : ℕ) {r : ℂ}
    (hr : r ∈ R) :
    (frameChange hΦ hΨ hΨc a).iteratedDerivSymbol j hr =
      (a.iteratedDerivSymbol j hr).frameChange Φ Ψ hΦ hΨ hΨc :=
  (iteratedDerivSymbol_symbolMap ..).trans <|
    (Symbol.inclusion_self _).trans (Symbol.frameChangeCLM_apply ..)

/-- The frame change commutes with the inclusions of orders and anisotropies. -/
@[simp]
theorem frameChange_inclusion (hm : m ≤ m') (hd : d ≤ d') (a : WeakParameterSymbol n R V W d m) :
    frameChange hΦ hΨ hΨc (inclusion hm hd a) = inclusion hm hd (frameChange hΦ hΨ hΨc a) :=
  WeakParameterSymbol.ext <| funext fun p ↦ funext fun r ↦ by
    simp [Symbol.inclusion_frameChange]

/-- The frame change of a parameter-independent symbol is the frame change of ordinary symbols. -/
@[simp]
theorem frameChange_ofSymbol (b : Symbol n V W m) :
    frameChange hΦ hΨ hΨc (ofSymbol b : WeakParameterSymbol n R V W d m) =
      ofSymbol (b.frameChange Φ Ψ hΦ hΨ hΨc) :=
  (symbolMap_ofSymbol ..).trans (congrArg _ (Symbol.frameChangeCLM_apply ..))

/-- **The frame change of an asymptotic sum** is the asymptotic sum of the frame changes. -/
theorem IsAsymptoticSum.frameChange {m : ℕ → ℝ} {b : WeakParameterSymbol n R V W d (m 0)}
    {a : ∀ k, WeakParameterSymbol n R V W d (m k)} (h : b.IsAsymptoticSum a) :
    (frameChange hΦ hΨ hΨc b).IsAsymptoticSum fun k ↦ frameChange hΦ hΨ hΨc (a k) :=
  h.symbolMap (s := fun μ ↦ μ) (fun _ ↦ Symbol.frameChangeCLM hΦ hΨ hΨc)
    (fun _ _ h b ↦ by simp [Symbol.inclusion_frameChange]) fun _ _ ↦ le_rfl

/-! ### The frame transformation formula -/

section Expansion

/-- **The terms of the frame change**: the weakly parameter-dependent symbol
`((-i)^k / k!) ∑_{|w| = k} Φ ∘ ∂_ξ^w a ∘ ∂_x^w Ψ` of frequency order `m - k`
(`TauCeti.WeakParameterSymbol.coefficient_frameChangeTerm_eq_sum`), whose value at the parameter
`r` is the term `TauCeti.Symbol.frameChangeTermCLM` for `a(r)`. -/
def frameChangeTerm (k : ℕ) :
    WeakParameterSymbol n R V W d m →ₗ[ℂ] WeakParameterSymbol n R V' W' d (m - k) :=
  symbolMap (s := fun μ ↦ μ - k) (fun _ ↦ Symbol.frameChangeTermCLM hΦ hΨ k)
    (fun _ _ h b ↦ funext fun p ↦ by
      simp only [Symbol.coefficient_frameChangeTermCLM,
        Symbol.coefficient_sharpTerm_congr (Symbol.coefficient_inclusion h b) rfl])
    fun j ↦ by linarith

@[simp]
theorem eval_frameChangeTerm (k : ℕ) (a : WeakParameterSymbol n R V W d m) (r : ℂ) :
    (frameChangeTerm hΦ hΨ k a).eval r = Symbol.frameChangeTermCLM hΦ hΨ k (a.eval r) :=
  eval_symbolMap ..

@[simp]
theorem coefficient_frameChangeTerm (k : ℕ) (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (frameChangeTerm hΦ hΨ k a).coefficient p r =
      (Φ p.1).comp (((a.eval r).sharpTerm (Symbol.ofSpatial Ψ hΨ) k).coefficient p) :=
  (coefficient_symbolMap ..).trans (Symbol.coefficient_frameChangeTermCLM ..)

@[simp]
theorem toSymbol_frameChangeTerm (k : ℕ) (a : WeakParameterSymbol n R V W d m) {r : ℂ}
    (hr : r ∈ R) :
    (frameChangeTerm hΦ hΨ k a).toSymbol hr = Symbol.frameChangeTermCLM hΦ hΨ k (a.toSymbol hr) :=
  toSymbol_symbolMap ..

/-- The parameter derivatives of the terms of the frame change are the terms for the parameter
derivatives. -/
@[simp]
theorem iteratedDerivSymbol_frameChangeTerm (k : ℕ) (a : WeakParameterSymbol n R V W d m) (j : ℕ)
    {r : ℂ} (hr : r ∈ R) :
    (frameChangeTerm hΦ hΨ k a).iteratedDerivSymbol j hr =
      Symbol.inclusion (le_of_eq (by ring))
        (Symbol.frameChangeTermCLM hΦ hΨ k (a.iteratedDerivSymbol j hr)) :=
  iteratedDerivSymbol_symbolMap ..

/-- The closed form of the terms of the frame change. -/
theorem coefficient_frameChangeTerm_eq_sum (k : ℕ) (a : WeakParameterSymbol n R V W d m)
    (x ξ : CoordinateSpace n) (r : ℂ) :
    (frameChangeTerm hΦ hΨ k a).coefficient (x, ξ) r = ((-Complex.I) ^ k / k.factorial : ℂ) •
      ∑ w : Fin k → Fin n, (Φ x).comp
        ((mixedDeriv [] (List.ofFn w) (a.eval r).coefficient x ξ).comp
          (coordinateDeriv (List.ofFn w) Ψ x)) := by
  rw [coefficient_frameChangeTerm, Symbol.coefficient_sharpTerm_ofSpatial,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_finsetSum]

/-- The leading term of the frame change is `Φ(x) a(x, ξ, r) Ψ(x)`, the transformation law of a
`Hom`-valued function on the cotangent bundle. -/
theorem coefficient_frameChangeTerm_zero (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (frameChangeTerm hΦ hΨ 0 a).coefficient p r =
      (Φ p.1).comp ((a.coefficient p r).comp (Ψ p.1)) := by
  simp

variable [CompleteSpace V]

/-- **The frame transformation formula**: the frame change of a weakly parameter-dependent symbol
`a` is an asymptotic sum of the terms `((-i)^k / k!) ∑_{|w| = k} Φ ∘ ∂_ξ^w a ∘ ∂_x^w Ψ` of
frequency orders `m - k`. The remainders are weakly parameter-dependent, so their estimates hold
uniformly in the parameter, and so do those of their parameter derivatives. -/
theorem isAsymptoticSum_frameChange (a : WeakParameterSymbol n R V W d m) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m - k)
      (inclusion (by simp) le_rfl (frameChange hΦ hΨ hΨc a)) fun k ↦ frameChangeTerm hΦ hΨ k a := by
  refine isAsymptoticSum_iff.2 fun N ↦ ?_
  have hΨs := (Symbol.hasCompactSpatialSupport_ofSpatial_iff hΨ).2 hΨc
  -- The remainder is `Φ` composed with the remainder of the expansion of `a # Ψ`.
  let c := symbolMap (d := d) (R := R) (m := m)
    (fun _ ↦ (Symbol.compLeftCLM (Symbol.ofSpatial Φ hΦ)).comp
      (Symbol.sharpRemainderRightCLM (Symbol.ofSpatial Ψ hΨ) hΨs N))
    (fun _ _ h b ↦ funext fun p ↦ by
      simp only [ContinuousLinearMap.comp_apply, Symbol.compLeftCLM_apply,
        Symbol.sharpRemainderRightCLM_apply, Symbol.coefficient_comp,
        Symbol.coefficient_sharpRemainder_congr hΨs hΨs (Symbol.coefficient_inclusion h b) rfl])
    (fun j ↦ by linarith) a
  refine ⟨inclusion (by simp) le_rfl c, funext fun p ↦ funext fun r ↦ ?_⟩
  simp [c, ContinuousLinearMap.comp_finsetSum]

/-- **The change of frame of an expansion.** If `a ∼ ∑ⱼ aⱼ` with `aⱼ` of order `m - j`, the change
of frame of `a` is an asymptotic sum of the diagonal sums of the terms of the changes of frame of
the `aⱼ`, of orders `m - l`. -/
theorem IsAsymptoticSum.frameChange_diagonalTerms {a : WeakParameterSymbol n R V W d m}
    {t : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}
    (h : IsAsymptoticSum (m := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl a) t) :
    IsAsymptoticSum (m := fun l : ℕ ↦ m - l)
      (inclusion (by simp) le_rfl (WeakParameterSymbol.frameChange hΦ hΨ hΨc a))
      (WeakParameterSymbol.diagonalTerms fun j k ↦ frameChangeTerm hΦ hΨ k (t j)) :=
  IsAsymptoticSum.diagonalTerms
    (by simpa only [frameChange_inclusion] using h.frameChange hΦ hΨ hΨc)
    fun j ↦ isAsymptoticSum_frameChange hΦ hΨ hΨc (t j)

end Expansion

/-! ### The quantization of a frame change -/

section Operator

variable [CompleteSpace V] [CompleteSpace V'] [CompleteSpace W']

/-- **The quantization of a frame change** is the operator in the new frames at each parameter:
`Op(b(r)) u = Φ · Op(a(r)) (Ψ u)` for the frame change `b` of `a`, and every Schwartz function `v`
equal to `Ψ u`. -/
theorem quantizeSchwartzValue_frameChange (a : WeakParameterSymbol n R V W d m) (r : ℂ)
    (u : 𝓢(CoordinateSpace n, V')) (v : 𝓢(CoordinateSpace n, V)) (hv : ∀ y, v y = Ψ y (u y))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue ((frameChange hΦ hΨ hΨc a).eval r).coefficient u x =
      Φ x (quantizeSchwartzValue (a.eval r).coefficient v x) := by
  rw [eval_frameChange, Symbol.quantizeSchwartzValue_frameChange hΦ hΨ hΨc u v hv]

/-- **Changes of frame compose.** Changing frames by `(Φ, Ψ)` and then by `(Φ', Ψ')` is the change
of frame by `(Φ' Φ, Ψ Ψ')`, at every parameter. -/
theorem frameChange_frameChange {V'' W'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℂ V'']
    [CompleteSpace V''] [NormedAddCommGroup W''] [NormedSpace ℂ W''] [CompleteSpace W'']
    {Φ' : CoordinateSpace n → W' →L[ℂ] W''} {Ψ' : CoordinateSpace n → V'' →L[ℂ] V'}
    (hΦ' : ContDiff ℝ ∞ Φ') (hΨ' : ContDiff ℝ ∞ Ψ') (hΨ'c : HasCompactSupport Ψ')
    (a : WeakParameterSymbol n R V W d m) :
    frameChange hΦ' hΨ' hΨ'c (frameChange hΦ hΨ hΨc a) =
      frameChange (Φ := fun x ↦ (Φ' x).comp (Φ x)) (Ψ := fun x ↦ (Ψ x).comp (Ψ' x))
        ((((ContinuousLinearMap.compL ℂ W W' W'').bilinearRestrictScalars ℝ ℝ
          ).isBoundedBilinearMap.contDiff (n := ∞)).comp (hΦ'.prodMk hΦ))
        ((((ContinuousLinearMap.compL ℂ V'' V' V).bilinearRestrictScalars ℝ ℝ
          ).isBoundedBilinearMap.contDiff (n := ∞)).comp (hΨ.prodMk hΨ'))
        (hΨ'c.mono fun y hy h ↦ hy (by simp [h])) a :=
  WeakParameterSymbol.ext <| funext fun p ↦ funext fun r ↦ by
    rw [coefficient_frameChange, eval_frameChange,
      Symbol.frameChange_frameChange hΦ hΨ hΨc hΦ' hΨ' hΨ'c]
    exact (coefficient_frameChange ..).symm

/-- **The transformation law of weakly parametric operators between sections of vector bundles.**
Let `b` be obtained from `a` by the change of coordinates `κ`, cut off by `φ` and `ψ`, followed by
the change of frames by `Φ` and `Ψ`. Then `b` is weakly parameter-dependent of the frequency order
and the anisotropy of `a`, and at each parameter `Op(b(r)) u = Φ φ · Op(a(r)) v ∘ κ`, where `v` is
`(ψ Ψ u) ∘ κ⁻¹` on the target of `κ` and `0` off it. -/
theorem quantizeSchwartzValue_frameChange_coordinateChange
    {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)}
    (hκ : ContDiffOn ℝ ∞ κ κ.source) (hκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
    (φ ψ : 𝓓(⟨κ.source, κ.open_source⟩, ℝ)) (a : WeakParameterSymbol n R V W d m) (r : ℂ)
    {u : 𝓢(CoordinateSpace n, V')} {v : 𝓢(CoordinateSpace n, V)}
    (hv : ∀ y ∈ κ.source, v (κ y) = ψ y • Ψ y (u y)) (hv0 : ∀ z ∉ κ.target, v z = 0)
    (x : CoordinateSpace n) :
    quantizeSchwartzValue
        ((frameChange hΦ hΨ hΨc (coordinateChange hκ hκ' φ ψ a)).eval r).coefficient u x =
      Φ x (φ x • quantizeSchwartzValue (a.eval r).coefficient v (κ x)) := by
  -- The product `Ψ u` as a Schwartz function.
  let w := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ V) (hΨc.hasTemperateGrowth hΨ) u
  have hw (y) : w y = Ψ y (u y) := by
    simp only [w, SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]
  rw [quantizeSchwartzValue_frameChange hΦ hΨ hΨc _ r u w hw,
    quantizeSchwartzValue_coordinateChange hκ hκ' φ ψ a r (u := w)
      (by simpa only [hw] using hv) hv0]

end Operator

end WeakParameterSymbol

end TauCeti
