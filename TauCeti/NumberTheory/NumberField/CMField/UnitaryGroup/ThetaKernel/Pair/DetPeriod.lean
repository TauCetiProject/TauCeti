/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic
public import
  TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Determinant
-- Non-public: `Matrix.kronecker_mulVec_uncurry` reads the Kronecker action on matrices.
import TauCeti.LinearAlgebra.Matrix.Vec
-- Non-public: `χ ∘ det` is a sum of point indicators.
import TauCeti.Algebra.BigOperators.Pi

/-!
# Determinant kernels and their periods

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, `s` a sign vector on a finite index set
`n`, `α` an automorphic character of `U(1)`, `θ` a linear form on the space of data of the pair
`(s, s)`, `𝔪` a conjugation-free modulus and `c : InfinitePlace E → ℕ`. Write `R = Ô ⧸ 𝔪 Ô` for
the residues modulo `𝔪` and `K₀` for the integral points of the finite adelic unitary group `G_f`.
For a function `Ψ` of `n × n` matrices over `R`, the **determinant kernel** `K^det_Ψ` on `G_f`
(`TauCeti.WeilData.detKernel`) is the kernel modulo `𝔪` of the pair, with both characters `α`,
the datum `Ψ` and the polynomial `∏_τ det(x_τ)^{c(τ)}`, at the point `(1, h)`. It is complex linear
in `Ψ`, and for `k ∈ K₀` with reduction `[k]` modulo `𝔪`,
`K^det_Ψ(h k) = α(det k) · K^det_{Ψ([k]⁻¹ ·)}(h)`.

Let `χ` be a multiplicative character of `R` with `α(det k) = χ(det [k])` for `k ∈ K₀`. Then
`K^det_{χ∘det}` is right invariant under `K₀`, and its class sum over `Γ \ G_f / K₀`, `Γ` the
rational points of a space `V` with an adelic frame, is the **period** `P(𝔪)`
(`TauCeti.WeilData.detPeriod`), defined only for such compatible `χ`. If moreover all the signs
are one sign, `θ` is invariant under the rational vectors of `Hom(V, V)` and `α` has weight `−c`,
then `K^det_Ψ` is left invariant under `Γ`, so the period is the sum of `K^det_{χ∘det}` over any
representatives of `Γ \ G_f / K₀`, each weighted by the inverse order of its stabiliser in `Γ`.

Since `χ ∘ det` is the sum over `y ∈ GL_n(R)` of `χ(det y)` times the indicator of `y`, and
translation by a lift `t(y) ∈ K₀` of `y` moves the indicator of `1` to `χ(det y)` times that of
`y`, `K^det_{χ∘det}(g) = ∑_{y ∈ GL_n(R)} K^det_{1[x = 1]}(g · t(y))`; so, under the
hypotheses of the left invariance, `P(𝔪)` is the class sum of `g ↦ ∑_y K^det_{1[x = 1]}(g · t(y))`
computed at any representatives of `Γ \ G_f / K₀`.

## Main definitions

* `TauCeti.WeilData.detKernel`: the determinant kernel `Ψ ↦ K^det_Ψ`, a complex linear map.
* `TauCeti.WeilData.detPeriod`: the period `P(𝔪)`.

## Main results

* `TauCeti.WeilData.detKernel_mul_right`, `TauCeti.WeilData.detKernel_single_mul_right`: right
  translation by `K₀`, and its effect on the indicator of a point.
* `TauCeti.WeilData.detKernel_mulChar_det_mul_right`: for `χ` with `α(det k) = χ(det [k])` on
  `K₀`, `K^det_{χ∘det}` is right invariant under `K₀`.
* `TauCeti.WeilData.detKernel_mulChar_det_eq_finsum`: for such `χ` and `t` a right inverse of the
  reduction, `K^det_{χ∘det}(g) = ∑_{y ∈ GL_n(R)} K^det_{1[x = 1]}(g · t(y))`.
* `TauCeti.WeilData.detKernel_mul_left_of_mem_finiteRationalPoints`: if all the signs are one
  sign, `θ` is invariant under the rational vectors of `Hom(V, V)` and `α` has weight `−c`, then
  `K^det_Ψ` is left invariant under `Γ_V`.
* `TauCeti.WeilData.detPeriod_eq_finsum`: under these hypotheses, for `χ` with
  `α(det k) = χ(det [k])` on `K₀`, the period is the sum over any representatives of the double
  cosets.
* `TauCeti.WeilData.detPeriod_eq_finsum_finsum`: under the same hypotheses, and for `t` a right
  inverse of the reduction, the period is the class sum of `g ↦ ∑_y K^det_{1[x = 1]}(g · t(y))`,
  computed at any representatives of the double cosets.

## Attribution

Adapted from `New.Rows.detKernel`, `New.Rows.detPeriod`, `New.Rows.detPeriod_eq_stdClassSum_sum`
and `New.Rows.stdLevel_le_rightStabilizer_detKernel` in
`src/New/OneLift/HeckeValues/PeriodAtOne.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the spaces are the standard definite
spaces, `χ` is made of the tame part of `α` and the lift of `y` is a fixed choice; here the signs,
the linear form and the space of the rational points are parameters, `χ` is any character with
`α(det k) = χ(det [k])` on `K₀`, and the lift is any right inverse of the reduction.

The period is adapted from the theta elements of Bertolini and Darmon, in the adelic form of Chida
and Hsieh: the period of the theta kernel of two definite spaces of the same rank whose datum is a
character of the determinant.

## References

* M. Bertolini and H. Darmon, *Heegner points on Mumford–Tate curves*, Invent. Math. 126 (1996),
  413–456.
* M. Chida and M.-L. Hsieh, *Special values of anticyclotomic L-functions for modular forms*,
  J. reine angew. Math. 741 (2018), 87–131.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker

namespace TauCeti

open ReproducingModel adelicUnitaryGroup

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (α : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (θ : W.spaceOfData (pairSigns s s) →L[ℂ] ℂ)
  [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree) (c : InfinitePlace E → ℕ)

/-- The **determinant kernel** `K^det_Ψ(h)`: the kernel modulo `𝔪` of the pair `(s, s)`, with
both characters `α`, the datum `Ψ` read on `n × n` matrices over `Ô ⧸ 𝔪 Ô` and the polynomial
`∏_τ det(x_τ)^{c(τ)}`, at the point `(1, h)` for `h` in the finite adelic unitary group. It is
complex linear in `Ψ`. -/
def detKernel :
    (Matrix n n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) →ₗ[ℂ]
      finiteAdelicUnitaryGroup E n → ℂ where
  toFun Ψ h := W.modKernel α α h₄ h₇ θ h𝔪 (fun r ↦ Ψ (Matrix.of fun i j ↦ r (i, j)))
    (∏ w, variableMinor w id id ^ c w) (1, ofFinite E s h)
  map_add' Ψ Ψ' := funext fun _ ↦ W.modKernel_add_left α α h₄ h₇ θ h𝔪
    (fun r ↦ Ψ (Matrix.of fun i j ↦ r (i, j))) _ (fun r ↦ Ψ' (Matrix.of fun i j ↦ r (i, j))) _
  map_smul' z Ψ := funext fun _ ↦ W.modKernel_smul_left α α h₄ h₇ θ h𝔪
    (fun r ↦ Ψ (Matrix.of fun i j ↦ r (i, j))) _ z _

/-- The determinant kernel is the kernel modulo `𝔪` at `(1, h)`, by definition. -/
theorem detKernel_apply
    (Ψ : Matrix n n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (h : finiteAdelicUnitaryGroup E n) :
    W.detKernel α h₄ h₇ θ h𝔪 c Ψ h =
      W.modKernel α α h₄ h₇ θ h𝔪 (fun r ↦ Ψ (Matrix.of fun i j ↦ r (i, j)))
        (∏ w, variableMinor w id id ^ c w) (1, ofFinite E s h) :=
  (rfl)

/-- A scalar multiple of the determinant kernel is the kernel of the scaled datum. -/
theorem mul_detKernel_apply (z : ℂ)
    (Ψ : Matrix n n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (h : finiteAdelicUnitaryGroup E n) :
    z * W.detKernel α h₄ h₇ θ h𝔪 c Ψ h = W.detKernel α h₄ h₇ θ h𝔪 c (z • Ψ) h := by
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- **Right translation of the determinant kernel by `K₀`**: for `k ∈ K₀` with reduction `[k]`
modulo `𝔪`, `K^det_Ψ(h k) = α(det k) · K^det_{Ψ([k]⁻¹ ·)}(h)`. -/
theorem detKernel_mul_right
    (Ψ : Matrix n n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (h : finiteAdelicUnitaryGroup E n) (k : integralAdelicUnitaryGroup E n) :
    W.detKernel α h₄ h₇ θ h𝔪 c Ψ (h * k) =
      (α.val (det E s (ofFinite E s k)) : ℂ) *
        W.detKernel α h₄ h₇ θ h𝔪 c
          (fun x ↦ Ψ (((integralAdelicUnitaryReduction E n 𝔪.finitePart k)⁻¹ : GL n _) * x)) h := by
  have hp : ((1 : adelicUnitaryGroup E s), ofFinite E s (h * k)) =
      (1, ofFinite E s h) * (1, ofFinite E s k) := by
    rw [map_mul, Prod.mk_mul_mk, one_mul]
  -- The Kronecker matrix `A ⊗ 1` acts on the entries of a matrix as left multiplication by `A`.
  have hkron (A : Matrix n n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
      (r : n × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) :
      (Matrix.of fun i j ↦ ((A ⊗ₖ (1 : Matrix n n _)) *ᵥ r) (i, j)) =
        A * Matrix.of fun i j ↦ r (i, j) := by
    have h := kronecker_mulVec_uncurry A (Function.curry r) (1 : Matrix n n _)
    rw [Function.uncurry_curry, transpose_one, Matrix.mul_one] at h
    ext i j
    rw [Matrix.of_apply, h]
    -- `Function.uncurry M (i, j)` is `M i j`, and `Function.curry r` is the matrix
    -- `Matrix.of fun i j ↦ r (i, j)`.
    rfl
  rw [detKernel_apply, hp, W.modKernel_mul_ofFinite_right α α h₄ h₇ h𝔪 θ k.property,
    modKernel_smul_left, detKernel_apply]
  simp only [hkron]

variable {W α h₄ h₇ θ h𝔪 c} in
/-- **The determinant kernel of a character of the determinant is right invariant under `K₀`.**
If `χ` is a multiplicative character of `Ô ⧸ 𝔪 Ô` with `α(det k) = χ(det [k])` for `k ∈ K₀`, then
`K^det_{χ∘det}(h k) = K^det_{χ∘det}(h)` for `k ∈ K₀`. -/
@[simp]
theorem detKernel_mulChar_det_mul_right
    {χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ}
    (hα : ∀ k : integralAdelicUnitaryGroup E n,
      (α.val (finiteAdelicUnitaryGroup.detNormOneIdele E (k : finiteAdelicUnitaryGroup E n)) : ℂ) =
        χ (integralAdelicUnitaryReduction E n 𝔪.finitePart k : Matrix n n _).det)
    (h : finiteAdelicUnitaryGroup E n) (k : integralAdelicUnitaryGroup E n) :
    W.detKernel α h₄ h₇ θ h𝔪 c (fun x ↦ χ x.det) (h * k) =
      W.detKernel α h₄ h₇ θ h𝔪 c (fun x ↦ χ x.det) h := by
  set A := integralAdelicUnitaryReduction E n 𝔪.finitePart k
  rw [detKernel_mul_right, det_ofFinite, hα k, mul_detKernel_apply]
  refine congrArg (fun Ψ ↦ W.detKernel α h₄ h₇ θ h𝔪 c Ψ h) (funext fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← map_mul, ← det_mul, Units.mul_inv_cancel_left]

/-- **Right translation of a point indicator by `K₀`**: for `k ∈ K₀` with reduction `[k]` modulo
`𝔪`, `K^det_{1[x = A]}(h k) = α(det k) · K^det_{1[x = [k] A]}(h)`. -/
theorem detKernel_single_mul_right
    [DecidableEq (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (A : Matrix n n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
    (h : finiteAdelicUnitaryGroup E n) (k : integralAdelicUnitaryGroup E n) :
    W.detKernel α h₄ h₇ θ h𝔪 c (Pi.single A 1) (h * k) =
      (α.val (det E s (ofFinite E s k)) : ℂ) *
        W.detKernel α h₄ h₇ θ h𝔪 c
          (Pi.single ((integralAdelicUnitaryReduction E n 𝔪.finitePart k : GL n _) * A) 1) h := by
  rw [detKernel_mul_right]
  refine congrArg (fun Ψ ↦ _ * W.detKernel α h₄ h₇ θ h𝔪 c Ψ h) (funext fun x ↦ ?_)
  simp only [Pi.single_apply, Units.inv_mul_eq_iff_eq_mul]

variable {W α h₄ h₇ θ h𝔪 c} in
/-- **A character of the determinant as a sum of translates of the unit indicator.** If `χ` is a
multiplicative character of `Ô ⧸ 𝔪 Ô` with `α(det k) = χ(det [k])` for `k ∈ K₀`, and `t` is a
right inverse of the reduction `K₀ → GL_n(Ô ⧸ 𝔪 Ô)`, then
`K^det_{χ∘det}(g) = ∑_{y ∈ GL_n(Ô ⧸ 𝔪 Ô)} K^det_{1[x = 1]}(g · t(y))`. -/
theorem detKernel_mulChar_det_eq_finsum
    [DecidableEq (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    {χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ}
    (hα : ∀ k : integralAdelicUnitaryGroup E n, (α.val (det E s (ofFinite E s k)) : ℂ) =
      χ (integralAdelicUnitaryReduction E n 𝔪.finitePart k : Matrix n n _).det)
    {t : GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) →
      integralAdelicUnitaryGroup E n}
    (ht : Function.RightInverse t (integralAdelicUnitaryReduction E n 𝔪.finitePart))
    (g : finiteAdelicUnitaryGroup E n) :
    W.detKernel α h₄ h₇ θ h𝔪 c (fun x ↦ χ x.det) g =
      ∑ᶠ y, W.detKernel α h₄ h₇ θ h𝔪 c (Pi.single 1 1) (g * t y) := by
  have : Finite (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) :=
    finite_quotient_completedIdeal E 𝔪.finitePart_ne_bot
  let _ : Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, eq_sum_units_smul_single_of_support_subset
    (fun x : Matrix n n _ ↦ χ x.det)
    fun x hx ↦ (isUnit_iff_isUnit_det x).2 (by_contra fun h ↦ hx (χ.map_nonunit h)), map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [detKernel_single_mul_right, ht y, mul_one, hα, ht y, mul_detKernel_apply]

variable {W α h₄ h₇ θ h𝔪 c} in
/-- **Left invariance of the determinant kernel under `Γ_{V,f}`**: if all the signs are one sign,
`θ` is invariant under the rational vectors of `Hom(V, V)` and `α` has weight `−c`, then
`K^det_Ψ(γ h) = K^det_Ψ(h)` for `γ` in the finite rational points `Γ_{V,f}` of `V`. -/
theorem detKernel_mul_left_of_mem_finiteRationalPoints {V : FramedHermitianSpace E s}
    (hθ : IsLatticeInvariant (V.hom V).rationalVectors θ) {e : InfinitePlace E → ℤ}
    (hαe : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (α.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (he : ∀ w, e w = -c w) {ε : ℤˣ} (hs : ∀ i, s i = ε)
    (Ψ : Matrix n n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    {γ : finiteAdelicUnitaryGroup E n} (hγ : γ ∈ V.finiteRationalPoints)
    (h : finiteAdelicUnitaryGroup E n) :
    W.detKernel α h₄ h₇ θ h𝔪 c Ψ (γ * h) = W.detKernel α h₄ h₇ θ h𝔪 c Ψ h := by
  rw [V.finiteRationalPoints_eq_map] at hγ
  obtain ⟨γ, hγ, rfl⟩ := hγ
  have key := W.modKernel_prod_variableMinor_ofFinite_finitePart_mul_of_eq_neg
    (h₄ := h₄) (h₇ := h₇) h𝔪 hθ hαe hαe hs hs (fun r ↦ Ψ (Matrix.of fun i j ↦ r (i, j))) he he
    V.rationalPoints.one_mem hγ 1 h
  simp only [map_one, one_mul] at key
  rw [detKernel_apply, detKernel_apply, key]

variable (V : FramedHermitianSpace E s)

/-- The **period** `P(𝔪)` of the determinant kernel: for a multiplicative character `χ` of
`Ô ⧸ 𝔪 Ô` with `α(det k) = χ(det [k])` for `k ∈ K₀`, the class sum of `K^det_{χ∘det}` over
`Γ_V \ G_f / K₀`, `Γ_V` the finite rational points of `V` and `K₀` the integral points of the
finite adelic unitary group. The compatibility of `χ` makes `K^det_{χ∘det}` right invariant under
`K₀` (`TauCeti.WeilData.detKernel_mulChar_det_mul_right`). Under the hypotheses of
`TauCeti.WeilData.detKernel_mul_left_of_mem_finiteRationalPoints` the kernel is also left
invariant under `Γ_V`, and the period does not depend on the representatives of the double cosets
(`TauCeti.WeilData.detPeriod_eq_finsum`). -/
def detPeriod (χ : {χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ //
    ∀ k : integralAdelicUnitaryGroup E n, (α.val (det E s (ofFinite E s k)) : ℂ) =
      χ (integralAdelicUnitaryReduction E n 𝔪.finitePart k : Matrix n n _).det}) : ℂ :=
  doubleCosetClassSum V.finiteRationalPoints (integralAdelicUnitaryGroup E n)
    (W.detKernel α h₄ h₇ θ h𝔪 c fun x ↦ χ.val x.det)

/-- The period is the class sum of `K^det_{χ∘det}`, by definition. -/
theorem detPeriod_def
    (χ : {χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ //
      ∀ k : integralAdelicUnitaryGroup E n, (α.val (det E s (ofFinite E s k)) : ℂ) =
        χ (integralAdelicUnitaryReduction E n 𝔪.finitePart k : Matrix n n _).det}) :
    W.detPeriod α h₄ h₇ θ h𝔪 c V χ =
      doubleCosetClassSum V.finiteRationalPoints (integralAdelicUnitaryGroup E n)
        (W.detKernel α h₄ h₇ θ h𝔪 c fun x ↦ χ.val x.det) :=
  (rfl)

variable {W α h₄ h₇ θ h𝔪 c V} in
/-- **The period as a sum over any representatives.** Let `χ` satisfy `α(det k) = χ(det [k])` for
`k ∈ K₀`. If all the signs are one sign, `θ` is invariant under the rational vectors of
`Hom(V, V)` and `α` has weight `−c`, then for any choice of representatives `r(q)` of the double
cosets `q ∈ Γ_V \ G_f / K₀`,
`P(𝔪) = ∑_q |Γ_V ∩ r(q) K₀ r(q)⁻¹|⁻¹ · K^det_{χ∘det}(r(q))`. -/
theorem detPeriod_eq_finsum
    {χ : {χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ //
      ∀ k : integralAdelicUnitaryGroup E n, (α.val (det E s (ofFinite E s k)) : ℂ) =
        χ (integralAdelicUnitaryReduction E n 𝔪.finitePart k : Matrix n n _).det}}
    (hθ : IsLatticeInvariant (V.hom V).rationalVectors θ) {e : InfinitePlace E → ℤ}
    (hαe : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (α.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (he : ∀ w, e w = -c w) {ε : ℤˣ} (hs : ∀ i, s i = ε)
    (r : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E n))
      (integralAdelicUnitaryGroup E n) → finiteAdelicUnitaryGroup E n)
    (hr : ∀ q, DoubleCoset.mk V.finiteRationalPoints (integralAdelicUnitaryGroup E n) (r q) = q) :
    W.detPeriod α h₄ h₇ θ h𝔪 c V χ =
      ∑ᶠ q, (Nat.card (mackeySubgroup (r q) (integralAdelicUnitaryGroup E n)
          V.finiteRationalPoints) : ℚ)⁻¹ • W.detKernel α h₄ h₇ θ h𝔪 c (fun x ↦ χ.val x.det) (r q) :=
  doubleCosetClassSum_eq_finsum
    (fun _ hγ ↦ detKernel_mul_left_of_mem_finiteRationalPoints hθ hαe he hs _ hγ)
    (fun k hk g ↦ detKernel_mulChar_det_mul_right
      (fun k ↦ det_ofFinite (s := s) (k : finiteAdelicUnitaryGroup E n) ▸ χ.property k) g ⟨k, hk⟩)
    r hr

variable {W α h₄ h₇ θ h𝔪 c V} in
/-- **The period as a class sum of sums over `GL_n`**, at any representatives. Let `χ` satisfy
`α(det k) = χ(det [k])` for `k ∈ K₀`, let `t` be a right inverse of the reduction
`K₀ → GL_n(Ô ⧸ 𝔪 Ô)`, and suppose all the signs are one sign, `θ` is invariant under the rational
vectors of `Hom(V, V)` and `α` has weight `−c`. Then for any choice of representatives `r(q)` of
the double cosets `q ∈ Γ_V \ G_f / K₀`, `P(𝔪)` is the class sum of
`g ↦ ∑_{y ∈ GL_n(Ô ⧸ 𝔪 Ô)} K^det_{1[x = 1]}(g · t(y))` computed at these representatives:
`P(𝔪) = ∑_q |Γ_V ∩ r(q) K₀ r(q)⁻¹|⁻¹ · ∑_y K^det_{1[x = 1]}(r(q) · t(y))`. -/
theorem detPeriod_eq_finsum_finsum
    [DecidableEq (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    {χ : {χ : MulChar (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) ℂ //
      ∀ k : integralAdelicUnitaryGroup E n, (α.val (det E s (ofFinite E s k)) : ℂ) =
        χ (integralAdelicUnitaryReduction E n 𝔪.finitePart k : Matrix n n _).det}}
    {t : GL n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) →
      integralAdelicUnitaryGroup E n}
    (ht : Function.RightInverse t (integralAdelicUnitaryReduction E n 𝔪.finitePart))
    (hθ : IsLatticeInvariant (V.hom V).rationalVectors θ) {e : InfinitePlace E → ℤ}
    (hαe : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (α.val u : ℂ) = Φ.normOneWeightCharacter e u)
    (he : ∀ w, e w = -c w) {ε : ℤˣ} (hs : ∀ i, s i = ε)
    (r : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E n))
      (integralAdelicUnitaryGroup E n) → finiteAdelicUnitaryGroup E n)
    (hr : ∀ q, DoubleCoset.mk V.finiteRationalPoints (integralAdelicUnitaryGroup E n) (r q) = q) :
    W.detPeriod α h₄ h₇ θ h𝔪 c V χ =
      ∑ᶠ q, (Nat.card (mackeySubgroup (r q) (integralAdelicUnitaryGroup E n)
          V.finiteRationalPoints) : ℚ)⁻¹ •
        ∑ᶠ y, W.detKernel α h₄ h₇ θ h𝔪 c (Pi.single 1 1) (r q * t y) := by
  rw [detPeriod_eq_finsum hθ hαe he hs r hr]
  exact finsum_congr fun q ↦ congrArg _ (detKernel_mulChar_det_eq_finsum χ.property ht (r q))

end WeilData

end TauCeti
