/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BoundedApproximation

/-!
# Bounded adelic matrix representatives on the cyclotomic host

For the host `ℚ(√−d, ζ)` of cyclotomic level `q₁`, approximate finite adelic matrices by
matrices over the host with bounded entries at every complex embedding. In the definite
Hermitian genus count these representatives are applied to the inverse of an adelic basis
matrix; the integral error and the bound on conjugates serve separate purposes in the count.

The application is the choice of `X` in `New.Space.card_stdClasses_le`, in
`grh/src/New/UpperBound/Size/ClassCount.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Size/ClassCount.lean
-/

public section

open Complex IntermediateField IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.Parameters

/-- A matrix of finite adeles of the host can be represented modulo integral finite adeles by a
matrix over the host whose entries have house at most `φ(q₁ d) / 2`. This applies in particular to
the inverse matrix of an adelic frame, with a bound independent of the frame and its size. -/
theorem exists_matrix_sub_map_mem_integralAdeles (P : Parameters) (s : ℕ) {ι κ : Type*}
    (B : Matrix ι κ 𝔸ᶠ[P.hostField s]) :
    ∃ X : Matrix ι κ (P.hostField s),
      (∀ i j, (B - X.map (algebraMap (P.hostField s) 𝔸ᶠ[P.hostField s])) i j ∈
        integralAdeles (𝓞 (P.hostField s)) (P.hostField s)) ∧
      ∀ i j, house (X i j) ≤ ((P.q₁ s * P.d).totient : ℝ) / 2 := by
  have hn : 0 < P.q₁ s * P.d := Nat.mul_pos (P.q₁_pos s) P.prime_d.pos
  let : NeZero (P.q₁ s * P.d) := ⟨hn.ne'⟩
  let ζ := exp (2 * Real.pi * I / ((P.q₁ s * P.d : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (P.q₁ s * P.d) := isPrimitiveRoot_exp _ hn.ne'
  let : IsCyclotomicExtension {P.q₁ s * P.d} ℚ ℚ⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let e : P.hostField s →ₐ[ℚ] ℚ⟮ζ⟯ := inclusion (P.hostField_le_cyclotomic s hζ)
  choose x hx hbound using fun i j ↦
    (B i j).exists_sub_algebraMap_mem_integralAdeles_of_cyclotomic e (P.q₁ s * P.d)
  refine ⟨Matrix.of x, fun i j ↦ ?_, hbound⟩
  simpa only [Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply] using hx i j

end TauCeti.OneSidedBound.Parameters
