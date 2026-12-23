/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.IdeleCharacter
import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter.Hilbert
/-! # The quadratic idele class character of `K(√b)`

Let `L = K(θ)` be quadratic with `θ ∉ K` and `θ² = b ∈ Kˣ`, so `b` is nonsquare in `K`.
At each place the norm sign is the Hilbert symbol with the local image of `b` second.
Their product identifies the idele class sign on ideles with `ideleHilbertCharacter b`. -/
public section
open IsDedekindDomain NumberField
namespace TauCeti.ClassFieldTheory
open TauCeti.NumberField.QuadraticForm
variable {K : Type} {L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] {θ : L} {b : Kˣ}
  (hθ : θ ∉ Set.range (algebraMap K L)) (hθ2 : θ ^ 2 = algebraMap K L (b : K))
include hθ hθ2
/-- For quadratic `L = K(θ)` with `θ ∉ K` and `θ² = b ∈ Kˣ`, the sign at a finite place
is the Hilbert symbol of `x` and the image of `b` there. -/
theorem finiteNormCharacter_eq_hilbertSymbol (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finiteNormCharacter K L v x = hilbertSymbol x (v.unitAtFinitePlace b) := by
  rw [finiteNormCharacter_def]
  have : Algebra.Etale K L :=
    algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, inferInstance⟩
  exact normCharacter_baseChange_eq_hilbertSymbol hθ hθ2
    (index_normGroup_dvd_two_of_etale_of_finrank_eq_two _ _
      (Algebra.IsQuadraticExtension.finrank_eq_two _ _)) x _ (v.unitAtFinitePlace_apply b)
omit [NumberField K] in
/-- For quadratic `L = K(θ)` with `θ ∉ K` and `θ² = b ∈ Kˣ`, the sign at infinity
is the Hilbert symbol of `x` and the image of `b` in the completion. -/
theorem infiniteNormCharacter_eq_hilbertSymbol (w : InfinitePlace K) (x : w.Completionˣ) :
    infiniteNormCharacter K L w x =
      hilbertSymbol x (Units.map (algebraMap K w.Completion).toMonoidHom b) := by
  rw [infiniteNormCharacter_def]
  exact normCharacter_baseChange_eq_hilbertSymbol hθ hθ2
    (index_normGroup_completion_baseChange_dvd_two K L w) x _ (by simp)
/-- For quadratic `L = K(θ)` with `θ ∉ K` and `θ² = b ∈ Kˣ`, the idele class sign
on ideles is the product of Hilbert symbols with the local images of `b` second. -/
theorem quadraticIdeleClassCharacter_eq_ideleHilbertCharacter
    (x : IdeleGroup (𝓞 K) K) :
    quadraticIdeleClassCharacter K L x = ideleHilbertCharacter b x := by
  rw [quadraticIdeleClassCharacter_eq_finprod_mul_prod, ideleHilbertCharacter_apply, mul_comm]
  simp only [finiteNormCharacter_eq_hilbertSymbol hθ hθ2,
    infiniteNormCharacter_eq_hilbertSymbol hθ hθ2]
end TauCeti.ClassFieldTheory
