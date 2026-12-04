/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.TraceForm

/-!
# Regression examples: skew-hermitian trace forms over split algebras

Trace forms of skew-hermitian spaces over the split algebras `𝔽₂ × 𝔽₂` and `𝔽₃ × 𝔽₃`, with
the involution `(a, b) ↦ (b, a)` (`RingEquiv.prodComm`):

* over `E = 𝔽₂ × 𝔽₂`, the form `w(x, y) = σ x * y` on `W = E` is skew-hermitian, as `-1 = 1`; for
  `x = (a, b)` and `y = (c, d)` its trace form is `Tr w(x, y) = b c + a d`, the hyperbolic plane
  over `𝔽₂`, with `Tr w(x, x) = 2 a b = 0`: alternating and nondegenerate;
* the nondegenerate skew-hermitian forms of rank one, `⟨c⟩` with `σ c = -c` and `c` a unit, are
  `⟨(1, 1)⟩` over `𝔽₂ × 𝔽₂` and `⟨(1, 2)⟩`, `⟨(2, 1)⟩` over `𝔽₃ × 𝔽₃`; their trace forms are
  alternating and nondegenerate, as `TauCeti.SignedHermitianSpace.isAlt_traceForm_trace_split`
  and `TauCeti.SignedHermitianSpace.nondegenerate_traceForm_trace_split` show for every
  skew-hermitian space over a split algebra.
-/

public section

open TauCeti SignedHermitianSpace


namespace TauCeti.Examples.SplitTraceForm

/-- The involution `(a, b) ↦ (b, a)` is its own inverse. -/
local instance instRingHomInvPairProdComm (F : Type*) [CommRing F] :
    RingHomInvPair ((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F)
      ((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F) :=
  RingHomInvPair.of_forall_eq_swap fun _ ↦ rfl

/-- The skew-hermitian line `⟨c⟩` over `F × F`, with form `w(x, y) = σ (x 0) * c * y 0`, for `c`
with `σ c = c.swap = -c` and `c` a unit. -/
noncomputable abbrev skewLine {F : Type*} [CommRing F] (c : F × F) (hc : c.swap = -c)
    (hu : IsUnit c) : SignedHermitianSpace (F × F) (Fin 1 → F × F)
      ((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F) (-1) :=
  diagonal _ (-1) ![c] (fun i ↦ by fin_cases i; simpa using hc)
    (fun i ↦ by fin_cases i; exact hu.mem_nonZeroDivisors)

/-- Over `𝔽₂ × 𝔽₂`, the form `w(x, y) = σ x * y` is skew-hermitian: `σ 1 = 1 = -1`. -/
noncomputable abbrev twoLine : SignedHermitianSpace (ZMod 2 × ZMod 2) (Fin 1 → ZMod 2 × ZMod 2)
    ((RingEquiv.prodComm : ZMod 2 × ZMod 2 ≃+* _) : ZMod 2 × ZMod 2 →+* ZMod 2 × ZMod 2) (-1) :=
  skewLine 1 (by decide) isUnit_one

/-- The trace form of `w(x, y) = σ x * y` over `𝔽₂ × 𝔽₂` is `b c + a d` for `x = (a, b)` and
`y = (c, d)`: the hyperbolic plane over `𝔽₂`. -/
theorem traceForm_twoLine (x y : Fin 1 → ZMod 2 × ZMod 2) :
    twoLine.traceForm (Algebra.trace (ZMod 2) (ZMod 2 × ZMod 2))
        (RingHom.map_algebraMap_of_forall_eq_swap fun _ ↦ rfl) x y =
      (x 0).2 * (y 0).1 + (x 0).1 * (y 0).2 := by
  simp

-- `Tr w(x, x) = 2 a b = 0`: the trace form is alternating, not merely symmetric.
example (x : Fin 1 → ZMod 2 × ZMod 2) :
    twoLine.traceForm (Algebra.trace (ZMod 2) (ZMod 2 × ZMod 2))
      (RingHom.map_algebraMap_of_forall_eq_swap fun _ ↦ rfl) x x = 0 :=
  isAlt_traceForm_trace_split twoLine (fun _ ↦ rfl) x

-- The trace form of `w(x, y) = σ x * y` over `𝔽₂ × 𝔽₂` is nondegenerate.
example : (twoLine.traceForm (Algebra.trace (ZMod 2) (ZMod 2 × ZMod 2))
    (RingHom.map_algebraMap_of_forall_eq_swap fun _ ↦ rfl)).Nondegenerate :=
  nondegenerate_traceForm_trace_split twoLine fun _ ↦ rfl

-- Over `𝔽₂ × 𝔽₂` the only rank-one skew-hermitian form is `⟨(1, 1)⟩`.
example (c : ZMod 2 × ZMod 2) : c.swap = -c ∧ IsUnit c ↔ c = (1, 1) := by
  rw [isUnit_iff_exists_inv]
  revert c
  decide

-- Over `𝔽₃ × 𝔽₃` the rank-one skew-hermitian forms are `⟨(1, 2)⟩` and `⟨(2, 1)⟩`.
example (c : ZMod 3 × ZMod 3) : c.swap = -c ∧ IsUnit c ↔ c = (1, 2) ∨ c = (2, 1) := by
  rw [isUnit_iff_exists_inv]
  revert c
  decide

/-- The skew-hermitian line `⟨(1, 2)⟩` over `𝔽₃ × 𝔽₃`. -/
noncomputable abbrev threeLine : SignedHermitianSpace (ZMod 3 × ZMod 3) (Fin 1 → ZMod 3 × ZMod 3)
    ((RingEquiv.prodComm : ZMod 3 × ZMod 3 ≃+* _) : ZMod 3 × ZMod 3 →+* ZMod 3 × ZMod 3) (-1) :=
  skewLine (1, 2) (by decide) (isUnit_iff_exists_inv.2 ⟨(1, 2), by decide⟩)

-- The trace form of `⟨(1, 2)⟩` over `𝔽₃ × 𝔽₃` is alternating and nondegenerate.
example :
    (threeLine.traceForm (Algebra.trace (ZMod 3) (ZMod 3 × ZMod 3))
      (RingHom.map_algebraMap_of_forall_eq_swap fun _ ↦ rfl)).IsAlt ∧
    (threeLine.traceForm (Algebra.trace (ZMod 3) (ZMod 3 × ZMod 3))
      (RingHom.map_algebraMap_of_forall_eq_swap fun _ ↦ rfl)).Nondegenerate :=
  ⟨isAlt_traceForm_trace_split _ fun _ ↦ rfl, nondegenerate_traceForm_trace_split _ fun _ ↦ rfl⟩

end TauCeti.Examples.SplitTraceForm

end
