/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.SkewHermitian

/-!
# Trace forms over the split quadratic algebra `F × F`

Let `F` be a commutative ring and `E = F × F` the split quadratic algebra, with the involution
`σ (a, b) = (b, a)` exchanging the factors. Its trace is `Tr (a, b) = a + b`
(`Algebra.trace_prod_apply`). For a signed hermitian space `(V, h)` over `E`, the trace form
`Tr ∘ h` (`TauCeti.SignedHermitianSpace.traceForm`) is an `F`-bilinear form on the underlying
`F`-module of `V`:

* it is nondegenerate for either sign
  (`TauCeti.SignedHermitianSpace.nondegenerate_traceForm_trace_split`), because `Tr ∘ σ = Tr` and
  the trace pairing `((a, b), (c, d)) ↦ a c + b d` of `E` is nondegenerate;
* it is alternating for a skew-hermitian `h`
  (`TauCeti.SignedHermitianSpace.isAlt_traceForm_trace_split`), because the elements negated by
  `σ` are the `(a, -a)`, of trace zero. In characteristic two, where skew-hermitian means
  hermitian, this is stronger than skew-symmetry.

These are the split cases of the field statements
`TauCeti.SignedHermitianSpace.nondegenerate_traceForm_trace` and
`TauCeti.SignedHermitianSpace.isAlt_traceForm_trace`. In particular the unitary group of a
skew-hermitian space over `F × F` lies in the symplectic group of its trace form
(`TauCeti.SignedHermitianSpace.restrictScalars_mem_isometryGroup_traceForm`).
-/

public section

namespace TauCeti.SignedHermitianSpace

variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module (F × F) V] [Module F V]
  [IsScalarTower F (F × F) V] {σ : F × F →+* F × F} {ε : ℤˣ}

/-- The involution `(a, b) ↦ (b, a)` of `F × F` fixes the image `(a, a)` of `F`. -/
theorem map_algebraMap_of_swap (hσ : ∀ x, σ x = (x.2, x.1)) (a : F) :
    σ (algebraMap F (F × F) a) = algebraMap F (F × F) a := by
  simp [hσ]

/-- Over `F × F` the trace form is `(x, y) ↦ (h x y).1 + (h x y).2`. -/
theorem traceForm_trace_split_apply (H : SignedHermitianSpace (F × F) V σ ε)
    (hσ : ∀ x, σ x = (x.2, x.1)) (x y : V) :
    H.traceForm (Algebra.trace F (F × F)) (map_algebraMap_of_swap hσ) x y =
      (H.form x y).1 + (H.form x y).2 := by
  simp

/-- **The trace form over `F × F` is nondegenerate.** For the involution `(a, b) ↦ (b, a)` of
`F × F`, the trace form `Tr ∘ h` of a signed hermitian space of either sign is nondegenerate. -/
theorem nondegenerate_traceForm_trace_split (H : SignedHermitianSpace (F × F) V σ ε)
    (hσ : ∀ x, σ x = (x.2, x.1)) :
    (H.traceForm (Algebra.trace F (F × F)) (map_algebraMap_of_swap hσ)).Nondegenerate :=
  H.nondegenerate_traceForm _ _ (fun b ↦ by simp [hσ, add_comm]) fun b hb ↦ by
    have h₁ := hb (1, 0)
    have h₂ := hb (0, 1)
    simp only [Algebra.trace_prod_apply, Algebra.trace_self_apply, Prod.fst_mul, Prod.snd_mul,
      one_mul, zero_mul, add_zero, zero_add] at h₁ h₂
    exact Prod.ext h₁ h₂

/-- **The trace form of a skew-hermitian space over `F × F` is alternating.** For the involution
`(a, b) ↦ (b, a)` of `F × F`, the trace form `Tr ∘ w` of a skew-hermitian space vanishes on the
diagonal. -/
theorem isAlt_traceForm_trace_split (H : SignedHermitianSpace (F × F) V σ (-1))
    (hσ : ∀ x, σ x = (x.2, x.1)) :
    (H.traceForm (Algebra.trace F (F × F)) (map_algebraMap_of_swap hσ)).IsAlt :=
  H.isAlt_traceForm _ _ fun b hb ↦ by
    have h₁ := congrArg Prod.fst hb
    simp only [hσ, Prod.fst_neg] at h₁
    simp [h₁]

end TauCeti.SignedHermitianSpace

end
