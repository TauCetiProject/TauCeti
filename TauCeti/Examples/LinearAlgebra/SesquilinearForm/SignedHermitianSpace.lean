/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.TraceForm
import TauCeti.Algebra.Ring.Prod
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.LinearFirst
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Coordinates
import Mathlib.Algebra.Star.Rat
import Mathlib.Basic.Complex.Basic

/-!
# Regression examples: signed hermitian spaces

These examples exercise `TauCeti.SignedHermitianSpace` over `starRingEnd`:

* the zero rational space carries a signed hermitian structure of either sign;
* on the complex line, `conj x * y` is hermitian with value `1` at `(i, i)`, and `conj x * i * y`
  is skew-hermitian;
* no one-dimensional rational space is skew-hermitian, since its form would vanish;
* on the complex hermitian line the adjoint of multiplication by `i` is multiplication by `-i`,
  so the adjoint is conjugate-linear rather than linear.

They also exercise the comparison with the linear-first convention `h(x, y) = k(y, x)` of
`TauCeti.SignedHermitianSpace.flipEquiv`:

* on the complex hermitian line `k(x, y) = conj x * y` the linear-first form takes the value `i`
  at `(i, 1)` and `-i` at `(1, i)`, whereas `k` itself takes the value `-i` at `(i, 1)`;
* the zero form on the zero rational space is a nondegenerate linear-first hermitian form, and
  the comparison carries it to a signed hermitian space with zero form;
* for the linear-first form of the complex hermitian line, the adjoint of multiplication by
  `2 + i` is multiplication by `2 - i`, neither the identity nor the inverse `(2 - i) / 5`;
* on the split hermitian line `k(x, y) = swap x * y` over `ℚ × ℚ`, the vectors `v = (1, 0)` and
  `w = (0, 1)` have `k(v, w) = (0, 1)` and `h(v, w) = (1, 0)`;
* on a split space over `F × F` in dual coordinates `(x, ℓ)`, the linear-first form is
  `h((x, ℓ), (y, m)) = (m x, ℓ y)`, and its isometry group is the general linear group of the
  first idempotent summand.

Finally they exercise trace forms of skew-hermitian spaces over the split algebras `𝔽₂ × 𝔽₂` and
`𝔽₃ × 𝔽₃`, with the involution `(a, b) ↦ (b, a)` (`RingEquiv.prodComm`):

* over `E = 𝔽₂ × 𝔽₂`, the form `w(x, y) = σ x * y` on `W = E` is skew-hermitian, as `-1 = 1`; for
  `x = (a, b)` and `y = (c, d)` its trace form is `Tr w(x, y) = b c + a d`, the hyperbolic plane
  over `𝔽₂`, with `Tr w(x, x) = 2 a b = 0`: alternating and nondegenerate;
* the nondegenerate skew-hermitian forms of rank one, `⟨c⟩` with `σ c = -c` and `c` a unit, are
  `⟨(1, 1)⟩` over `𝔽₂ × 𝔽₂` and `⟨(1, 2)⟩`, `⟨(2, 1)⟩` over `𝔽₃ × 𝔽₃`; their trace forms are
  alternating and nondegenerate, as `TauCeti.SignedHermitianSpace.isAlt_traceForm_trace_split`
  and `TauCeti.SignedHermitianSpace.nondegenerate_traceForm_trace_split` show for every
  skew-hermitian space over a split algebra.
-/

open TauCeti SignedHermitianSpace

-- The zero-dimensional rational space admits both signs: its empty pairing is perfect.
example (ε : ℤˣ) : Nonempty (SignedHermitianSpace ℚ (Fin 0 → ℚ) (starRingEnd ℚ) ε) :=
  ⟨{ form := 0
     form_swap := by simp
     separatingLeft := fun _ _ => Subsingleton.elim _ _ }⟩

-- On the complex line, `conj x * y` is hermitian and takes the value `1` at `(i, i)`.
example :
    (line (ε := 1) (1 : ℂ) (by simp) (one_mem _)).form Complex.I Complex.I = 1 := by
  simp

-- The form `conj x * i * y` on the complex line is skew-hermitian, with value `i` at `(1, 1)`.
example :
    (line (ε := -1) Complex.I (by simp) (mem_nonZeroDivisors_of_ne_zero Complex.I_ne_zero)).form
      1 1 = Complex.I := by
  simp

-- A one-dimensional rational skew-hermitian space cannot be perfect: its form vanishes.
example : IsEmpty (SignedHermitianSpace ℚ ℚ (starRingEnd ℚ) (-1)) := ⟨fun h => by
  have h11 : h.form 1 1 = 0 := by
    have := h.form_swap 1 1
    simp only [Units.neg_smul, one_smul, starRingEnd_apply, star_trivial] at this
    linarith
  refine one_ne_zero (h.separatingLeft 1 fun y => ?_)
  rw [← mul_one y, ← smul_eq_mul, map_smul, h11, smul_zero]⟩

-- The adjoint of multiplication by `i` on the complex hermitian line is multiplication by `-i`.
example :
    signedHermitianAdjoint (line (ε := 1) (1 : ℂ) (by simp) (one_mem _))
      (Complex.I • LinearMap.id) = (-Complex.I) • LinearMap.id := by
  rw [map_smulₛₗ, signedHermitianAdjoint_id, starRingEnd_apply, Complex.star_def,
    Complex.conj_I]

/-! ### The linear-first convention -/

-- On the complex hermitian line the linear-first form takes the value `i` at `(i, 1)`.
example : (flipEquiv ℂ ℂ (starRingEnd ℂ) 1 (line (ε := 1) (1 : ℂ) (by simp) (one_mem _)) :
    ℂ →ₗ[ℂ] ℂ →ₛₗ[starRingEnd ℂ] ℂ) Complex.I 1 = Complex.I := by
  simp

-- On the complex hermitian line the linear-first form takes the value `-i` at `(1, i)`.
example : (flipEquiv ℂ ℂ (starRingEnd ℂ) 1 (line (ε := 1) (1 : ℂ) (by simp) (one_mem _)) :
    ℂ →ₗ[ℂ] ℂ →ₛₗ[starRingEnd ℂ] ℂ) 1 Complex.I = -Complex.I := by
  simp

-- The comparison carries the zero linear-first form of the zero space to the zero form.
example : ((flipEquiv ℚ (Fin 0 → ℚ) (starRingEnd ℚ) 1).symm
    ⟨0, by simp, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩).form = 0 := by
  ext x
  exact (Subsingleton.elim x 0).symm ▸ by simp

-- For the linear-first form of the complex hermitian line, the adjoint of multiplication by
-- `2 + i` is multiplication by `2 - i`.
example :
    LinearMap.IsAdjointPair (line (ε := 1) (1 : ℂ) (by simp) (one_mem _)).form.flip
      (line (ε := 1) (1 : ℂ) (by simp) (one_mem _)).form.flip
      ⇑((2 + Complex.I) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      ⇑((2 - Complex.I) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
  refine (signedHermitianAdjoint_eq_iff_isAdjointPair_flip _).1 ?_
  rw [map_smulₛₗ, signedHermitianAdjoint_id]
  simp [map_ofNat, sub_eq_add_neg]

-- On the split hermitian line over `ℚ × ℚ`, with `v = (1, 0)` and `w = (0, 1)`, the signed
-- hermitian form gives `k(v, w) = (0, 1)` and the linear-first form gives `h(v, w) = (1, 0)`.
example : ∃ H : SignedHermitianSpace (ℚ × ℚ) (ℚ × ℚ)
      ((RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ) : ℚ × ℚ →+* ℚ × ℚ) 1,
    H.form (1, 0) (0, 1) = (0, 1) ∧ H.form.flip (1, 0) (0, 1) = (1, 0) := by
  obtain ⟨k, hk⟩ : ∃ k : ℚ × ℚ →ₛₗ[((RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ) : ℚ × ℚ →+* ℚ × ℚ)]
      ℚ × ℚ →ₗ[ℚ × ℚ] ℚ × ℚ, ∀ x y, k x y = x.swap * y :=
    ⟨LinearMap.mk₂'ₛₗ _ _ (fun x y ↦ x.swap * y) (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ by simp [mul_left_comm]), fun _ _ ↦ rfl⟩
  refine ⟨⟨k, fun x y ↦ ?_, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · ext <;> simp [hk, mul_comm]
  · simpa [hk, Prod.swap_eq_iff_eq_swap] using hx 1
  all_goals simp [hk]

section Split

variable {F V : Type*} [Field F] [AddCommGroup V] [Module (F × F) V] [Module F V]
  [IsScalarTower F (F × F) V] [Module.Finite F V]
  (H : SignedHermitianSpace (F × F) V ((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F) 1)

-- In dual coordinates `(x, ℓ)` the linear-first form is `h((x, ℓ), (y, m)) = (m x, ℓ y)`.
example (v w : V) :
    H.form.flip v w = ((H.splitCoordinates w).2 (H.splitCoordinates v).1,
      (H.splitCoordinates v).2 (H.splitCoordinates w).1) := by
  simpa using H.form_eq_splitCoordinates w v

-- The isometry group of the linear-first form is the general linear group of the first summand.
noncomputable example : H.form.flip.isometryGroup ≃* (splitFst F V ≃ₗ[F] splitFst F V) :=
  (MulEquiv.subgroupCongr (LinearMap.isometryGroup_flip H.form)).trans H.splitIsometryGroupEquiv

end Split

/-! ### Trace forms over split algebras -/

public section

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
