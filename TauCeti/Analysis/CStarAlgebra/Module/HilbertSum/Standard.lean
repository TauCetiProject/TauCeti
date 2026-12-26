/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.Complemented
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.HilbertSum
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.Self

/-!
# The standard Hilbert module of a C⋆-algebra

The *standard module* `H_A = ℓ²(ℕ, A)` of a C⋆-algebra `A` is the Hilbert direct sum
`TauCeti.standardModule A` of countably many copies of the right self-module of `A`: the sequences
`a : ℕ → A` for which `∑ n, star (a n) * a n` converges in the norm of `A`, with
`⟨a, b⟩_A = ∑' n, star (a n) * b n` (`TauCeti.standardModule.unop_inner`). It is the module that
absorbs every countably generated Hilbert module in Kasparov's stabilization theorem,
`TauCeti.Analysis.CStarAlgebra.Module.Stabilization`.

A countable Hilbert direct sum of countably generated modules is countably generated
(`CStarModule.IsCountablyGenerated.hilbertSum`). Consequently `H_A` is countably generated exactly
when `A` is σ-unital, that is, has a strictly positive element
(`TauCeti.standardModule.isCountablyGenerated_iff`). For a C⋆-algebra that is not σ-unital, such as
`K(H)` for a nonseparable Hilbert space `H` (by
`TauCeti.AdjointableMap.not_exists_isStrictlyPositive_compactOperatorIdeal_of_not_separableSpace`),
the standard module is not countably generated.

The standard module absorbs `A^n` explicitly, through the shift
`((a₁, …, aₙ), (b₀, b₁, …)) ↦ (a₁, …, aₙ, b₀, b₁, …)`, a unitary `A^n ⊕ H_A ≅ H_A`
(`TauCeti.standardModule.shiftUnitary`).

## Main declarations

* `TauCeti.standardModule`: the standard module `H_A`.
* `TauCeti.standardModule.isCountablyGenerated_iff`: `H_A` is countably generated if and only if
  `A` is σ-unital.
* `TauCeti.standardModule.isCountablyGenerated_of_isOrthogonallyComplemented`: over a σ-unital `A`,
  every orthogonally complemented submodule of `H_A` is countably generated.
* `TauCeti.standardModule.shiftUnitary`: the shift `A^n ⊕ H_A ≅ H_A`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 5.
-/

public section

open MulOpposite TauCeti WithCStarModule
open scoped WithCStarModule

namespace TauCeti

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The **standard module** `H_A = ℓ²(ℕ, A)` of a C⋆-algebra `A`: the Hilbert direct sum of
countably many copies of the right self-module of `A`. Its elements are the sequences `a` for which
`∑ n, star (a n) * a n` converges in norm (`TauCeti.mem_standardModule_iff`), not those with
`∑ n, ‖a n‖ ^ 2 < ∞`. -/
noncomputable abbrev standardModule : Submodule ℂ (HilbertSumCarrier fun _ : ℕ ↦ A) :=
  hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ A

variable {A}

/-- A sequence `a` lies in the standard module exactly when `∑ n, star (a n) * a n` converges in
norm. -/
theorem mem_standardModule_iff {a : HilbertSumCarrier fun _ : ℕ ↦ A} :
    a ∈ standardModule A ↔
      Summable fun n ↦ star ((a : ℕ → A) n) * (a : ℕ → A) n := by
  rw [mem_hilbertSum_iff, ← summable_unop]
  simp

namespace standardModule

/-- For an element `a` of the standard module the series `∑ n, star (a n) * a n` converges. -/
theorem summable_star_mul_self (a : standardModule A) : Summable fun n ↦ star (a n) * a n :=
  mem_standardModule_iff.mp a.property

/-- The inner product of the standard module is `⟨a, b⟩_A = ∑' n, star (a n) * b n`. -/
theorem unop_inner (a b : standardModule A) :
    unop (inner Aᵐᵒᵖ a b) = ∑' n, star (a n) * b n := by
  rw [hilbertSum.inner_def, ← tsum_unop]
  simp

/-- The standard module `H_A` is countably generated if and only if `A` is σ-unital, that is, has a
strictly positive element. -/
theorem isCountablyGenerated_iff :
    CStarModule.IsCountablyGenerated Aᵐᵒᵖ (standardModule A) ↔
      ∃ a : A, CStarAlgebra.IsStrictlyPositive a := by
  rw [← CStarModule.isCountablyGenerated_self_iff]
  -- `A` embeds isometrically into `H_A` as the summand `0`.
  exact ⟨.of_adjoint_comp_self_eq_id
    (hilbertSum.adjoint_single_comp_single (A := Aᵐᵒᵖ) (E := fun _ : ℕ ↦ A) 0),
    fun h ↦ .hilbertSum fun _ ↦ h⟩

/-- Over a σ-unital C⋆-algebra `A`, every orthogonally complemented submodule of the standard module
`H_A` is countably generated. -/
theorem isCountablyGenerated_of_isOrthogonallyComplemented
    (hA : ∃ a : A, CStarAlgebra.IsStrictlyPositive a)
    {F : CStarSubmodule Aᵐᵒᵖ (standardModule A)} (hF : F.IsOrthogonallyComplemented) :
    CStarModule.IsCountablyGenerated Aᵐᵒᵖ F :=
  (isCountablyGenerated_iff.mpr hA).of_isOrthogonallyComplemented hF

/-! ### The shift -/

/-- The sequence `(a₁, …, aₙ, b₀, b₁, …)`. -/
private def shiftSeq {A : Type*} (n : ℕ) (a : Fin n → A) (b : ℕ → A) (k : ℕ) : A :=
  if h : k < n then a ⟨k, h⟩ else b (k - n)

private theorem shiftSeq_add {A : Type*} (n : ℕ) (a : Fin n → A) (b : ℕ → A) (k : ℕ) :
    shiftSeq n a b (k + n) = b k := by
  simp [shiftSeq]

private theorem shiftSeq_fin {A : Type*} (n : ℕ) (a : Fin n → A) (b : ℕ → A) (k : Fin n) :
    shiftSeq n a b k = a k := by
  simp [shiftSeq]

private theorem shiftSeq_mem (n : ℕ) (a : Fin n → A) (b : standardModule A) :
    (shiftSeq n a b : HilbertSumCarrier fun _ : ℕ ↦ A) ∈ standardModule A := by
  refine mem_standardModule_iff.mpr ((summable_nat_add_iff n).mp ?_)
  simpa only [shiftSeq_add] using summable_star_mul_self b

variable (A) in
/-- The underlying map `((a₁, …, aₙ), (b₀, b₁, …)) ↦ (a₁, …, aₙ, b₀, b₁, …)` of the shift. -/
private noncomputable def shift (n : ℕ)
    (z : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) × standardModule A)) : standardModule A :=
  ⟨shiftSeq n (equiv Aᵐᵒᵖ (Fin n → A) (equiv Aᵐᵒᵖ _ z).1) (equiv Aᵐᵒᵖ _ z).2, shiftSeq_mem n _ _⟩

/-- The shift is onto: `c` is the shift of its first `n` coordinates and of the rest of it. -/
private theorem shift_surjective (n : ℕ) : Function.Surjective (shift A n) := fun c ↦ by
  have hc : (fun k ↦ c (k + n) : HilbertSumCarrier fun _ : ℕ ↦ A) ∈ standardModule A :=
    mem_standardModule_iff.mpr <| (summable_nat_add_iff n).mpr (summable_star_mul_self c)
  refine ⟨(equiv Aᵐᵒᵖ _).symm ((equiv Aᵐᵒᵖ (Fin n → A)).symm fun k ↦ c k, ⟨_, hc⟩), ?_⟩
  ext k
  by_cases hk : k < n
  · simp [shift, shiftSeq, hk]
  · simp [shift, shiftSeq, hk, Nat.sub_add_cancel (not_lt.mp hk)]

/-- The shift preserves inner products: the inner product of two shifts splits into the sum over
the first `n` coordinates, which is the inner product in `A^n`, and the rest, which is the inner
product in `H_A`. -/
private theorem inner_shift (n : ℕ)
    (z w : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) × standardModule A)) :
    inner Aᵐᵒᵖ (shift A n z) (shift A n w) = inner Aᵐᵒᵖ z w := by
  calc inner Aᵐᵒᵖ (shift A n z) (shift A n w)
      = ∑ k ∈ Finset.range n, inner Aᵐᵒᵖ (shift A n z k) (shift A n w k) +
          ∑' k, inner Aᵐᵒᵖ (shift A n z (k + n)) (shift A n w (k + n)) := by
        rw [hilbertSum.inner_def, (hilbertSum.summable_inner _ _).sum_add_tsum_nat_add n]
    _ = inner Aᵐᵒᵖ z.1 w.1 + inner Aᵐᵒᵖ z.2 w.2 := by
        rw [pi_inner, hilbertSum.inner_def, Finset.sum_range]
        simp [shift, shiftSeq_add, shiftSeq_fin]
    _ = inner Aᵐᵒᵖ z w := (prod_inner z w).symm

variable (A) in
/-- The shift `((a₁, …, aₙ), (b₀, b₁, …)) ↦ (a₁, …, aₙ, b₀, b₁, …)`, a module unitary
`A^n ⊕ H_A ≅ H_A`. -/
noncomputable def shiftUnitary (n : ℕ) :
    CStarModuleUnitary Aᵐᵒᵖ C⋆ᵐᵒᵈ(Aᵐᵒᵖ, C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) × standardModule A)
      (standardModule A) :=
  .ofSurjective (shift A n) (shift_surjective n) (inner_shift n)

/-- The coordinates of the shift: the first `n` are those of the vector of `A^n`, and the others are
those of the sequence, `n` places back. -/
theorem shiftUnitary_apply (n : ℕ)
    (z : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) × standardModule A)) (k : ℕ) :
    shiftUnitary A n z k = if h : k < n then z.1 ⟨k, h⟩ else z.2 (k - n) := by
  simp only [shiftUnitary, shift, CStarModuleUnitary.ofSurjective_apply, hilbertSum.mk_apply,
    shiftSeq, equiv_pi_apply, equiv_fst, equiv_snd]

/-- The first `n` coordinates of the shift are those of the vector of `A^n`. -/
@[simp]
theorem shiftUnitary_apply_fin (n : ℕ)
    (z : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) × standardModule A)) (k : Fin n) :
    shiftUnitary A n z k = z.1 k := by
  simp [shiftUnitary_apply]

/-- From the coordinate `n` on, the shift is the given sequence. -/
@[simp]
theorem shiftUnitary_apply_add (n : ℕ)
    (z : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, C⋆ᵐᵒᵈ(Aᵐᵒᵖ, Fin n → A) × standardModule A)) (k : ℕ) :
    shiftUnitary A n z (k + n) = z.2 k := by
  simp [shiftUnitary_apply]

/-- The inverse of the shift reads the vector of `A^n` off the first `n` coordinates. -/
@[simp]
theorem shiftUnitary_symm_apply_fst (n : ℕ) (c : standardModule A) (k : Fin n) :
    ((shiftUnitary A n).symm c).1 k = c k := by
  conv_rhs => rw [← (shiftUnitary A n).apply_symm_apply c]
  rw [shiftUnitary_apply_fin]

/-- The inverse of the shift reads the sequence off the coordinates from `n` on. -/
@[simp]
theorem shiftUnitary_symm_apply_snd (n : ℕ) (c : standardModule A) (k : ℕ) :
    ((shiftUnitary A n).symm c).2 k = c (k + n) := by
  conv_rhs => rw [← (shiftUnitary A n).apply_symm_apply c]
  rw [shiftUnitary_apply_add]

end standardModule

end TauCeti
