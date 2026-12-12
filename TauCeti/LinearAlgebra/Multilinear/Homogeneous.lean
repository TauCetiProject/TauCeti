/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.Graded.Insertion
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Multilinear maps vanishing on homogeneous inputs

A multilinear map in `n` inputs from a graded module, with values in the linear maps out of a
second graded module, vanishes as soon as it vanishes on homogeneous inputs: homogeneous elements
span (`MultilinearMap.ext_of_decomposition`). The inputs are given as a sequence `b : ℕ → A`
evaluated through `MultilinearMap.evalNat`, with degrees `deg : ℕ → ℤ`, as in the unsuspended
Stasheff equations of `A∞` modules and their morphisms.

## Main results

* `MultilinearMap.eq_zero_of_forall_evalNat_apply_eq_zero`: a multilinear map in graded inputs
  with values in linear maps out of a graded module vanishes if it vanishes on homogeneous inputs.
-/

public section

open TauCeti

namespace MultilinearMap

variable {R A M N : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N] {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜]

/-- **Homogeneous inputs suffice.** A multilinear map `Φ` in `n` inputs from the graded module `A`,
with values in the linear maps out of a graded module `M`, vanishes as soon as
`Φ (b 0, …, b (n - 1)) x` vanishes for every homogeneous `x` and all homogeneous
`b 0, …, b (n - 1)`. The inputs are given as a sequence `b`, with degrees `deg`. -/
theorem eq_zero_of_forall_evalNat_apply_eq_zero (G : InternalGrading R M ℤ) {n : ℕ}
    {Φ : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N)}
    (hΦ : ∀ {x : M} {e : ℤ}, x ∈ G.piece e → ∀ (deg : ℕ → ℤ) (b : ℕ → A),
      (∀ i < n, b i ∈ 𝒜 (deg i)) → evalNat Φ b x = 0) :
    Φ = 0 := by
  refine ext_of_decomposition (𝒜 := fun _ => 𝒜) fun a ha => ?_
  choose deg hdeg using ha
  refine DirectSum.decompose_lhom_ext G.piece fun e => LinearMap.ext fun x => ?_
  have hx := hΦ x.property (fun i => if hi : i < n then deg ⟨i, hi⟩ else 0)
    (fun i => if hi : i < n then a ⟨i, hi⟩ else 0) fun i hi => by simpa [hi] using hdeg ⟨i, hi⟩
  simpa [evalNat_def] using hx

end MultilinearMap
