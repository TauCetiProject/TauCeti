/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Representations over a finite product of rings

Let `R` be a commutative ring that is a finite product of `R`-algebras `A i`, in the sense that
`R → ∀ i, A i` is bijective; for instance `R` itself a finite product of rings, or a ring split
along a complete family of orthogonal idempotents. Every `R`-module `V` then splits as
`∀ i, A i ⊗[R] V` (`TensorProduct.equivPiOfBijective`), and this splitting is compatible with any
representation on `V`. Two representations over `R` are therefore equivalent exactly when their
extensions of scalars to every factor `A i` are
(`Representation.nonempty_equiv_iff_forall_nonempty_equiv_baseChange`). This reduces statements
about families of representations over a finite product of rings to one factor at a time.

## Main results

* `Representation.nonempty_equiv_iff_forall_nonempty_equiv_baseChange`: over a finite product of
  rings, two representations are equivalent if and only if they are equivalent over every factor.
-/

public section

open TensorProduct

namespace Representation

variable {R G V W ι : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [Finite ι] {A : ι → Type*} [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)] {ρ : Representation R G V} {σ : Representation R G W}

/-- **Equivalence over a finite product of rings is checked factor by factor.** If
`R → ∀ i, A i` is bijective, two representations over `R` are equivalent if and only if their
extensions of scalars to every factor `A i` are equivalent. -/
theorem nonempty_equiv_iff_forall_nonempty_equiv_baseChange
    (hR : Function.Bijective (algebraMap R (∀ i, A i))) :
    Nonempty (ρ.Equiv σ) ↔ ∀ i, Nonempty ((baseChange (A i) ρ).Equiv (baseChange (A i) σ)) := by
  refine ⟨fun ⟨e⟩ i ↦ ⟨e.baseChange (A i)⟩, fun h ↦ ?_⟩
  let e i := (h i).some
  have hb : Function.Bijective fun (r : R) i ↦ r • (1 : A i) := by
    convert hR using 1
    ext r i
    simp [Algebra.smul_def]
  -- Split both modules as `∀ i, A i ⊗[R] _` and glue the equivalences factor by factor.
  let dV := equivPiOfBijective V (fun i ↦ (1 : A i)) hb
  let dW := equivPiOfBijective W (fun i ↦ (1 : A i)) hb
  have hdW (g : G) (w : W) (i : ι) : dW (σ g w) i = baseChange (A i) σ g (dW w i) := by
    simp [dW]
  refine ⟨.mk (dV ≪≫ₗ LinearEquiv.piCongrRight (fun i ↦ (e i).toLinearEquiv.restrictScalars R) ≪≫ₗ
    dW.symm) fun g ↦ LinearMap.ext fun v ↦ dW.injective <| funext fun i ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hdW]
  simpa [dV] using congr($((e i).isIntertwining' g) ((1 : A i) ⊗ₜ[R] v))

end Representation
