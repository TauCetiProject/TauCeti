/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Algebra.Lie.Killing.Basic
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The Killing property under base change

`LieAlgebra.IsKilling R L` says that the Killing form of `L` is nonsingular. This file proves that
for a free Lie algebra over an integral domain the property descends along any base change
into a second integral domain, and that an injective base change loses nothing either:

```text
IsKilling A (A ⊗[R] L) → IsKilling R L,  and  IsKilling A (A ⊗[R] L) ↔ IsKilling R L.
```

Both halves are useful. The descent direction transports the Killing property *down* from a
large coefficient ring to a small one, which is what a construction over `ℚ` needs when the
available theorem is stated over an algebraically closed field; it asks nothing of the structure
map, so it also covers reduction `ℤ → 𝔽ₚ`. The ascent direction transports the property *up*,
which is what a base-changed Lie algebra needs before Mathlib's `IsKilling` machinery applies to
it, and there injectivity is genuinely needed.

The mathematical content is entirely in the Gram matrix. Mathlib's `LieModule.traceForm_baseChange`
already says that the Killing form of `A ⊗[R] L` is the base change of the Killing form of `L`, and
`LinearMap.BilinForm.nondegenerate_of_nondegenerate_baseChange` and
`LinearMap.BilinForm.nondegenerate_baseChange_iff` say how a base change of integral domains
reflects and preserves nondegeneracy of a bilinear form on a finite free module. What remains is to
read `IsKilling` as nondegeneracy of the Killing form in both directions, with
`TauCeti.isKilling_iff_killingForm_nondegenerate`, whose reverse direction Mathlib does not already
provide.

Nothing here needs the coefficients to be a field, and no characteristic hypothesis appears: the
counterexamples to `HasTrivialRadical → IsKilling` in positive characteristic concern the passage
between semisimplicity and the Killing property, not the base change of the Killing form itself.

## Main declarations

* `TauCeti.killingForm_baseChange`: the Killing form of `A ⊗[R] L` is the base change of the Killing
  form of `L`, for a free Lie algebra `L` over any commutative ring.
* `TauCeti.isKilling_of_isKilling_baseChange`: the Killing property descends along any base change
  of integral domains, in the form a consumer holding a theorem over a larger coefficient ring
  applies.
* `TauCeti.isKilling_baseChange_iff`: along an injective base change of integral domains the
  descent is an equivalence.

## Applications

`TauCeti.IsChevalleySystem` asks its ambient Lie algebra for `[LieAlgebra.IsKilling K L]`, and is
applied to the rational Lie algebra `TauCeti.DynkinType.lieAlgebra`. Mathlib's
`RootPairing.GeckConstruction.instHasTrivialRadical` carries an `[IsAlgClosed K]` hypothesis, so
`TauCeti.DynkinType.instIsKillingLieAlgebra` obtains the Killing property over
`AlgebraicClosure ℚ` and descends it to `ℚ` with `TauCeti.isKilling_of_isKilling_baseChange`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §5.1, for the Killing
  form and Cartan's criterion.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1--3*, Ch. I, §6, no. 1, for the behaviour of
  the Killing form under extension of scalars.
-/

public section

open TensorProduct

namespace TauCeti

open LieAlgebra LieModule

variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable [LieRing L] [LieAlgebra R L] [Module.Free R L]

/-- A free module with a finite base change to a nontrivial ring is finite: the base change carries
the base-changed basis. -/
private theorem finite_of_finite_baseChange [Nontrivial A] [Module.Finite A (A ⊗[R] L)] :
    Module.Finite R L := by
  have := Module.Finite.finite_basis ((Module.Free.chooseBasis R L).baseChange A)
  exact Module.Finite.of_basis (Module.Free.chooseBasis R L)

/-- **The Killing form commutes with base change**, for a free Lie algebra. -/
theorem killingForm_baseChange :
    killingForm A (A ⊗[R] L) = (killingForm R L).baseChange A := by
  by_cases hL : Module.Finite R L
  · -- `killingForm` is Mathlib's reducible abbreviation for the trace form of the adjoint
    -- representation. `rw [traceForm_baseChange]` matches up to instances only, so it does not
    -- identify the action of `A ⊗[R] L` on itself with the base change of the action of `L`.
    exact traceForm_baseChange R L L A
  -- If `L` is not finite, then both traces are zero by convention, unless `A` is trivial.
  rcases subsingleton_or_nontrivial A with _ | _
  · exact LinearMap.ext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hA : ¬ Module.Finite A (A ⊗[R] L) := fun _ ↦ hL (finite_of_finite_baseChange R A L)
  have h : killingForm R L = 0 := LinearMap.ext₂ fun x y ↦ by
    rw [killingForm_apply_apply, TauCeti.LinearMap.trace_eq_zero_of_not_finite hL]
    simp only [LinearMap.zero_apply]
  have h' : killingForm A (A ⊗[R] L) = 0 := LinearMap.ext₂ fun x y ↦ by
    rw [killingForm_apply_apply, TauCeti.LinearMap.trace_eq_zero_of_not_finite hA]
    simp only [LinearMap.zero_apply]
  rw [h, h', LinearMap.BilinForm.baseChange_zero]

variable [IsDomain A]

/-- A free Lie algebra with a Killing base change into an integral domain is finite: the base
change is finite over `A` by `TauCeti.finite_of_isKilling`. -/
private theorem finite_of_isKilling_baseChange [IsKilling A (A ⊗[R] L)] : Module.Finite R L :=
  have : Module.Finite A (A ⊗[R] L) := finite_of_isKilling
  finite_of_finite_baseChange R A L

/-- **Descent of the Killing property.** A free Lie algebra over an integral domain is
Killing as soon as some base change of it into an integral domain is; the structure map is
unrestricted, so this covers reduction of an integral form as well as extension of scalars. -/
theorem isKilling_of_isKilling_baseChange [IsDomain R] [IsKilling A (A ⊗[R] L)] :
    IsKilling R L := by
  have := finite_of_isKilling_baseChange R A L
  rw [isKilling_iff_killingForm_nondegenerate]
  apply (killingForm R L).nondegenerate_of_nondegenerate_baseChange A (Module.Free.chooseBasis R L)
  rw [← killingForm_baseChange, ← isKilling_iff_killingForm_nondegenerate]
  infer_instance

/-- **The Killing property under an injective base change.** For a free Lie algebra over an
integral domain, and an injective structure map into a second integral domain, the base change is
Killing exactly when the original is. -/
@[simp]
theorem isKilling_baseChange_iff [FaithfulSMul R A] :
    IsKilling A (A ⊗[R] L) ↔ IsKilling R L := by
  have : IsDomain R :=
    Function.Injective.isDomain (algebraMap R A) (FaithfulSMul.algebraMap_injective R A)
  refine ⟨fun _ ↦ isKilling_of_isKilling_baseChange R A L, fun hR ↦ ?_⟩
  have := finite_of_isKilling (R := R) (L := L)
  rw [isKilling_iff_killingForm_nondegenerate, killingForm_baseChange]
  exact ((killingForm R L).nondegenerate_baseChange_iff (Module.Free.chooseBasis R L)).2
    ((isKilling_iff_killingForm_nondegenerate R L).1 hR)

/-! The intended application is a field extension, where every hypothesis above is automatic. -/

example (k K M : Type*) [Field k] [Field K] [Algebra k K] [LieRing M] [LieAlgebra k M]
    [FiniteDimensional k M] [IsKilling K (K ⊗[k] M)] : IsKilling k M :=
  isKilling_of_isKilling_baseChange k K M

end TauCeti
