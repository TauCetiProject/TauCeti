/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis

/-!
# The cotangent map of a formally unramified morphism is surjective

For a formally unramified morphism `f : X ⟶ Y` over `Spec R`, the cotangent map
`cotangentMap R f : f^* Ω_{Y/R} ⟶ Ω_{X/R}` is an epimorphism of `𝒪_X`-modules: its cokernel is
the sheaf of relative differentials of `X` over `Y`, whose sections over an affine open `U` of
`X` lying over an affine open `V` of `Y` are `Ω[Γ(X, U)⁄Γ(Y, V)] = 0`, and these affine opens
form a basis of `X`. No finiteness hypothesis on `f` is needed.

## Main results

* `TauCeti.AlgebraicGeometry.epi_cotangentMap_of_formallyUnramified`: for `f` formally
  unramified, `cotangentMap R f` is an epimorphism.

## References

* The Stacks Project, Tag 00UM (a ring map is formally unramified when its module of Kähler
  differentials vanishes; this is the definition used by Mathlib).
* The Stacks Project, Tag 01UX (the exact sequence
  `f^* Ω_{Y/S} ⟶ Ω_{X/S} ⟶ Ω_{X/Y} ⟶ 0` of a morphism `f : X ⟶ Y` over `S`).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [FormallyUnramified f]

/-- **The cotangent map of a formally unramified morphism is surjective**: for a formally
unramified morphism `f : X ⟶ Y` over `Spec R`, `cotangentMap R f : f^* Ω_{Y/R} ⟶ Ω_{X/R}` is an
epimorphism of `𝒪_X`-modules. -/
theorem epi_cotangentMap_of_formallyUnramified : Epi (cotangentMap R f) := by
  refine Abelian.epi_of_cokernel_π_eq_zero _ ?_
  -- Two morphisms into the cokernel agree on the basis of affine opens `U` of `X` lying over an
  -- affine open `V` of `Y`, where the sections of the cokernel are `Ω[Γ(X, U)⁄Γ(Y, V)] = 0`.
  refine SheafOfModules.hom_ext_of_isBasis f.isBasis_range_affineOpens_le_preimage
    fun ⟨⟨U, V⟩, hUV⟩ _ ↦ ?_
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
  have : Algebra.FormallyUnramified Γ(Y, V) Γ(X, U) :=
    RingHom.formallyUnramified_algebraMap.mp
      (HasRingHomProperty.appLE @FormallyUnramified f ‹_› V U hUV)
  -- `hom_ext_of_isBasis` compares the maps `φ.val.app (op U)`, whose target
  -- `M.val.presheaf.obj (op U)` is the type `Γ(M, U)` by definition.
  exact (cotangentCokernelSectionsEquiv R f V U hUV).symm.subsingleton.elim _ _

end AlgebraicGeometry

end TauCeti
