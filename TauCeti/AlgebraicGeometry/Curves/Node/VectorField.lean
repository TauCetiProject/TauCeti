/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.VectorField
public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Conductor
import TauCeti.RingTheory.Derivation.Conductor

/-!
# Vector fields on a nodal curve

Let `X` be a nodal curve over a field `K`, `Σ` its singular subscheme and
`ν : X^ν = Bl_Σ X ⟶ X` its normalization. Let `D` be a vector field on `X`, that is, a
`K`-derivation of `𝒪_X`.

* `D` extends to the normalization: there is a vector field `D'` on `X^ν` with
  `D' (ν^♯ a) = ν^♯ (D a)` (`exists_vectorField_blowup_singularLocus`). The extension is
  `Scheme.IdealSheafData.blowupVectorField`; it exists because `ν` is unramified.
* `D` vanishes at the nodes: every `D a` lies in the ideal of `Σ`
  (`VectorField.app_mem_singularLocus_ideal`). In particular `D` maps the ideal of the nodes
  into itself.

For the second statement: the ideal of `Σ` is the conductor of `ν`, and a derivation that extends
to an algebra maps its conductor into itself; as `Σ` is unramified over `K`, a derivation mapping
its ideal into itself has all its values in it.

Both statements hold in every characteristic and over every field `K`, also at nodes that are
not split. Neither holds for a cusp in small characteristic: on `y² = x³` in characteristic `2`
the vector field `∂/∂y` does not vanish at the cusp and does not extend to the normalization.

## References

* The Stacks Project, Tag 0E68 (the derivations of the structure sheaf of a
  nodal curve over an algebraically closed field are the derivations of its normalization fixing
  the points over the nodes; the proof there is by a computation in the local ring of a node).
* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ.
  Math. IHÉS 36 (1969), §1 (a stable curve has no nonzero vector field).
-/

public section

open CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

attribute [local instance] algebraOfOver

/-- **A vector field on a nodal curve vanishes at the nodes.** Let `X` be a nodal curve over a
field `K` and `D` a vector field on `X`. For every function `a` on an affine open `U` of `X`,
the function `D a` lies in the ideal of the singular subscheme of `X`. There is no hypothesis on
the characteristic of `K`. -/
theorem VectorField.app_mem_singularLocus_ideal
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (D : X.VectorField K)
    (U : X.affineOpens) (a : Γ(X, U)) :
    letI := hnodal.syntomic
    D.app U a ∈ (X.singularLocus K).ideal U := by
  let := hnodal.syntomic
  let := X.isFinite_blowupToBase_singularLocus hnodal
  let := X.singularLocusBlowupOver K
  have := X.isOver_blowupToBase_singularLocus (K := K)
  have := X.epi_cotangentMap_blowupToBase_singularLocus hnodal
  let := ((X.singularLocus K).blowupToBase.app U).hom.toAlgebra
  have hunr := X.formallyUnramified_quotient_singularLocus_ideal hnodal U
  have hI : (X.singularLocus K).ideal U = TauCeti.Algebra.conductor Γ(X, U)
      Γ((X.singularLocus K).blowup, (X.singularLocus K).blowupToBase ⁻¹ᵁ U) :=
    (congrArg (·.ideal U) (X.conductor_blowupToBase_singularLocus hnodal)).symm.trans
      ((X.singularLocus K).blowupToBase.conductor_ideal U)
  rw [hI] at hunr ⊢
  exact (D.app U).apply_mem_conductor_of_formallyUnramified_quotient
    (((X.singularLocus K).blowupVectorField K D).app _)
    (fun b ↦ (X.singularLocus K).blowupVectorField_app_apply K D U b) a

/-- **A vector field on a nodal curve extends to the normalization.** Let `X` be a nodal curve
over a field `K`, with normalization `ν : X^ν ⟶ X`, the blowup of the singular subscheme, and
`D` a vector field on `X`. There is a vector field `D'` on `X^ν` with `D' (ν^♯ a) = ν^♯ (D a)`
for every function `a` on an open `U` of `X`. There is no hypothesis on the characteristic of
`K`. -/
theorem exists_vectorField_blowup_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (D : X.VectorField K) :
    letI := hnodal.syntomic
    ∀ [(X.singularLocus K).blowup.Over (Spec (.of K))]
      [(X.singularLocus K).blowupToBase.IsOver (Spec (.of K))],
    ∃ D' : (X.singularLocus K).blowup.VectorField K, ∀ (U : X.Opens) (a : Γ(X, U)),
      D'.app ((X.singularLocus K).blowupToBase ⁻¹ᵁ U) ((X.singularLocus K).blowupToBase.app U a) =
        (X.singularLocus K).blowupToBase.app U (D.app U a) := by
  let := hnodal.syntomic
  intro _ _
  have := X.epi_cotangentMap_blowupToBase_singularLocus hnodal
  exact ⟨(X.singularLocus K).blowupVectorField K D,
    (X.singularLocus K).blowupVectorField_app_apply K D⟩

end AlgebraicGeometry.Scheme
