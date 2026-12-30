/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# The open locus where the fibre lies in a given open

For a universally closed morphism, the points whose entire fibre lies in an open subset of
the source form an open subset of the target. This construction commutes with base change.
For a universally closed locally quasi-finite morphism with irreducible source, this locus
contains the image of the source's generic point whenever the given open is nonempty.

## References

* The Stacks Project, Tags 01W0 and 01TC, for proper morphisms and quasi-finite fibres.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The open complement of the image of the closed complement of `U`. -/
def fiberSubsetOpen [UniversallyClosed f] (U : X.Opens) : Y.Opens :=
  ⟨Set.kernImage f U, isClosedMap_iff_kernImage.mp f.isClosedMap U.isOpen⟩

/-- The underlying set of the open fibre-containment locus. -/
@[simp]
theorem coe_fiberSubsetOpen [UniversallyClosed f] (U : X.Opens) :
    (f.fiberSubsetOpen U : Set Y) = (f '' (U : Set X)ᶜ)ᶜ := by
  exact Set.kernImage_eq_compl

/-- Membership means the full set-theoretic fibre is contained in the given open. -/
@[simp]
theorem mem_fiberSubsetOpen [UniversallyClosed f] (U : X.Opens) (y : Y) :
    y ∈ f.fiberSubsetOpen U ↔ ∀ x : X, f x = y → x ∈ U := by
  exact Iff.rfl

/-- The fibre-containment open is the largest open whose preimage is contained in `U`. -/
theorem le_fiberSubsetOpen_iff [UniversallyClosed f] (U : X.Opens) (V : Y.Opens) :
    V ≤ f.fiberSubsetOpen U ↔ f ⁻¹ᵁ V ≤ U := by
  exact Set.subset_kernImage_iff

/-- Fibre containment is right adjoint to preimage on opens. -/
theorem gc_fiberSubsetOpen [UniversallyClosed f] :
    GaloisConnection (fun V ↦ f ⁻¹ᵁ V) f.fiberSubsetOpen :=
  fun V U ↦ (f.le_fiberSubsetOpen_iff U V).symm

/-- Enlarging the source open enlarges the fibre-containment open. -/
theorem fiberSubsetOpen_monotone [UniversallyClosed f] : Monotone f.fiberSubsetOpen :=
  f.gc_fiberSubsetOpen.monotone_u

/-- On `V`, intersecting the source open with an open containing the preimage of `V`
does not change the fibre-containment condition. -/
theorem inf_fiberSubsetOpen_inf_eq [UniversallyClosed f] {U U' : X.Opens} {V : Y.Opens}
    (hle : f ⁻¹ᵁ V ≤ U) :
    V ⊓ f.fiberSubsetOpen (U ⊓ U') = V ⊓ f.fiberSubsetOpen U' := by
  rw [f.gc_fiberSubsetOpen.u_inf, ← inf_assoc,
    inf_eq_left.mpr ((f.gc_fiberSubsetOpen _ _).mp hle)]

/-- In a Cartesian square, the open locus where the fibre lies in a given open pulls back
to the locus where the base-changed fibre lies in the preimage of that open. -/
theorem preimage_fiberSubsetOpen [UniversallyClosed f] {P T : Scheme.{u}}
    {a : P ⟶ X} {p : P ⟶ T} (g : T ⟶ Y) [UniversallyClosed p]
    (h : IsPullback a p f g) (U : X.Opens) :
    g ⁻¹ᵁ f.fiberSubsetOpen U = p.fiberSubsetOpen (a ⁻¹ᵁ U) := by
  apply SetLike.coe_injective
  simpa only [coe_fiberSubsetOpen, Scheme.Hom.coe_preimage,
    Set.preimage_compl]
    using congrArg (fun s : Set T ↦ sᶜ)
      (Scheme.image_preimage_eq_of_isPullback h (U : Set X)ᶜ).symm

/-- For a universally closed morphism injective on points, the fibre-containment open
pulls back to the prescribed source open. -/
@[simp] theorem preimage_fiberSubsetOpen_of_injective [UniversallyClosed f]
    (hf : Function.Injective f) (V : X.Opens) : f ⁻¹ᵁ f.fiberSubsetOpen V = V := by
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_preimage, coe_fiberSubsetOpen, Set.preimage_compl,
    Set.preimage_image_eq _ hf, compl_compl]

/-- Under a universally closed locally quasi-finite morphism from an irreducible scheme, the
fibre over the image of the generic point lies in any nonempty open of the source. -/
theorem apply_genericPoint_mem_fiberSubsetOpen [UniversallyClosed f] [LocallyQuasiFinite f]
    [IrreducibleSpace X] (U : X.Opens) (hU : (U : Set X).Nonempty) :
    f (genericPoint X) ∈ f.fiberSubsetOpen U := by
  rw [mem_fiberSubsetOpen]
  intro x hx
  have heq : genericPoint X = x :=
    (f.isDiscrete_preimage_singleton (f (genericPoint X))).eq_of_specializes
      (genericPoint_specializes x) rfl hx
  rw [← heq]
  exact (genericPoint_specializes hU.some).mem_open U.isOpen hU.some_mem

end AlgebraicGeometry.Scheme.Hom
