/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Field
import TauCeti.FieldTheory.Separable.FixedField
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField

/-!
# Finite nonsmooth loci of separably generated curves

A curve over a field with separably generated function field is smooth away from finitely many
closed points. Its automorphisms over the field preserve this exceptional set, so each nonsmooth
point has a finite orbit. Perfectness of the field is unnecessary: for a regular curve over
imperfect constants the exceptional set can be nonempty.

For a function field with exact constants and infinitely many automorphisms, Rosenlicht's
separability criterion supplies the generic smoothness hypothesis automatically. Applied to its
regular proper model, the finite exceptional set is the source of a finite orbit in the study of
automorphisms when the genus drops after extending the constants.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, p. 5.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

section

variable [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [Algebra.IsSeparablyGenerated k X.functionField]

/-- An integral Noetherian scheme of dimension at most one with separably generated function
field has only finitely many nonsmooth points over the base field. -/
theorem finite_compl_smoothLocus_of_isSeparablyGenerated [TopologicalSpace.NoetherianSpace X]
    (hdim : topologicalKrullDim X ≤ 1) :
    (((X ↘ Spec (.of k)).smoothLocus : Set X)ᶜ).Finite := by
  exact TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
    hdim
    (X ↘ Spec (.of k)).smoothLocus.isOpen.isClosed_compl
    (not_not.mpr genericPoint_mem_smoothLocus_of_isSeparablyGenerated)

/-- Every nonsmooth point of a curve with separably generated function field is closed. -/
theorem isClosed_singleton_of_notMem_smoothLocus
    (hdim : topologicalKrullDim X ≤ 1) {x : X}
    (hx : x ∉ (X ↘ Spec (.of k)).smoothLocus) : IsClosed ({x} : Set X) := by
  exact TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint
    hdim
    (fun h ↦ hx (h ▸ genericPoint_mem_smoothLocus_of_isSeparablyGenerated))

/-- The orbit of a nonsmooth point under the automorphisms of a separably generated curve
is finite. The automorphisms are expressed as scheme isomorphisms commuting with the structure
morphism, so no action or choice of model is required. -/
theorem finite_setOf_exists_iso_of_notMem_smoothLocus [TopologicalSpace.NoetherianSpace X]
    (hdim : topologicalKrullDim X ≤ 1) {x : X}
    (hx : x ∉ (X ↘ Spec (.of k)).smoothLocus) :
    {y : X | ∃ e : X ≅ X,
      e.hom ≫ (X ↘ Spec (.of k)) = (X ↘ Spec (.of k)) ∧ e.hom x = y}.Finite := by
  refine (finite_compl_smoothLocus_of_isSeparablyGenerated (k := k) X hdim).subset ?_
  rintro y ⟨e, he, rfl⟩ hy
  have hpre := Scheme.Hom.preimage_smoothLocus_eq e.hom (X ↘ Spec (.of k))
  simp only [he] at hpre
  exact hx (hpre ▸ hy)

end

/-- A curve whose function field has exact constants and infinitely many automorphisms has
only finitely many nonsmooth points. Separability is a consequence, not an extra hypothesis. -/
theorem IsCurveOver.finite_compl_smoothLocus_of_infinite_algEquiv [X.IsCurveOver k]
    (hex : IsIntegrallyClosedIn k X.functionField)
    [Infinite (X.functionField ≃ₐ[k] X.functionField)] :
    (((X ↘ Spec (.of k)).smoothLocus : Set X)ᶜ).Finite := by
  have hF : TauCeti.IsFunctionField k X.functionField := IsCurveOver.isFunctionField
  have := hF.essFiniteType
  obtain ⟨s, hs, hsep⟩ :=
    TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_fixedField_eq_bot
      (hF.fixedField_top_eq_bot hex)
  have : Algebra.IsSeparablyGenerated k X.functionField := ⟨s, hs, hsep⟩
  have := IsCurveOver.isNoetherian k X
  exact finite_compl_smoothLocus_of_isSeparablyGenerated (k := k) X
    (IsCurveOver.topologicalKrullDim_eq_one k).le

end AlgebraicGeometry.Scheme
