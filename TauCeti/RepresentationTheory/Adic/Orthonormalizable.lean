/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Adic.Admissible
public import TauCeti.RingTheory.AdicCompletion.Orthonormalizable

/-!
# Orthonormalizable admissible representations

Let `A` be a commutative ring, `I` an ideal of `A` and `G` a topological group. A representation
of `G` on an `A`-module `V` is orthonormalizable admissible when `V` is orthonormalizable for `I`
(`TauCeti.IsOrthonormalizable`: complete and separated, with every `V ⧸ Iⁿ V` free over `A ⧸ Iⁿ`)
and every reduction `V ⧸ Iⁿ V` is a smooth admissible representation. For a complete local
noetherian coefficient ring and its maximal ideal `𝔪` these are Emerton's orthonormalizable
admissible representations, the families over deformation rings in which the `p`-adic local
Langlands correspondence is interpolated.

`TauCeti.OrthonormalizableAdmissibleRep A G I` is the full subcategory of `Rep A G` with these
objects. Every orthonormalizable admissible representation is `I`-adically admissible, and
`TauCeti.OrthonormalizableAdmissibleRep.toAdicallyAdmissibleRep` is the fully faithful inclusion
into `TauCeti.AdicallyAdmissibleRep A G I`; it gives the reduction functors by composition.

## Main definitions

* `Representation.IsOrthonormalizableAdmissible ρ I`: `V` is orthonormalizable for `I` and every
  reduction `V ⧸ Iⁿ V` is admissible.
* `TauCeti.OrthonormalizableAdmissibleRep A G I`: the full subcategory of orthonormalizable
  admissible representations.
* `TauCeti.OrthonormalizableAdmissibleRep.toAdicallyAdmissibleRep`: its inclusion into the
  `I`-adically admissible representations.

## Main statements

* `Representation.isOrthonormalizableAdmissible_iff_isAdicallyAdmissible_and_isOrthonormalizable`:
  an action is orthonormalizable admissible exactly when it is `I`-adically admissible on an
  orthonormalizable module.
* `Representation.IsOrthonormalizableAdmissible.of_finite_free`: a smooth action on a finite free
  module over a complete noetherian ring is orthonormalizable admissible.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Definitions 3.1.11 and 3.1.13.
-/

public section

open CategoryTheory TauCeti

universe w u v

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]

/-- A representation over `A` is orthonormalizable admissible for an ideal `I` when `V` is
orthonormalizable for `I` (complete and separated, with every `V ⧸ Iⁿ V` free over `A ⧸ Iⁿ`) and
every reduction `V ⧸ Iⁿ V` is smooth and admissible. For the maximal ideal of a complete local
noetherian ring these are Emerton's orthonormalizable admissible representations. -/
@[mk_iff]
class IsOrthonormalizableAdmissible (ρ : Representation A G V) (I : Ideal A) : Prop where
  isOrthonormalizable : IsOrthonormalizable I V
  isAdmissible_quotientSMulTop (n : ℕ) : IsAdmissible (ρ.quotientSMulTop (I ^ n))

variable (ρ : Representation A G V) (I : Ideal A)

/-- An orthonormalizable admissible representation is `I`-adically admissible. -/
instance IsOrthonormalizableAdmissible.isAdicallyAdmissible
    [h : ρ.IsOrthonormalizableAdmissible I] : ρ.IsAdicallyAdmissible I where
  isAdicComplete := h.isOrthonormalizable.isAdicComplete
  isAdmissible_quotientSMulTop := h.isAdmissible_quotientSMulTop

/-- The zero representation is orthonormalizable admissible. -/
instance IsOrthonormalizableAdmissible.of_subsingleton [Subsingleton V] :
    ρ.IsOrthonormalizableAdmissible I where
  isOrthonormalizable := inferInstance
  isAdmissible_quotientSMulTop _ := inferInstance

/-- An action is orthonormalizable admissible exactly when it is `I`-adically admissible on an
orthonormalizable module. -/
theorem isOrthonormalizableAdmissible_iff_isAdicallyAdmissible_and_isOrthonormalizable :
    ρ.IsOrthonormalizableAdmissible I ↔ ρ.IsAdicallyAdmissible I ∧ IsOrthonormalizable I V :=
  ⟨fun h ↦ ⟨inferInstance, h.isOrthonormalizable⟩,
    fun ⟨h, h'⟩ ↦ ⟨h', h.isAdmissible_quotientSMulTop⟩⟩

/-- A smooth representation on a finite free module over an `I`-adically complete noetherian ring,
such as a trivial representation on the ring itself, is orthonormalizable admissible. -/
instance IsOrthonormalizableAdmissible.of_finite_free [SeparatelyContinuousMul G]
    [IsNoetherianRing A] [IsAdicComplete I A] [Module.Free A V] [Module.Finite A V] [IsSmooth ρ] :
    ρ.IsOrthonormalizableAdmissible I :=
  (isOrthonormalizableAdmissible_iff_isAdicallyAdmissible_and_isOrthonormalizable ρ I).2
    ⟨inferInstance, inferInstance⟩

end Representation

namespace TauCeti

/-- The full subcategory of orthonormalizable admissible representations. Morphisms are all
equivariant `A`-linear maps. -/
abbrev OrthonormalizableAdmissibleRep (A : Type u) [CommRing A] (G : Type v) [Group G]
    [TopologicalSpace G] (I : Ideal A) :=
  ObjectProperty.FullSubcategory (C := Rep.{w} A G) fun V ↦ V.ρ.IsOrthonormalizableAdmissible I

namespace OrthonormalizableAdmissibleRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G] {I : Ideal A}

/-- The underlying action of a bundled object is orthonormalizable admissible. -/
instance (X : OrthonormalizableAdmissibleRep.{w} A G I) :
    X.obj.ρ.IsOrthonormalizableAdmissible I :=
  X.property

/-- Bundle an orthonormalizable admissible action as an object of the full subcategory. -/
abbrev of {V : Type w} [AddCommGroup V] [Module A V] (ρ : Representation A G V) (I : Ideal A)
    [h : ρ.IsOrthonormalizableAdmissible I] : OrthonormalizableAdmissibleRep A G I :=
  ⟨Rep.of ρ, h⟩

variable (A G I) in
/-- The fully faithful inclusion of orthonormalizable admissible representations into
`I`-adically admissible representations. -/
abbrev toAdicallyAdmissibleRep :
    OrthonormalizableAdmissibleRep.{w} A G I ⥤ AdicallyAdmissibleRep.{w} A G I :=
  ObjectProperty.ιOfLE fun X (_ : X.ρ.IsOrthonormalizableAdmissible I) ↦ inferInstance

end OrthonormalizableAdmissibleRep

end TauCeti
