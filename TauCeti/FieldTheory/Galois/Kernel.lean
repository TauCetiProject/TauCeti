/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.RingTheory.IntegralDomain

/-!
# Galois groups of fields cut out by homomorphisms

A homomorphism on a Galois group with closed kernel identifies the Galois group of its
kernel's fixed field with its image. Under this identification, restriction of automorphisms
computes the original homomorphism. In particular, a finite-image character with values in
the units of an integral domain cuts out a cyclic extension.
-/

public section

open IntermediateField

namespace MonoidHom

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [IsGalois F L]
variable {G : Type*} [Group G]

/-- The faithful realization of a homomorphism on the field it cuts out. -/
noncomputable def fixedFieldKerEquivRange (χ : Gal(L/F) →* G)
    (hχ : IsClosed (χ.ker : Set Gal(L/F))) : Gal(↥(fixedField χ.ker)/F) ≃* χ.range :=
  let K : ClosedSubgroup Gal(L/F) := ⟨χ.ker, hχ⟩
  letI : K.Normal := χ.normal_ker
  (InfiniteGalois.normalAutEquivQuotient K).symm.trans (QuotientGroup.quotientKerEquivRange χ)

/-- Evaluating the descended homomorphism at a restriction recovers the original value. -/
@[simp]
theorem fixedFieldKerEquivRange_restrictNormal (χ : Gal(L/F) →* G)
    (hχ : IsClosed (χ.ker : Set Gal(L/F))) (σ : Gal(L/F)) :
    χ.fixedFieldKerEquivRange hχ (σ.restrictNormal (fixedField χ.ker)) = χ.rangeRestrict σ := by
  let K : ClosedSubgroup Gal(L/F) := ⟨χ.ker, hχ⟩
  let : K.Normal := χ.normal_ker
  exact congrArg (QuotientGroup.quotientKerEquivRange χ)
    ((InfiniteGalois.normalAutEquivQuotient K).symm_apply_apply (σ : Gal(L/F) ⧸ χ.ker))

/-- A finite-image character with closed kernel cuts out a cyclic extension. -/
theorem isCyclic_gal_fixedField_ker {R : Type*} [CommRing R] [IsDomain R]
    (χ : Gal(L/F) →* Rˣ) (hχ : IsClosed (χ.ker : Set Gal(L/F))) [Finite χ.range] :
    IsCyclic Gal(↥(fixedField χ.ker)/F) :=
  isCyclic_of_surjective (χ.fixedFieldKerEquivRange hχ).symm
    (χ.fixedFieldKerEquivRange hχ).symm.surjective

end MonoidHom
