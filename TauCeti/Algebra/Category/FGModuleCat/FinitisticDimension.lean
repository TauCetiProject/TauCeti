/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Basic
public import TauCeti.CategoryTheory.Abelian.FinitisticDimension

import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.RingTheory.Artinian.Subalgebra

/-!
# Finitistic dimension of finitely generated modules over an Artin algebra

Let `R` be a commutative Artinian ring and `A` an Artin `R`-algebra. By Matlis duality,
`(FGModuleCat.{v} A)ᵒᵖ ≌ FGModuleCat.{v} Aᵐᵒᵖ`
(`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDuality`). Combining invariance of small
finitistic dimension under abelian equivalences
(`CategoryTheory.Equivalence.finitisticDimension_eq`) with
`CategoryTheory.Abelian.finitisticDimension_op`, the supremum of the injective dimensions of
finitely generated left `A`-modules of finite injective dimension equals the small finitistic
dimension of `FGModuleCat.{v} Aᵐᵒᵖ`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Section II.3.
-/

public section

open CategoryTheory CategoryTheory.Abelian Opposite

universe u v t

namespace TauCeti

/-- Over an Artin `R`-algebra `A`, the supremum of injective dimensions of finitely generated left
`A`-modules of finite injective dimension equals the small finitistic dimension of
`FGModuleCat Aᵐᵒᵖ`, deduced from Matlis duality with respect to an injective hull `E` of
`R ⧸ J(R)`. -/
theorem IsInjectiveEnvelope.iSup_injectiveDimension_eq_finitisticDimension_mulOpposite
    {R : Type u} [CommRing R] [IsArtinianRing R]
    {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R]
    {f : R ⧸ Ring.jacobson R →ₗ[R] E} (hf : IsInjectiveEnvelope f)
    {A : Type t} [Ring A] [Algebra R A] [Module.Finite R A] :
    letI : IsArtinianRing A := IsArtinianRing.of_finite R A
    letI : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite R Aᵐᵒᵖ
    (⨆ (X : FGModuleCat.{v} A) (_ : injectiveDimension X < ⊤), injectiveDimension X) =
      finitisticDimension (FGModuleCat.{v} Aᵐᵒᵖ) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite R Aᵐᵒᵖ
  rw [← finitisticDimension_op]
  exact hf.fgModuleCatMatlisDuality.finitisticDimension_eq

/-- Over an Artin `R`-algebra `A`, the supremum of injective dimensions of finitely generated left
`A`-modules of finite injective dimension equals the small finitistic dimension of
`FGModuleCat Aᵐᵒᵖ`. The modules may live in any universe in which `A` is small. -/
theorem FGModuleCat.iSup_injectiveDimension_eq_finitisticDimension_mulOpposite
    (R : Type u) [CommRing R] [IsArtinianRing R]
    (A : Type t) [Ring A] [Algebra R A] [Module.Finite R A] [Small.{v} A] :
    letI : IsArtinianRing A := IsArtinianRing.of_finite R A
    letI : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite R Aᵐᵒᵖ
    (⨆ (X : FGModuleCat.{v} A) (_ : injectiveDimension X < ⊤), injectiveDimension X) =
      finitisticDimension (FGModuleCat.{v} Aᵐᵒᵖ) := by
  let C := Subalgebra.center R A
  have : Module.Finite C A := Subalgebra.finite_centerAlgebra_of_finite
  have : Small.{v} C := inferInstanceAs (Small.{v} {a : A // a ∈ C})
  obtain ⟨E, _, _, f, hf, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson.{t, v} C
  exact hf.iSup_injectiveDimension_eq_finitisticDimension_mulOpposite

end TauCeti
