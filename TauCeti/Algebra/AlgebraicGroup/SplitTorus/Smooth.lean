/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Split tori are smooth over every base ring

For a commutative ring `R` and a finite type `σ`, the coordinate algebra
`R[Multiplicative (σ →₀ ℤ)]` of the split torus `𝔾_m^σ` over `R` is smooth over `R`.

Formal smoothness is the infinitesimal lifting property. An `R`-algebra map to `B ⧸ I` is a
family `σ → (B ⧸ I)ˣ` (`TauCeti.SplitTorus.pointsMulEquiv`), and when `I ^ 2 = ⊥` every unit of
`B ⧸ I` lifts to a unit of `B` (`IsNilpotent.isUnit_quotient_mk_iff`). Finite presentation comes
from the group algebra over `ℤ`, which is of finite type over a Noetherian ring, by base change
along `ℤ → R`.

## Main declarations

* `TauCeti.SplitTorus.formallySmooth`: the split torus is formally smooth over `R`.
* `TauCeti.SplitTorus.finitePresentation`: its coordinate algebra is finitely presented.
* `TauCeti.SplitTorus.smooth`: it is smooth over `R`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 2.1 e).
-/

public section

open WithConv

namespace TauCeti

namespace SplitTorus

universe u w

variable (R : Type u) [CommRing R] (σ : Type w) [Finite σ]

/-- **A split torus is formally smooth over every base ring.** A point with values in `B ⧸ I` is a
family of units of `B ⧸ I`; for a square-zero ideal `I`, each unit lifts to a unit of `B`. -/
instance formallySmooth :
    Algebra.FormallySmooth R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  have hnil : IsNilpotent I := ⟨2, hI⟩
  -- Lift every coordinate of `f` to a unit of `B`.
  have hlift (i : σ) :
      ∃ u : Bˣ, Ideal.Quotient.mk I (u : B) = (pointsMulEquiv (toConv f) i : B ⧸ I) := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (pointsMulEquiv (toConv f) i : B ⧸ I)
    have hu : IsUnit b := (hnil.isUnit_quotient_mk_iff).1 (hb ▸ Units.isUnit _)
    exact ⟨hu.unit, hb⟩
  choose u hu using hlift
  refine ⟨((pointsMulEquiv (R := R) (A := B)).symm u).ofConv, ?_⟩
  have h := mapValue_pointsMulEquiv_symm_apply (R := R) (Ideal.Quotient.mkₐ R I) u
  have hc : (fun i => Units.map (Ideal.Quotient.mkₐ R I).toMonoidHom (u i)) =
      pointsMulEquiv (toConv f) := by
    funext i
    exact Units.ext (hu i)
  rw [hc, MulEquiv.symm_apply_apply, AlgHom.mapValue_apply] at h
  exact congrArg ofConv h

/-- **The coordinate algebra of a split torus is finitely presented.** It is the base change of
the group algebra over `ℤ`, which is of finite type over a Noetherian ring. -/
instance finitePresentation :
    Algebra.FinitePresentation R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) := by
  have : Monoid.FG (Multiplicative (σ →₀ ℤ)) := Group.fg_iff_monoid_fg.mp inferInstance
  have : Algebra.FinitePresentation ℤ (MonoidAlgebra ℤ (Multiplicative (σ →₀ ℤ))) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.FinitePresentation.equiv (MonoidAlgebra.scalarTensorEquiv ℤ R)

/-- **A split torus is smooth over every base ring.** -/
instance smooth : Algebra.Smooth R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ))) where

end SplitTorus

end TauCeti
