/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Sequence

/-!
# The Kodaira–Spencer class of a smooth morphism

Let `f : X ⟶ Y` be a smooth morphism of schemes over `Spec R`. The *Kodaira–Spencer class* of `f`
is the class in `Ext¹(Ω_{X/Y}, f^* Ω_{Y/R})` of the cotangent sequence

`0 ⟶ f^* Ω_{Y/R} ⟶ Ω_{X/R} ⟶ Ω_{X/Y} ⟶ 0`.

It is the obstruction to lifting vector fields along `f`. A homomorphism `v : f^* Ω_{Y/R} ⟶ 𝒪_X`
is a vector field on `Y` with coefficients in `𝒪_X`, and the contraction of the class with `v` is
an element of `Ext¹(Ω_{X/Y}, 𝒪_X)`, which vanishes if and only if `v` extends to a vector field
`Ω_{X/R} ⟶ 𝒪_X` on `X`. The statement holds for coefficients in every `𝒪_X`-module.

## Main declarations

* `TauCeti.AlgebraicGeometry.kodairaSpencerClass`: the Kodaira–Spencer class.
* `TauCeti.AlgebraicGeometry.kodairaSpencerMap`: the contraction of the class with homomorphisms.
* `TauCeti.AlgebraicGeometry.kodairaSpencerMap_eq_zero_iff`: its kernel consists of the
  homomorphisms that extend to `Ω_{X/R}`.
* `TauCeti.AlgebraicGeometry.kodairaSpencerClass_eq_zero_iff`: the class vanishes if and only if
  the cotangent sequence splits.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. 18 (1972), §1.1.
* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Definition 2.1.7.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Abelian

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [Smooth f]

/-- The **Kodaira–Spencer class** of a smooth morphism `f : X ⟶ Y` over `Spec R`: the extension
class of the cotangent sequence `0 ⟶ f^* Ω_{Y/R} ⟶ Ω_{X/R} ⟶ Ω_{X/Y} ⟶ 0`. -/
def kodairaSpencerClass : Ext.{u} (cokernel (cotangentMap R f))
    ((Scheme.Modules.pullback f).obj (Y.relativeDifferentials R)) 1 :=
  (shortExact_cotangentMap R f).extClass

/-- The **Kodaira–Spencer map** with coefficients in an `𝒪_X`-module `M`: the contraction of the
Kodaira–Spencer class with homomorphisms `f^* Ω_{Y/R} ⟶ M`. -/
def kodairaSpencerMap (M : X.Modules) :
    ((Scheme.Modules.pullback f).obj (Y.relativeDifferentials R) ⟶ M) →+
      Ext.{u} (cokernel (cotangentMap R f)) M 1 :=
  ((kodairaSpencerClass R f).precomp M (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

theorem kodairaSpencerMap_apply {M : X.Modules}
    (v : (Scheme.Modules.pullback f).obj (Y.relativeDifferentials R) ⟶ M) :
    kodairaSpencerMap R f M v = (kodairaSpencerClass R f).comp (Ext.mk₀ v) (add_zero 1) :=
  (rfl)

/-- The Kodaira–Spencer map sends the identity to the Kodaira–Spencer class. -/
@[simp]
theorem kodairaSpencerMap_id :
    kodairaSpencerMap R f _ (𝟙 _) = kodairaSpencerClass R f := by
  rw [kodairaSpencerMap_apply, Ext.comp_mk₀_id]

/-- **The Kodaira–Spencer class is the obstruction to lifting vector fields.** The contraction of
the class with `v : f^* Ω_{Y/R} ⟶ M` vanishes if and only if `v` extends to `Ω_{X/R}`. -/
theorem kodairaSpencerMap_eq_zero_iff {M : X.Modules}
    (v : (Scheme.Modules.pullback f).obj (Y.relativeDifferentials R) ⟶ M) :
    kodairaSpencerMap R f M v = 0 ↔ ∃ w, cotangentMap R f ≫ w = v := by
  rw [kodairaSpencerMap_apply]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ (shortExact_cotangentMap R f) M _ _ h
    obtain ⟨w, rfl⟩ := Ext.addEquiv₀.symm.surjective x
    refine ⟨w, Ext.addEquiv₀.symm.injective ?_⟩
    simpa [Ext.mk₀_comp_mk₀] using hx
  · rintro ⟨w, rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact (shortExact_cotangentMap R f).extClass_comp_assoc _

/-- The Kodaira–Spencer class vanishes if and only if the cotangent sequence splits. -/
theorem kodairaSpencerClass_eq_zero_iff :
    kodairaSpencerClass R f = 0 ↔ IsSplitMono (cotangentMap R f) := by
  rw [← kodairaSpencerMap_id, kodairaSpencerMap_eq_zero_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w, hw⟩⟩, fun ⟨⟨h⟩⟩ ↦ ⟨h.retraction, h.id⟩⟩

end

end TauCeti.AlgebraicGeometry
