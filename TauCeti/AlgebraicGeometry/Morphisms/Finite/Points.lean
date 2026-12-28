/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

/-!
# Field-valued points in the fibres of a finite morphism

Let `f : X ⟶ Y` be a finite morphism of schemes and `Ω` a field. Only finitely many `Ω`-valued
points of `X` lie above a given `Ω`-valued point of `Y`: they are the `Ω`-algebra homomorphisms to
`Ω` from the coordinate ring of the fibre, which is a finite `Ω`-algebra. No separability is
assumed. For a finite homomorphism of group schemes this says that its kernel has finitely many
`Ω`-valued points.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_comp_eq`: a finite morphism has finitely many `Ω`-valued
  points above each `Ω`-valued point of the target.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- **A finite morphism has finitely many field-valued points in each fibre.** For `f : X ⟶ Y`
finite, `Ω` a field and `y : Spec Ω ⟶ Y`, there are finitely many `x : Spec Ω ⟶ X` with
`x ≫ f = y`. -/
theorem Scheme.Hom.finite_comp_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] {Ω : Type u}
    [Field Ω] (y : Spec (.of Ω) ⟶ Y) : Finite {x : Spec (.of Ω) ⟶ X // x ≫ f = y} := by
  -- the fibre over `y` is the spectrum of a finite `Ω`-algebra `A`
  obtain ⟨A, φ, e, he, hfin, -⟩ := f.exists_iso_Spec_pullback_of_isFinite y
  algebraize [φ.hom]
  -- a point above `y` is a section of the fibre, hence an algebra homomorphism `A →ₐ[Ω] Ω`
  let s (x : {x : Spec (.of Ω) ⟶ X // x ≫ f = y}) : Spec (.of Ω) ⟶ Spec A :=
    Limits.pullback.lift x.val (𝟙 _) (x.property.trans (Category.id_comp y).symm) ≫ e.hom
  have hs (x) : φ ≫ Spec.preimage (s x) = 𝟙 (CommRingCat.of Ω) := Spec.map_injective <| by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, Category.assoc, he,
      Limits.pullback.lift_snd]
  let F (x) : A →ₐ[Ω] Ω :=
    { (Spec.preimage (s x)).hom with commutes' := fun r ↦ congr($(hs x).hom r) }
  refine Finite.of_injective F fun x x' h ↦ Subtype.ext ?_
  have h' : Spec.preimage (s x) = Spec.preimage (s x') :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)
  have h'' : s x = s x' := by rw [← Spec.map_preimage (s x), h', Spec.map_preimage]
  have h''' := congrArg (· ≫ Limits.pullback.fst f y) ((cancel_mono e.hom).1 h'')
  simpa only [Limits.pullback.lift_fst] using h'''

end AlgebraicGeometry
