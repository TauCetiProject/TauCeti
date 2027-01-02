/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Geometric points factor through algebraic closures of residue fields

Let `Ω` be an algebraically closed field. A morphism `Spec Ω ⟶ X` with image point `x` is given by
an embedding of the residue field `κ(x)` into `Ω`, which extends to an algebraic closure of `κ(x)`.
So the morphism factors through the geometric point `X.fromSpecAlgebraicClosure x`
(`AlgebraicGeometry.Scheme.Hom.exists_comp_fromSpecAlgebraicClosure_eq`), and a property of
geometric points that passes to extensions of algebraically closed fields only has to be checked at
the points `X.fromSpecAlgebraicClosure x`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism from the spectrum of an algebraically closed field to a scheme `X` factors through
the geometric point `X.fromSpecAlgebraicClosure x` over a point `x` of `X`. -/
theorem Scheme.Hom.exists_comp_fromSpecAlgebraicClosure_eq {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    ∃ (x : X) (t : Spec (.of Ω) ⟶ Spec (.of (AlgebraicClosure (X.residueField x)))),
      t ≫ X.fromSpecAlgebraicClosure x = s := by
  obtain ⟨⟨x, j⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω X).symm.surjective s
  let := j.hom.toAlgebra
  let φ : AlgebraicClosure (X.residueField x) →ₐ[X.residueField x] Ω := IsAlgClosed.lift
  refine ⟨x, Spec.map (CommRingCat.ofHom φ.toRingHom), ?_⟩
  rw [Scheme.fromSpecAlgebraicClosure_def, Scheme.SpecToEquivOfField_symm_apply,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact φ.commutes a

end AlgebraicGeometry
