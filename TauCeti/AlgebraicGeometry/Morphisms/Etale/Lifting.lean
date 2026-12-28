/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.RingTheory.Smooth.Lifting

/-!
# Lifting affine étale schemes along surjections of rings

Let `A → B` be a surjective ring map. Étale `B`-algebras lift to étale `A`-algebras
(`Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective`). Read through `Spec`, every affine
étale scheme over `Spec B` is the base change along the closed immersion `Spec B ⟶ Spec A` of an
affine étale scheme over `Spec A`. The kernel of `A → B` need not be nilpotent, and the lift is not
unique in general.

## Main results

* `TauCeti.AlgebraicGeometry.exists_etale_isPullback_SpecMap_of_surjective`: affine étale schemes
  lift along `Spec B ⟶ Spec A` for a surjective ring map `A → B`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- **Affine étale schemes lift along surjections of rings.** For a surjective ring map
`φ : A → B`, every affine étale scheme `V` over `Spec B` is the base change along
`Spec B ⟶ Spec A` of an affine étale scheme `W` over `Spec A`. -/
theorem exists_etale_isPullback_SpecMap_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) {V : Scheme.{u}} [IsAffine V]
    (v : V ⟶ Spec (.of B)) [Etale v] :
    ∃ (W : Scheme.{u}) (w : W ⟶ Spec (.of A)) (g : V ⟶ W),
      IsAffine W ∧ Etale w ∧ IsPullback g v w (Spec.map (CommRingCat.ofHom φ)) := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra B Γ(V, ⊤) := ((Scheme.ΓSpecIso (.of B)).inv ≫ v.appTop).hom.toAlgebra
  have : Algebra.Etale B Γ(V, ⊤) := (v.etale_iff_algebraEtale rfl).mp ‹_›
  obtain ⟨C, _, _, _, ⟨e⟩⟩ :=
    Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective A B Γ(V, ⊤) hφ
  obtain ⟨g, hg⟩ := exists_isPullback_of_algEquiv_tensorProduct v rfl e.symm
  exact ⟨_, _, g, inferInstance, etale_specAlgebraMap (R := A) (A := C), hg⟩

end TauCeti.AlgebraicGeometry
