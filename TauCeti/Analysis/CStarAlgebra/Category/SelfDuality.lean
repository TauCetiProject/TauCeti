/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Standard
public import TauCeti.CategoryTheory.Dagger.SelfDuality
import TauCeti.Analysis.CStarAlgebra.Category.Idempotent

/-!
# Unitary self-dualities in C*-tensor categories

With a standard choice of right dual, the cups coming from signed unitary self-dualities
are precisely the standard signed cups. Thus a nonstandard solution can still satisfy a
signed zigzag identity, while the corresponding isomorphism to the chosen dual fails
to be unitary.

For a unitary dual functor, every self-dual object with endomorphism algebra ℂ has a
unique sign, realized by a unitary self-duality. This is the sign in the zigzag equation,
the negative of the parameter in S. Neshveyev and L. Tuset, *Compact Quantum Groups and
Their Representation Categories*, §2.5.
-/

public section

open CategoryTheory MonoidalCategory CategoryTheory.ExactPairing TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ A B : C, Norm (A ⟶ B)] [CStarCategory C] {X : C}

/-- For a standard choice of right dual a signed cup comes from a unique unitary
self-duality of that sign exactly when its self-pairing is standard. -/
theorem TauCeti.IsSignedCup.isStandard_iff_existsUnique_isUnitary [HasRightDual X]
    [HasRightDual (Xᘁ : C)] {s : ℤˣ} {R : 𝟙_ C ⟶ X ⊗ X} (h : IsSignedCup s R)
    (hX : (HasRightDual.exact (X := X)).IsStandard) :
    h.exactPairing.IsStandard ↔
      ∃! r : X ≅ Xᘁ, IsUnitary r.hom ∧ r.IsSignedSelfDuality s ∧ η_ X Xᘁ ≫ X ◁ r.inv = R := by
  let e := rightDualIso h.exactPairing HasRightDual.exact
  have unique (r : X ≅ Xᘁ) (hr : η_ X Xᘁ ≫ X ◁ r.inv = R) : r = e :=
    Iso.ext_inv (rightDualHom_ext (X := X)
      (hr.trans h.coevaluation_comp_whiskerLeft_rightDualIso_inv.symm))
  constructor
  · intro hR
    exact ⟨e, ⟨hR.isUnitary_rightDualIso_hom hX, h.isSignedSelfDuality,
      h.coevaluation_comp_whiskerLeft_rightDualIso_inv⟩, fun r hr ↦ unique r hr.2.2⟩
  · rintro ⟨r, ⟨hu, _, hr⟩, _⟩
    rw [unique r hr] at hu
    apply hX.of_isUnitary_rightDualIso_hom
    rw [rightDualIso_hom, ← rightDualIso_inv]
    exact (e.dagger_hom_eq_inv_of_isUnitary hu) ▸ hu.dagger

/-- For a unitary dual functor, a self-dual object with endomorphism algebra ℂ has
exactly one sign among its unitary self-dualities. For a simple object with kernels
in the ambient category and finite-dimensional endomorphisms, the scalar hypothesis
follows from `TauCeti.bijective_algebraMap_end_of_simple`. -/
theorem CategoryTheory.Iso.existsUnique_sign_of_isomorphic_rightDual [RightRigidCategory C]
    [IsUnitaryDualFunctor C] [MonoidalLinear ℂ C] (e : X ≅ Xᘁ)
    (hX : Function.Bijective (algebraMap ℂ (End X))) :
    ∃! s : ℤˣ, ∃ r : X ≅ Xᘁ, IsUnitary r.hom ∧ r.IsSignedSelfDuality s := by
  obtain ⟨u, hu⟩ := e.exists_isUnitary
  have hi : IsUnitary hu.toIso.hom := by simpa using hu
  obtain ⟨s, hs⟩ := hu.toIso.exists_isSignedSelfDuality_of_surjective hi hX.2
  refine ⟨s, ⟨hu.toIso, hi, hs⟩, ?_⟩
  rintro t ⟨r, _, ht⟩
  have hR := r.isSignedSelfDuality_iff_isSignedCup.mp ht
  have hS := hu.toIso.isSignedSelfDuality_iff_isSignedCup.mp hs
  exact ((hR.iff_of_surjective_algebraMap (End.bijective_algebraMap_iff.mp hX).2 hX.2).mp hS).1
