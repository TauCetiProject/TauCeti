/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy

/-!
# Descent of chain homotopies along jointly epimorphic families

Let `e s : P s ⟶ K` be a family of morphisms of homological complexes which is jointly epimorphic in
each degree, and let `f g : K ⟶ L`. If the composites `e s ≫ f` and `e s ≫ g` factor through
chain homotopic morphisms `φ s` and `ψ s`, and the homotopies are compatible with morphisms
`K.X i ⟶ L.X j`, then these morphisms form a chain homotopy from `f` to `g`
(`Homotopy.ofJointlyEpi`). This is how homotopies that are natural on a family of models give
homotopies on the complexes covered by the models.
-/

public section

open CategoryTheory Limits

namespace Homotopy

variable {C : Type*} [Category* C] [Preadditive C] {ι S : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c} {P Q : S → HomologicalComplex C c} {f g : K ⟶ L}
  {φ ψ : ∀ s, P s ⟶ Q s}

/-- **Descent of chain homotopies.** Let `e s : P s ⟶ K` be jointly epimorphic in each degree and
`e' s : Q s ⟶ L`. A family of morphisms `K.X i ⟶ L.X j` which is compatible with homotopies between
`φ s` and `ψ s` is a homotopy between any `f` and `g` lying under the families `φ` and `ψ`. -/
def ofJointlyEpi (e : ∀ s, P s ⟶ K) (e' : ∀ s, Q s ⟶ L)
    (he : ∀ (i j : ι) (u v : K.X i ⟶ L.X j), (∀ s, (e s).f i ≫ u = (e s).f i ≫ v) → u = v)
    (h : ∀ s, Homotopy (φ s) (ψ s)) (hom : ∀ i j, K.X i ⟶ L.X j)
    (hhom : ∀ s i j, (e s).f i ≫ hom i j = (h s).hom i j ≫ (e' s).f j)
    (hf : ∀ s, e s ≫ f = φ s ≫ e' s) (hg : ∀ s, e s ≫ g = ψ s ≫ e' s) : Homotopy f g where
  hom := hom
  zero i j hij := he i j _ _ fun s ↦ by rw [hhom, (h s).zero i j hij, zero_comp, comp_zero]
  comm i := he i i _ _ fun s ↦ by
    rw [Preadditive.comp_add, Preadditive.comp_add, ← dNext_comp_left, ← prevD_comp_left]
    simp only [hhom]
    rw [dNext_comp_right, prevD_comp_right, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, hf, hg, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      (h s).comm i, Preadditive.add_comp, Preadditive.add_comp]

@[simp]
lemma ofJointlyEpi_hom (e : ∀ s, P s ⟶ K) (e' : ∀ s, Q s ⟶ L)
    (he : ∀ (i j : ι) (u v : K.X i ⟶ L.X j), (∀ s, (e s).f i ≫ u = (e s).f i ≫ v) → u = v)
    (h : ∀ s, Homotopy (φ s) (ψ s)) (hom : ∀ i j, K.X i ⟶ L.X j)
    (hhom : ∀ s i j, (e s).f i ≫ hom i j = (h s).hom i j ≫ (e' s).f j)
    (hf : ∀ s, e s ≫ f = φ s ≫ e' s) (hg : ∀ s, e s ≫ g = ψ s ≫ e' s) :
    (ofJointlyEpi e e' he h hom hhom hf hg).hom = hom :=
  (rfl)

end Homotopy
