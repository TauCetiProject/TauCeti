/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Algebra.Hom

/-!
# Descent through a surjective bialgebra homomorphism

If an algebra homomorphism becomes a bialgebra homomorphism after precomposition with a
surjective bialgebra homomorphism, it preserves both the counit and the comultiplication.
This gives two ways to descend a bialgebra homomorphism `φ` through a surjection `g`.

* `BialgHom.ofCompOfSurjective` uses a specified factorization of the underlying algebra map.
  This allows quotient constructions to retain their usual evaluation rules.
* `BialgHom.descend` only needs `φ` to be constant on the fibres of `g`.
-/

public section

namespace BialgHom

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Bialgebra R A] [Bialgebra R B] [Bialgebra R C]
  (g : A →ₐc[R] B) (hg : Function.Surjective g) (φ : A →ₐc[R] C)

/-- Promote an algebra map `q` to a bialgebra map when its composite with a surjective
bialgebra map `g` is the underlying algebra map of `φ`. -/
def ofCompOfSurjective (q : B →ₐ[R] C) (hq : q.comp g.toAlgHom = φ.toAlgHom) :
    B →ₐc[R] C :=
  .ofAlgHom q
    (by
      apply (AlgHom.cancel_right (f := g.toAlgHom) hg).mp
      rw [AlgHom.comp_assoc, hq]
      exact φ.counitAlgHom_comp.trans g.counitAlgHom_comp.symm)
    (by
      apply (AlgHom.cancel_right (f := g.toAlgHom) hg).mp
      rw [AlgHom.comp_assoc, ← g.map_comp_comulAlgHom, ← AlgHom.comp_assoc,
        ← Algebra.TensorProduct.map_comp, hq, φ.map_comp_comulAlgHom,
        AlgHom.comp_assoc, hq])

@[simp] theorem ofCompOfSurjective_apply (q : B →ₐ[R] C)
    (hq : q.comp g.toAlgHom = φ.toAlgHom) (b : B) :
    g.ofCompOfSurjective hg φ q hq b = q b := by
  rw [ofCompOfSurjective, ofAlgHom_apply]

@[simp] theorem ofCompOfSurjective_toAlgHom (q : B →ₐ[R] C)
    (hq : q.comp g.toAlgHom = φ.toAlgHom) :
    (g.ofCompOfSurjective hg φ q hq).toAlgHom = q :=
  AlgHom.ext (g.ofCompOfSurjective_apply hg φ q hq)

/-- The promoted bialgebra map recovers the given map after precomposition. -/
@[simp] theorem ofCompOfSurjective_comp (q : B →ₐ[R] C)
    (hq : q.comp g.toAlgHom = φ.toAlgHom) :
    (g.ofCompOfSurjective hg φ q hq).comp g = φ := by
  apply coe_toAlgHom_injective
  rw [comp_toAlgHom, ofCompOfSurjective_toAlgHom, hq]

variable (h : ∀ a b, g a = g b → φ a = φ b)

/-- Descend a bialgebra homomorphism constant on the fibres of a surjective one. -/
noncomputable def descend : B →ₐc[R] C :=
  g.ofCompOfSurjective hg φ (g.toAlgHom.descend hg φ.toAlgHom h)
    (g.toAlgHom.descend_comp hg φ.toAlgHom h)

@[simp] theorem descend_toAlgHom :
    (g.descend hg φ h).toAlgHom = g.toAlgHom.descend hg φ.toAlgHom h := by
  rw [descend, ofCompOfSurjective_toAlgHom]

@[simp] theorem descend_comp : (g.descend hg φ h).comp g = φ := by
  rw [descend, ofCompOfSurjective_comp]

@[simp] theorem descend_apply (a : A) : g.descend hg φ h (g a) = φ a := by
  rw [← comp_apply, descend_comp]

/-- Precomposition by the surjection determines the descended bialgebra map uniquely. -/
theorem descend_unique (ψ : B →ₐc[R] C) (hψ : ψ.comp g = φ) :
    ψ = g.descend hg φ h := by
  apply BialgHom.coe_toAlgHom_injective
  rw [descend_toAlgHom]
  apply g.toAlgHom.descend_unique hg φ.toAlgHom h
  rw [← comp_toAlgHom, hψ]

end BialgHom
