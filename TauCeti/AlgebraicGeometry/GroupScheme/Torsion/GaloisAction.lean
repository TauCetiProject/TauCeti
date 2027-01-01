/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois

/-!
# The action of algebra automorphisms on torsion points

The action on points of a torsion group scheme by relative-spectrum precomposition gives an
action on the kernel of the power map on ambient points. This is the Galois action on torsion
points when the value algebra is a separable closure of the ground field. An isomorphism of torsion
group schemes identifies their torsion points equivariantly.
-/

public section

open AlgebraicGeometry CategoryTheory MonObj
open scoped CategoryTheory.Over CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
  (A : CommGrp (Over (Spec (.of R)))) (n : ℤ)

/-- The action of algebra automorphisms on the kernel of the power map on points of `A`.
It is transported from the action on the points of the torsion group scheme. -/
noncomputable def algebraTorsionPointsMulAut :
    (B ≃ₐ[R] B) →* MulAut ((zpowGroupHom n :
      (Over.mk (Spec.algebraMap R B) ⟶ A.X) →*
        (Over.mk (Spec.algebraMap R B) ⟶ A.X)).ker) :=
  (MulAut.congr (torsionPointsMulEquiv A n (Over.mk (Spec.algebraMap R B)))).toMonoidHom.comp
    (MulDistribMulAction.toMulAut (B ≃ₐ[R] B)
      (Over.mk (Spec.algebraMap R B) ⟶ (torsion A n).X))

/-- Inclusion of the torsion kernel into the ambient points is equivariant for the action of
algebra automorphisms. -/
@[simp]
theorem coe_algebraTorsionPointsMulAut_apply (σ : B ≃ₐ[R] B)
    (p : (zpowGroupHom n : (Over.mk (Spec.algebraMap R B) ⟶ A.X) →*
      (Over.mk (Spec.algebraMap R B) ⟶ A.X)).ker) :
    (algebraTorsionPointsMulAut R B A n σ p).val = σ • p.val := by
  simp [algebraTorsionPointsMulAut]

variable {A n} in
/-- An isomorphism between torsion group schemes over `R` is compatible with the actions of algebra
automorphisms on their points: it identifies the torsion points equivariantly. -/
theorem torsionPointsCongr_algebraTorsionPointsMulAut {A' : CommGrp (Over (Spec (.of R)))} {m : ℤ}
    (φ : torsion A n ≅ torsion A' m) (σ : B ≃ₐ[R] B)
    (p : (zpowGroupHom n : (Over.mk (Spec.algebraMap R B) ⟶ A.X) →*
      (Over.mk (Spec.algebraMap R B) ⟶ A.X)).ker) :
    torsionPointsCongr _ φ (algebraTorsionPointsMulAut R B A n σ p) =
      algebraTorsionPointsMulAut R B A' m σ (torsionPointsCongr _ φ p) := by
  obtain ⟨y, rfl⟩ := (torsionPointsMulEquiv A n (Over.mk (Spec.algebraMap R B))).surjective p
  simp [algebraTorsionPointsMulAut]

end TauCeti.GroupScheme
