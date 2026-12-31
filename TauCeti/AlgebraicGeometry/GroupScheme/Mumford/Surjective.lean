/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Kernel
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Nonvanishing
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Vanishing
import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift

/-!
# A nondegenerate class generates the translation-invariant classes

Let `G` be a proper geometrically integral group scheme over an algebraically closed field `K`,
that is, an abelian variety, and let `c` be a line-bundle class on `G` for which the group
`K(c)(K)` of the `K`-points `a` with `t_a^* c = c` is finite, for instance an ample class
(`TauCeti.GroupScheme.finite_pairingKernel_of_isRelativelyAmple`). This file proves that every
translation-invariant line-bundle class `d` on `G` has the form `t_a^* c · c⁻¹` for a `K`-point `a`
of `G` (`TauCeti.GroupScheme.exists_pullback_mulLeft_mul_inv_eq_of_finite_pairingKernel`). Here `d`
is translation-invariant if it is fixed by all the translations by `K`-points, equivalently if it
lies in the kernel of the Mumford correspondence `mumfordClass G`; the statement for that kernel is
`TauCeti.GroupScheme.exists_pairing_eq_of_mem_ker_mumfordClass`. In other words, the Mumford map
`a ↦ t_a^* c · c⁻¹` of such a class is surjective from `G(K)` onto `Pic⁰(G)`.

## The proof

This is Mumford's proof. As the group `K(c)(K)` is finite, one of the classes
`t_a^* c · c⁻¹ · d⁻¹` has nonzero cohomology in some degree
(`TauCeti.GroupScheme.exists_nontrivial_cohomology_pairing_mul`). This class is
translation-invariant, and a nontrivial translation-invariant class is acyclic
(`TauCeti.GroupScheme.subsingleton_cohomology_of_mem_ker_mumfordClass`). So it is trivial, that is,
`d = t_a^* c · c⁻¹`.

## References

* D. Mumford, *Abelian Varieties*, §8, Theorem 1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.GroupScheme

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]
  [GeometricallyIntegral G.hom] [IsAlgClosed K]

/-- **A nondegenerate class generates the kernel of the Mumford correspondence** (Mumford, §8,
Theorem 1). Let `c` be a class on a proper geometrically integral group scheme `G` over an
algebraically closed field `K` such that only finitely many `K`-points `a` of `G` satisfy
`t_a^* c = c`, for instance an ample class. Every class `d` in the kernel of the Mumford
correspondence is the normalized class `t_a^* c · c⁻¹` of a `K`-point `a` of `G`. -/
theorem exists_pairing_eq_of_mem_ker_mumfordClass (c : LineBundleClass G.left)
    [Finite (pairingKernel c (𝟙_ (Over (Spec (.of K)))))] {d : LineBundleClass G.left}
    (hd : d ∈ (mumfordClass G).ker) :
    ∃ a : 𝟙_ (Over (Spec (.of K))) ⟶ G, pairing c (toUnit G ≫ a) (𝟙 G) = d := by
  obtain ⟨a, n, L, hL, hn⟩ := exists_nontrivial_cohomology_pairing_mul c d⁻¹
  refine ⟨a, ?_⟩
  -- The class `t_a^* c · c⁻¹ · d⁻¹` is translation-invariant and not acyclic, so it is trivial.
  by_contra hne
  refine not_subsingleton _ (subsingleton_cohomology_of_mem_ker_mumfordClass (L := L) ?_ ?_ n)
  · rw [hL]
    exact mul_mem (pairing_toUnit_comp_id_mem_ker_mumfordClass c a) (inv_mem hd)
  · rwa [hL, Ne, mul_inv_eq_one]

/-- **A nondegenerate class generates the translation-invariant classes** (Mumford, §8, Theorem 1).
Let `c` be a class on a proper geometrically integral group scheme `G` over an algebraically closed
field `K` such that only finitely many `K`-points `a` of `G` satisfy `t_a^* c = c`, for instance an
ample class on an abelian variety. If the class `d` is invariant under translation by every
`K`-point of `G`, then `d = t_a^* c · c⁻¹` for some `K`-point `a`. -/
theorem exists_pullback_mulLeft_mul_inv_eq_of_finite_pairingKernel (c : LineBundleClass G.left)
    [Finite (pairingKernel c (𝟙_ (Over (Spec (.of K)))))] {d : LineBundleClass G.left}
    (hd : ∀ z : 𝟙_ (Over (Spec (.of K))) ⟶ G,
      LineBundleClass.pullback (TauCeti.MonObj.mulLeft z).left d = d) :
    ∃ a : 𝟙_ (Over (Spec (.of K))) ⟶ G,
      LineBundleClass.pullback (TauCeti.MonObj.mulLeft a).left c * c⁻¹ = d := by
  obtain ⟨a, ha⟩ := exists_pairing_eq_of_mem_ker_mumfordClass c
    (MonoidHom.mem_ker.mpr (mumfordClass_eq_one_iff_forall_pullback_mulLeft.mpr hd))
  exact ⟨a, by rwa [pairing_toUnit_comp_id_of_subsingleton, leftTranslation_hom] at ha⟩

end TauCeti.GroupScheme
