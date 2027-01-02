/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing

/-!
# Detecting Weyl transformations over an extension algebra

Let `D(X)` be a reduced closed diagonalizable subgroup of a finite type group
over an algebraically closed field. A prescribed automorphism of `X` belongs
to the rational Weyl group if conjugation over a nonzero extension algebra
realizes it on the images of all rational points of `D(X)`.

For instance, two identifications of a maximal torus over an extension field
can differ by conjugation over that field. Specialization detects the resulting
automorphism of the entire character lattice in the Weyl group over the base field.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup

namespace BialgHom

/-- If conjugation by `g` over `R` has the effect of precomposition with `w` on
the images of all `k`-points of `D(X)`, then `w` belongs to the Weyl group over `k`. -/
theorem mem_weylGroup_of_conj_mapDomain_eq
    {k H X R : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommGroup X] [IsReduced (MonoidAlgebra k X)]
    [CommSemiring R] [Algebra k R] [Nontrivial R]
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (w : MulAut X) (g : WithConv (H →ₐ[k] R))
    (h : ∀ t : WithConv (MonoidAlgebra k X →ₐ[k] k),
      g * AlgHom.mapValue (Algebra.ofId k R) (π.mapDomain t) * g⁻¹ =
        AlgHom.mapValue (Algebra.ofId k R) (π.mapDomain (pointsMap w.toMonoidHom t))) :
    w ∈ weylGroup π hπ := by
  obtain ⟨q, _, hq⟩ := g.exists_specialization_conj (K := k)
  simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at hq
  have hqt (t : WithConv (MonoidAlgebra k X →ₐ[k] k)) :
      q * π.mapDomain t = π.mapDomain (pointsMap w.toMonoidHom t) * q :=
    mul_inv_eq_iff_eq_mul.mp (hq _ _ (h t))
  have := Algebra.FiniteType.of_surjective π.toAlgHom hπ
  refine (mem_weylGroup_iff_exists_conjugatesBy π hπ).mpr ⟨q, ?_⟩
  rw [conjugatesBy_iff]
  intro t
  rw [Subsingleton.elim (IsScalarTower.toAlgHom k k (MonoidAlgebra k X)) (Algebra.ofId k _)]
  refine WithConv.ofConv_injective
    (HopfIdeal.algHom_ext_of_forall_comp_eq HopfIdeal.vanishingIdeal_top fun f _ ↦ ?_)
  apply WithConv.toConv_injective
  rw [← AlgHom.mapValue_apply, ← AlgHom.mapValue_apply]
  simpa only [map_mul, AlgHom.mapValue_mapValue_ofId, Algebra.ofId_self, AlgHom.mapValue_id,
    MonoidHom.id_apply, pointsMap, mapDomain_mapValue_apply] using
    hqt (AlgHom.mapValue f.ofConv t)

end BialgHom
