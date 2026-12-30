/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints.Conjugacy
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Detecting Weyl transformations over an extension algebra

Let `D(X)` be a reduced closed diagonalizable subgroup of a finite type group
over an algebraically closed field. A prescribed automorphism of `X` belongs
to the rational Weyl group if conjugation realizes it on all points of `D(X)`
over a single nonzero extension algebra.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup

namespace BialgHom

/-- If conjugation by `g` over `R` has the effect of precomposition with `w` on
all points of `D(X)` over `R`, then `w` belongs to the Weyl group over `k`. -/
theorem mem_weylGroup_of_conj_mapDomain_eq
    {k H X R : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommGroup X] [IsReduced (MonoidAlgebra k X)]
    [CommSemiring R] [Algebra k R] [Nontrivial R]
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (w : MulAut X) (g : WithConv (H →ₐ[k] R))
    (h : ∀ t, g * π.mapDomain t * g⁻¹ = π.mapDomain (pointsMap w.toMonoidHom t)) :
    w ∈ weylGroup π hπ := by
  obtain ⟨q, _, hq⟩ := g.exists_specialization_conj (K := k)
  simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at hq
  have hqt (t : WithConv (MonoidAlgebra k X →ₐ[k] k)) :
      q * π.mapDomain t = π.mapDomain (pointsMap w.toMonoidHom t) * q := by
    refine mul_inv_eq_iff_eq_mul.mp (hq _ _ ?_)
    simpa only [pointsMap, mapDomain_mapValue_apply] using
      h (AlgHom.mapValue (Algebra.ofId k R) t)
  have := Algebra.FiniteType.of_surjective π.toAlgHom hπ
  have sep {x y : WithConv (H →ₐ[k] MonoidAlgebra k X)}
      (he : ∀ f : MonoidAlgebra k X →ₐ[k] k, AlgHom.mapValue f x = AlgHom.mapValue f y) :
      x = y := by
    apply WithConv.ofConv_injective
    refine AlgHom.ext fun z ↦ eq_of_forall_algHom_apply_eq (k := k) (K := k) fun f ↦ ?_
    have hf := he f
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply] at hf
    simpa only [AlgHom.comp_apply] using DFunLike.congr_fun (WithConv.toConv_injective hf) z
  refine (mem_weylGroup_iff_exists_conjugatesBy π hπ).mpr ⟨q, ?_⟩
  rw [conjugatesBy_iff]
  intro t
  rw [Subsingleton.elim (IsScalarTower.toAlgHom k k (MonoidAlgebra k X)) (Algebra.ofId k _)]
  refine sep fun f ↦ ?_
  simpa only [map_mul, AlgHom.mapValue_mapValue_ofId, Algebra.ofId_self, AlgHom.mapValue_id,
    MonoidHom.id_apply, pointsMap, mapDomain_mapValue_apply] using
    hqt (AlgHom.mapValue f t)

end BialgHom
