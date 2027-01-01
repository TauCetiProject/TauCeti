/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation

/-!
# Conjugating a centralizer

Let `G` be an affine group over a commutative ring `R` and let `g` be a point of `G(R)`. The
centralizer of the conjugate by `g` of a homomorphism `L → G` is the conjugate by `g` of its
centralizer. In particular `Z_G(gLg⁻¹) = g Z_G(L) g⁻¹` for a closed subgroup `L` of `G`.

## Main results

* `BialgHom.centralizerHopfIdeal_comp_pointConjugationBialgEquiv`: the centralizer of a conjugate
  homomorphism.
* `TauCeti.HopfIdeal.centralizerHopfIdeal_mkBialgHom_conjugate`: the centralizer of a conjugate
  closed subgroup.
* `TauCeti.HopfIdeal.conj_mem_centralizerPoints_conjugate_iff`: its rational points.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §1.k.
-/

public section

open WithConv TauCeti

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The centralizer of the conjugate by `g` of a homomorphism `L → G` is the conjugate by `g` of its
centralizer. -/
theorem BialgHom.centralizerHopfIdeal_comp_pointConjugationBialgEquiv {C : Type*} [CommRing C]
    [Bialgebra R C] [Module.Projective R C] (π : H →ₐc[R] C) (g : WithConv (H →ₐ[R] R)) :
    centralizerHopfIdeal (π.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom) =
      (centralizerHopfIdeal π).conjugate g :=
  HopfIdeal.eq_conjugate_of_forall_mem_iff g fun A x ↦ by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
      ← HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
    exact centralizerHopfIdeal_comp_le_ker_iff _
      (HopfAlgebra.pointConjugationBialgEquiv_surjective g) π x

namespace TauCeti.HopfIdeal

/-- **The centralizer of a conjugate is the conjugate of the centralizer.** -/
theorem centralizerHopfIdeal_mkBialgHom_conjugate (J : HopfIdeal R H)
    [Module.Projective R (H ⧸ J.toIdeal)] (g : WithConv (H →ₐ[R] R))
    [Module.Projective R (H ⧸ (J.conjugate g).toIdeal)] :
    BialgHom.centralizerHopfIdeal
        (Bialgebra.Quotient.mkBialgHom (R := R) (J.conjugate g).toIdeal) =
      (BialgHom.centralizerHopfIdeal (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal)).conjugate
        g := by
  let e := J.quotientConjugationEquiv (J.conjugate g) g rfl
  rw [← BialgHom.centralizerHopfIdeal_comp_pointConjugationBialgEquiv,
    ← quotientConjugationEquiv_toBialgHom_comp_mkBialgHom J _ g rfl]
  exact (BialgHom.centralizerHopfIdeal_comp_eq_of_isPure _ e.toBialgHom
    e.toAlgEquiv.toLinearEquiv.isPure).symm

/-- A rational point `x` centralizes `L` exactly when `g x g⁻¹` centralizes `g L g⁻¹`. -/
@[simp]
theorem conj_mem_centralizerPoints_conjugate_iff {J : HopfIdeal R H}
    {g x : WithConv (H →ₐ[R] R)} :
    g * x * g⁻¹ ∈ (J.conjugate g).centralizerPoints ↔ x ∈ J.centralizerPoints := by
  simp only [mem_centralizerPoints_iff, mem_conjugate, map_sub,
    HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_apply,
    HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv]
  refine ⟨fun h y ↦ ?_, fun h y ↦ h _⟩
  simpa only [HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv] using
    h (HopfAlgebra.pointConjugationAlgHom g⁻¹ y)

end TauCeti.HopfIdeal
