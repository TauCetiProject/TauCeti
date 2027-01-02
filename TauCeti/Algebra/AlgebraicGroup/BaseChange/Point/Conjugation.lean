/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation

/-!
# Conjugation by a base-changed point

Let `G = Spec H` be an affine group over `R`, let `g` be an `R`-point of `G`, and let `S` be a
commutative `R`-algebra. Conjugation by the extended point `AlgHom.pointsBaseChange S g` of `G_S` is
the base change of conjugation by `g`. So the base change of the conjugate `g N g⁻¹` of a closed
subgroup `N` of `G` is the conjugate of `N_S` by the extended point. The analogous statements for
translations are in `TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation`.

## Main results

* `TauCeti.HopfAlgebra.pointConjugationAlgHom_pointsBaseChange`: the coordinate map of conjugation
  by `g` over `S` is the base change of the one over `R`.
* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_conjugate`: base change of closed subgroups commutes
  with conjugation by a point.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H] [HopfAlgebra R H]

/-- **Conjugation by a base-changed point is the base change of conjugation by the point.** -/
theorem pointConjugationAlgHom_pointsBaseChange (g : WithConv (H →ₐ[R] R)) :
    pointConjugationAlgHom (AlgHom.pointsBaseChange S g) =
      Algebra.TensorProduct.map (AlgHom.id S S) (pointConjugationAlgHom g) := by
  let e := AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := S ⊗[R] H)
  let i : WithConv (H →ₐ[R] S ⊗[R] H) := toConv Algebra.TensorProduct.includeRight
  -- The three factors of the universal conjugate come from points of `G` over `S ⊗[R] H`.
  have hg : AlgHom.mapValue (H := S ⊗[R] H) (Algebra.ofId S (S ⊗[R] H))
      (AlgHom.pointsBaseChange S g) =
        e (AlgHom.mapValue (H := H) (Algebra.ofId R (S ⊗[R] H)) g) := by
    apply WithConv.ext
    ext h
    simp only [e, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.mapValue_apply,
      ofConv_toConv, Algebra.TensorProduct.includeRight_apply, AlgHom.pointsBaseChange_apply_tmul,
      AlgHom.baseChangePointsMulEquiv_apply_tmul, one_mul, one_smul, Algebra.ofId_apply,
      ← IsScalarTower.algebraMap_apply]
  have hi : toConv (AlgHom.id S (S ⊗[R] H)) = e i := by
    apply WithConv.ext
    ext h
    simp [e, i]
  apply WithConv.toConv_injective
  rw [toConv_pointConjugationAlgHom, hg, hi, ← map_inv, ← map_mul, ← map_mul,
    ← comp_pointConjugationAlgHom]
  apply WithConv.ext
  ext h
  simp [e, i]

/-- On pure tensors, conjugation by a base-changed point is conjugation in the second factor. -/
@[simp]
theorem pointConjugationAlgHom_pointsBaseChange_tmul (g : WithConv (H →ₐ[R] R)) (s : S) (h : H) :
    pointConjugationAlgHom (AlgHom.pointsBaseChange S g) (s ⊗ₜ[R] h) =
      s ⊗ₜ[R] pointConjugationAlgHom g h := by
  rw [pointConjugationAlgHom_pointsBaseChange, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

end TauCeti.HopfAlgebra

namespace TauCeti.CommHopfAlgCat

universe u v w

/-- **Base change of closed subgroups commutes with conjugation.** The base change to `S` of the
conjugate by `g ∈ G(R)` of the closed subgroup cut out by `I` is the conjugate of its base change by
the extended point. -/
@[simp]
theorem baseChangeHopfIdeal_conjugate {R : Type u} {S : Type w} [CommRing R] [CommRing S]
    [Algebra R S] {H : _root_.CommHopfAlgCat.{v} R} (I : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) :
    baseChangeHopfIdeal (K := S) (I.conjugate g) =
      (baseChangeHopfIdeal (K := S) I).conjugate (AlgHom.pointsBaseChange S g) := by
  rw [HopfIdeal.conjugate_eq_comapOfSurjective]
  -- conjugation by `g`, bundled by `CommHopfAlgCat.ofHom`, has the same underlying homomorphism by
  -- definition (`CommHopfAlgCat.hom_ofHom`)
  refine (baseChangeHopfIdeal_comapOfSurjective (K := S) I
    (_root_.CommHopfAlgCat.ofHom (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom)
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g)).trans (HopfIdeal.ext fun y ↦ ?_)
  rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_conjugate,
    HopfAlgebra.pointConjugationAlgHom_pointsBaseChange]
  refine iff_of_eq (congrArg (· ∈ baseChangeHopfIdeal (K := S) I) ?_)
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    rw [baseChangeMap_apply_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom, BialgHom.coe_toAlgHom,
      _root_.CommHopfAlgCat.hom_ofHom]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti.CommHopfAlgCat
