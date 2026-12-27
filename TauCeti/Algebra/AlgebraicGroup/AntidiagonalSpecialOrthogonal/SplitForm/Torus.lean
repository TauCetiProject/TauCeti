/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.DiagonalTorus
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
public import TauCeti.LinearAlgebra.QuadraticForm.Split

/-!
# The diagonal torus of `ker(det) ⊆ O(q_l)` over every ring

Let `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` be the standard split form on `Rˡ`
(`TauCeti.QuadraticForm.splitForm`), over any commutative ring `R`, with no assumption on `2`.
With `n = l / 2`, the diagonal matrices

```text
diag(t₁, …, tₙ, (1), tₙ⁻¹, …, t₁⁻¹)
```

(the middle entry `1` only for odd `l`) preserve `q_l`, since each hyperbolic pair
`x_i x_{l-1-i}` is multiplied by `t_i t_i⁻¹ = 1`, and have determinant one. So the rank-`n` split
torus embeds in the determinant-one subgroup scheme `ker(det) ⊆ O(q_l)`, which for odd `l` is the
special orthogonal group scheme `SO(q_l)` of the split form. Its diagonal entries are the
characters of the weights `TauCeti.AntidiagonalSpecialOrthogonal.diagonalTorusWeight` (`±εᵢ`, and
`0` in the middle), the same as for the diagonal torus of `SO_l^J`.

The coordinate morphism factors the general-linear weight torus through the quotient defining
`ker(det) ⊆ O(q_l)`; the needed vanishing is checked on the universal point of the torus.

## Main declarations

* `TauCeti.QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff`: the points of
  `ker(det) ⊆ O(q_l)` over an `R`-algebra `A` are the matrices of determinant one preserving `q_l`
  over `A`.

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `diagGL_torusCharacter_mem_detKernelPointsSubgroup_splitForm`: the diagonal matrix of a torus
  point lies in `ker(det) ⊆ O(q_l)`.
* `splitFormDiagonalTorusCoordinateMap`: the coordinate morphism of the diagonal torus of
  `ker(det) ⊆ O(q_l)`, with `mkQuotient_comp_splitFormDiagonalTorusCoordinateMap` and
  `splitFormDiagonalTorusCoordinateMap_surjective` (a closed subgroup over every ring).
* `detKernelPointsMulEquiv_splitFormDiagonalTorusPoints`: on points, `t` goes to
  `diag(t₁, …, tₙ, (1), tₙ⁻¹, …, t₁⁻¹)`.
* `splitFormDiagonalTorus`: the morphism of group schemes from the split torus.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the diagonal maximal tori of the
  orthogonal groups.
* B. Conrad, *Reductive group schemes*, Appendix C, for the special orthogonal group scheme of
  the standard split form over any ring.
* The construction follows
  `TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.DiagonalTorus`.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm splitForm_apply)

namespace TauCeti

universe u w

/-- A matrix lies in `ker(det) ⊆ O(q_l)` over an `R`-algebra `A` when it preserves `q_l` over `A`
and has determinant one. -/
theorem QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff {R : Type u} [CommRing R]
    {l : ℕ} {A : Type w} [CommRing A] [Algebra R A] (g : GL (Fin l) A) :
    g ∈ detKernelPointsSubgroup R l (splitForm R l) A ↔
      (∀ x, splitForm A l ((g : Matrix (Fin l) (Fin l) A) *ᵥ x) = splitForm A l x) ∧
        (g : Matrix (Fin l) (Fin l) A).det = 1 := by
  rw [mem_detKernelPointsSubgroup_iff, mem_pointsSubgroup_iff,
    QuadraticForm.baseChangeForm_splitForm]

namespace AntidiagonalSpecialOrthogonal

variable (R : Type u) [CommRing R] (l : ℕ)

/-- **The diagonal matrix of a torus point lies in `ker(det) ⊆ O(q_l)`**: the diagonal entries in
mirror-image positions are inverse to each other, so `q_l` is preserved, and their product is
`1`. -/
theorem diagGL_torusCharacter_mem_detKernelPointsSubgroup_splitForm {A : Type w} [CommRing A]
    [Algebra R A] (s : ULift.{u} (Fin (l / 2)) → Aˣ) :
    GeneralLinearGroup.diagonal (fun i ↦ torusCharacter s (diagonalTorusWeight.{u} l i)) ∈
      QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) A := by
  refine (QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff _).mpr ⟨fun z ↦ ?_, ?_⟩
  · rw [splitForm_apply, splitForm_apply, GeneralLinearGroup.coe_diagonal_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mulVec_diagonal]
    split_ifs
    · linear_combination (z i * z i.rev) * torusCharacter_diagonalTorusWeight_mul_rev s i
    · rfl
  · rw [GeneralLinearGroup.coe_diagonal_apply, det_diagonal,
      prod_torusCharacter_diagonalTorusWeight]

/-- The general-linear weight torus of `diagonalTorusWeight` kills the Hopf ideal of
`ker(det) ⊆ O(q_l)`. -/
theorem detKernelHopfIdeal_splitForm_toIdeal_le_ker_weightTorusCoordinateMap :
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l)).toIdeal ≤
      RingHom.ker (GeneralLinear.weightTorusCoordinateMap
        (R := R) (diagonalTorusWeight.{u} l)).hom.toAlgHom.toRingHom := by
  rw [← GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker,
    ← GeneralLinear.pointsMulEquiv_apply,
    QuadraticOrthogonal.hopfIdealPointsSubgroup_detKernelHopfIdeal]
  -- The coordinate morphism is the image of the universal point of the torus.
  have h := GeneralLinear.pointsMulEquiv_mapPointsFunctor_weightTorusCoordinateMap
    (R := R) (diagonalTorusWeight.{u} l) (CommAlgCat.of R _) (toConv (AlgHom.id R _))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, WithConv.ofConv_toConv, AlgHom.id_comp] at h
  rw [h]
  exact diagGL_torusCharacter_mem_detKernelPointsSubgroup_splitForm R l _

/-- **The coordinate morphism of the diagonal torus of `ker(det) ⊆ O(q_l)`**, over every
commutative ring: the general-linear weight torus of `diagonalTorusWeight`, factored through the
quotient defining `ker(det) ⊆ O(q_l)`. Its direction is opposite to the represented group-scheme
morphism. -/
noncomputable def splitFormDiagonalTorusCoordinateMap :
    QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l) ⟶
      (DiagonalizableGroup.coordinateRing R
        (SplitTorus.characterGroup (ULift.{u} (Fin (l / 2))))).obj :=
  CommHopfAlgCat.liftQuotient (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))
    (GeneralLinear.weightTorusCoordinateMap (diagonalTorusWeight l))
    (detKernelHopfIdeal_splitForm_toIdeal_le_ker_weightTorusCoordinateMap R l)

/-- Restricting from `GL_l` to `ker(det) ⊆ O(q_l)` and then to the diagonal torus is the
general-linear weight torus of `diagonalTorusWeight`. -/
@[simp]
theorem mkQuotient_comp_splitFormDiagonalTorusCoordinateMap :
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
        (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l)) ≫
        splitFormDiagonalTorusCoordinateMap R l =
      GeneralLinear.weightTorusCoordinateMap (diagonalTorusWeight l) :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- **The diagonal torus is a closed subgroup of `ker(det) ⊆ O(q_l)`**: its coordinate morphism
is surjective over every commutative base ring. -/
theorem splitFormDiagonalTorusCoordinateMap_surjective :
    Function.Surjective (splitFormDiagonalTorusCoordinateMap R l).hom :=
  CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _
    (GeneralLinear.weightTorusCoordinateMap_surjective _ span_range_diagonalTorusWeight_eq_top)

/-- The diagonal-torus homomorphism of `ker(det) ⊆ O(q_l)` on `A`-points: the component at `A`
of the point map of `splitFormDiagonalTorusCoordinateMap`. -/
noncomputable def splitFormDiagonalTorusPoints (A : Type w) [CommRing A] [Algebra R A] :
    WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (l / 2)) →₀ ℤ)) →ₐ[R] A) →*
      WithConv (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l) →ₐ[R] A) :=
  ((CommHopfAlgCat.Hom.mapPointsFunctor (splitFormDiagonalTorusCoordinateMap R l)).app
    (CommAlgCat.of R A)).hom

/-- `splitFormDiagonalTorusPoints` is the component of the point map of
`splitFormDiagonalTorusCoordinateMap`. -/
theorem splitFormDiagonalTorusPoints_apply (A : Type w) [CommRing A] [Algebra R A]
    (p : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (l / 2)) →₀ ℤ)) →ₐ[R] A)) :
    splitFormDiagonalTorusPoints R l A p =
      (CommHopfAlgCat.Hom.mapPointsFunctor (splitFormDiagonalTorusCoordinateMap R l)).app
        (CommAlgCat.of R A) p :=
  (rfl)

/-- **The diagonal torus of `ker(det) ⊆ O(q_l)` on points.** A point `t` of the split torus goes
to the diagonal matrix whose `i`-th entry is the character of `diagonalTorusWeight l i`:
`diag(t₁, …, tₙ, (1), tₙ⁻¹, …, t₁⁻¹)`. -/
theorem detKernelPointsMulEquiv_splitFormDiagonalTorusPoints (A : Type w) [CommRing A]
    [Algebra R A]
    (p : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (l / 2)) →₀ ℤ)) →ₐ[R] A)) :
    (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A
        (splitFormDiagonalTorusPoints R l A p) : GL (Fin l) A) =
      GeneralLinearGroup.diagonal fun i ↦ torusCharacter (SplitTorus.pointsMulEquiv p)
          (diagonalTorusWeight l i) := by
  have hquot := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))
    (splitFormDiagonalTorusCoordinateMap R l)
    (GeneralLinear.weightTorusCoordinateMap (diagonalTorusWeight l))
    (mkQuotient_comp_splitFormDiagonalTorusCoordinateMap R l) (CommAlgCat.of R A) p
  rw [← QuadraticOrthogonal.detKernelPointsMulEquiv_coe, splitFormDiagonalTorusPoints_apply,
    ← hquot]
  exact GeneralLinear.pointsMulEquiv_mapPointsFunctor_weightTorusCoordinateMap _
    (CommAlgCat.of R A) p

/-- **The diagonal torus of `ker(det) ⊆ O(q_l)`** as a group-scheme morphism from the rank-`l / 2`
split torus, over every commutative ring; for odd `l` the target is `SO(q_l)`. -/
noncomputable def splitFormDiagonalTorus :
    SplitTorus.groupScheme R (ULift.{u} (Fin (l / 2))) ⟶
      QuadraticOrthogonal.detKernelGroupScheme R l (splitForm R l) :=
  eqToHom
      (DiagonalizableGroup.groupScheme_def R
        (SplitTorus.characterGroup (ULift.{u} (Fin (l / 2))))) ≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
      (splitFormDiagonalTorusCoordinateMap R l).op

/-- The diagonal torus is relative spectrum applied contravariantly to its coordinate morphism. -/
theorem splitFormDiagonalTorus_def :
    splitFormDiagonalTorus R l =
      eqToHom
          (DiagonalizableGroup.groupScheme_def R
            (SplitTorus.characterGroup (ULift.{u} (Fin (l / 2))))) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (splitFormDiagonalTorusCoordinateMap R l).op :=
  (rfl)

end AntidiagonalSpecialOrthogonal

end TauCeti
