/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Scalar.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.KernelCover

/-!
# The scalars `μ₂ ⟶ Spin(q)`

Let `q` be a nondegenerate quadratic form on `R^n`, over any commutative ring `R`. The Clifford norm
of the scalar `c` in `GSpin(q)` is `c²`, so the scalars in `Spin(q)` are the square roots of unity.
This file constructs the resulting morphism of group schemes `μ₂ ⟶ Spin(q)`, the restriction of
`𝔾_m ⟶ GSpin(q)`. It is the kernel of the action of `Spin(q)` on the vectors, which is proved in
`TauCeti.Algebra.AlgebraicGroup.GeneralSpin.SpinVectorAction`.

## Main declarations

* `TauCeti.GeneralSpin.spinScalarMap`, `TauCeti.GeneralSpin.spinScalar`: the coordinate morphism and
  the morphism of group schemes `μ₂ ⟶ Spin(q)`.
* `TauCeti.GeneralSpin.coe_spinPointsMulEquiv_mapDomain_spinScalarMap`: its description on points.
* `TauCeti.GeneralSpin.isIso_spinScalar_of_le_one`: `Spin(q) = μ₂` in rank at most one.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for `μ₂` as the kernel of
  `Spin(q) → SO(q)`.
-/

public section

open CategoryTheory CliffordAlgebra WithConv
open QuadraticForm (baseChangeForm IsDiscrNondegenerate)

namespace TauCeti.GeneralSpin

universe u w

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (hq : IsDiscrNondegenerate q) (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- **The coordinate morphism `O(Spin(q)) ⟶ O(μ₂)`** of the scalars. -/
noncomputable def spinScalarMap :
    spinCoordinateHopfAlgebra hq b ⟶
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))) :=
  MultiplicativeGroup.rootsOfUnityToKernel (normMap hq b) (scalarMap b) (scalarMap_normMap_T b hq)

/-- The coordinate morphism of `μ₂ ⟶ Spin(q)` is the restriction of the scalars of `GSpin(q)` to the
kernel of the Clifford norm. -/
theorem spinScalarMap_def :
    spinScalarMap hq b = MultiplicativeGroup.rootsOfUnityToKernel (normMap hq b) (scalarMap b)
      (scalarMap_normMap_T b hq) :=
  (rfl)

/-- **The scalars `μ₂ ⟶ Spin(q)`**, a morphism of group schemes over `R`. -/
noncomputable def spinScalar :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))))) ⟶
      spinGroupScheme hq b :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinScalarMap hq b).op

/-- The morphism `μ₂ ⟶ Spin(q)` is the image under `hopfSpec` of its coordinate morphism. -/
theorem spinScalar_def :
    spinScalar hq b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinScalarMap hq b).op :=
  (rfl)

/-- **The scalars `μ₂ ⟶ Spin(q)` on points** with values in an `R`-algebra in any universe: a square
root of unity `ζ` goes to the scalar `ζ` of `C(q_A)`. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem coe_spinPointsMulEquiv_mapDomain_spinScalarMap {A : Type w} [CommRing A] [Algebra R A]
    (ζ : rootsOfUnity 2 A) :
    (spinPointsMulEquiv hq b A (BialgHom.mapDomain (spinScalarMap hq b).hom
        ((RootsOfUnityGroup.pointsMulEquiv 2).symm ζ)) : (CliffordAlgebra (baseChangeForm q A))ˣ) =
      Units.map (algebraMap A (CliffordAlgebra (baseChangeForm q A)) :
        A →* CliffordAlgebra (baseChangeForm q A)) ζ := by
  rw [coe_spinPointsMulEquiv, CommHopfAlgCat.coe_quotientPointsHom, spinScalarMap_def,
    MultiplicativeGroup.mapDomain_mkQuotient_mapDomain_rootsOfUnityToKernel,
    pointsMulEquiv_pointsHom_scalarMap]
  exact Units.ext (coe_scalarSpecialCliffordGroup _)

/-- **`Spin(q) = μ₂` in rank at most one**: the scalars `μ₂ ⟶ Spin(q)` are an isomorphism of group
schemes. -/
theorem isIso_spinScalar_of_le_one (hn : n ≤ 1) : IsIso (spinScalar hq b) := by
  have : IsIso (spinScalarMap hq b) :=
    MultiplicativeGroup.isIso_rootsOfUnityToKernel _ _ _
      (fun _ _ _ ↦ pointsHom_scalarMap_injective b) fun _ _ _ ↦
        pointsHom_scalarMap_surjective_of_le_one b hn
  rw [spinScalar_def]
  infer_instance

end TauCeti.GeneralSpin
