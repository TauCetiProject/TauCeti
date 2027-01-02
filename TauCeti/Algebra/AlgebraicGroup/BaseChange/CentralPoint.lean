/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Central points under base change

Let `H` be a bialgebra over `k`, let `K` be a commutative `k`-algebra, and let `A` be a
commutative `K`-algebra. The standard equivalence

```text
  (K ⊗[k] H →ₐ[K] A) ≃ (H →ₐ[k] A)
```

identifies universally central points on the two sides. The reverse implication uses the full
universal definition of centrality: a `k`-algebra map out of `A` gives its codomain the induced
`K`-algebra structure, so every test point before base change is also a test point after base
change.

## Main definitions

* `TauCeti.HopfAlgebra.centerPointsBaseChange`: base change of rational points as a homomorphism
  from the centre of a group to the centre of its base change.

## Main results

* `TauCeti.HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff`: the unbundled
  base-change equivalence preserves and reflects universal centrality.
* `TauCeti.HopfAlgebra.IsCentralPoint.pointsBaseChange`,
  `TauCeti.HopfAlgebra.isCentralPoint_pointsBaseChange_iff`: base change of a rational point
  preserves centrality, and reflects it for a flat group and an injective base change.
* `TauCeti.HopfAlgebra.IsCentralPoint.monoidAlgebraBaseChange`: base change preserves centrality of
  a homomorphism from a diagonalizable group.
* `BialgHom.isCentralPoint_monoidAlgebraBaseChange_iff`: centrality of a homomorphism from a
  diagonalizable group to a flat affine group can be tested after an injective base change.
* `TauCeti.CommHopfAlgCat.isCentralPoint_baseChangePointsMulEquiv_iff`: the corresponding
  statement for bundled commutative Hopf algebras and their functors of points.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d, 1.k, and 2.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapters 2 and 16.
-/

public section

open TensorProduct WithConv

namespace TauCeti

universe u v w x

namespace HopfAlgebra

variable {k : Type u} {K : Type w} {H : Type v} {A : Type x}
variable [CommRing k] [CommRing K] [Ring H] [CommRing A]
variable [Algebra k K] [_root_.Bialgebra k H]
variable [Algebra K A] [Algebra k A] [IsScalarTower k K A]

/-- Universal centrality is preserved and reflected by the base-change equivalence on points.

The equivalence is written in the restriction direction, from a point of `K ⊗[k] H` to a
point of `H`. -/
@[simp]
theorem isCentralPoint_baseChangePointsMulEquiv_symm_iff
    (g : WithConv (K ⊗[k] H →ₐ[K] A)) :
    IsCentralPoint
        ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm g) ↔
      IsCentralPoint g := by
  constructor
  · intro hg
    rw [isCentralPoint_def]
    intro B _ _ φ h
    let _ : Algebra k B := Algebra.compHom B (algebraMap k K)
    let _ : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq' rfl
    rw [commute_iff_eq]
    apply (AlgHom.baseChangePointsMulEquiv
      (k := k) (K := K) (A := H) (R := B)).symm.injective
    simp only [map_mul]
    rw [AlgHom.baseChangePointsMulEquiv_symm_mapValue]
    exact (hg.commute_mapValue (φ.restrictScalars k)
      ((AlgHom.baseChangePointsMulEquiv
        (k := k) (K := K) (A := H) (R := B)).symm h)).eq
  · intro hg
    rw [isCentralPoint_def]
    intro B _ _ φ h
    let _ : Algebra K B :=
      (φ.toRingHom.comp (algebraMap K A)).toAlgebra
    let _ : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply k K A]
      exact (φ.commutes r).symm
    let φK : A →ₐ[K] B :=
      { φ.toRingHom with
        commutes' := fun r ↦ by
          rw [RingHom.algebraMap_toAlgebra]
          rfl }
    rw [commute_iff_eq]
    apply (AlgHom.baseChangePointsMulEquiv
      (k := k) (K := K) (A := H) (R := B)).injective
    simp only [map_mul]
    have hφ : φK.restrictScalars k = φ := AlgHom.ext fun _ ↦ rfl
    rw [← hφ, ← AlgHom.mapValue_baseChangePointsMulEquiv φK]
    simpa only [MulEquiv.apply_symm_apply] using (hg.commute_mapValue φK
      (AlgHom.baseChangePointsMulEquiv
        (k := k) (K := K) (A := H) (R := B) h)).eq

/-- **Base change of a rational point preserves centrality.** -/
theorem IsCentralPoint.pointsBaseChange {H : Type v} [CommRing H] [_root_.Bialgebra k H]
    {g : WithConv (H →ₐ[k] k)} (hg : IsCentralPoint g) (K : Type w) [CommRing K] [Algebra k K] :
    IsCentralPoint (AlgHom.pointsBaseChange K g) := by
  rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← isCentralPoint_baseChangePointsMulEquiv_symm_iff, MulEquiv.symm_apply_apply]
  exact hg.mapValue _

/-- **Centrality of a rational point can be tested after an injective base change** `k → K`, for
instance an extension of fields, if the group is flat over `k`. -/
@[simp]
theorem isCentralPoint_pointsBaseChange_iff {H : Type v} [CommRing H] [_root_.Bialgebra k H]
    [Module.Flat k H] [FaithfulSMul k K] {g : WithConv (H →ₐ[k] k)} :
    IsCentralPoint (AlgHom.pointsBaseChange K g) ↔ IsCentralPoint g := by
  rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← isCentralPoint_baseChangePointsMulEquiv_symm_iff, MulEquiv.symm_apply_apply]
  exact isCentralPoint_mapValue_iff (FaithfulSMul.algebraMap_injective k K)

section Center

variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H] (K)

/-- **Base change of central points**: the restriction of `TauCeti.AlgHom.pointsBaseChange` to a
homomorphism from the centre of a group over `k` to the centre of its base change to `K`. -/
noncomputable def centerPointsBaseChange : center k H k →* center K (K ⊗[k] H) K :=
  ((AlgHom.pointsBaseChange K).comp (center k H k).subtype).codRestrict _
    fun z ↦ mem_center.2 ((mem_center.1 z.property).pointsBaseChange K)

@[simp]
theorem coe_centerPointsBaseChange (z : center k H k) :
    (centerPointsBaseChange K z : WithConv (K ⊗[k] H →ₐ[K] K)) = AlgHom.pointsBaseChange K z :=
  (rfl)

/-- Base change of central points is injective if `k → K` is. -/
theorem centerPointsBaseChange_injective [FaithfulSMul k K] :
    Function.Injective (centerPointsBaseChange (k := k) (H := H) K) := fun z z' h ↦
  Subtype.ext <| AlgHom.pointsBaseChange_injective K <| by
    simpa only [coe_centerPointsBaseChange] using congrArg Subtype.val h

end Center

/-- Restricting the base change to `K` of a homomorphism `D(X) → G`, as a point with values in
`K[X]`, to a point over `k` gives the homomorphism with its coefficients mapped to `K`. -/
theorem _root_.BialgHom.baseChangePointsMulEquiv_symm_monoidAlgebraBaseChange
    {k K H X : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring H]
    [_root_.Bialgebra k H] [CommMonoid X] (ν : H →ₐc[k] MonoidAlgebra k X) :
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := MonoidAlgebra K X)).symm
        (toConv (ν.monoidAlgebraBaseChange K).toAlgHom) =
      AlgHom.mapValue (MonoidAlgebra.mapAlgHom X (Algebra.ofId k K)) (toConv ν.toAlgHom) :=
  ofConv_injective (AlgHom.ext fun x ↦ by simp [AlgHom.mapValue_apply])

variable (K) in
/-- **Base change of a central homomorphism `D(X) → G` is central.** -/
theorem IsCentralPoint.monoidAlgebraBaseChange {H : Type v} [Ring H] [_root_.Bialgebra k H]
    {X : Type*} [CommMonoid X] {ν : H →ₐc[k] MonoidAlgebra k X}
    (hν : IsCentralPoint (toConv ν.toAlgHom)) :
    IsCentralPoint (toConv (ν.monoidAlgebraBaseChange K).toAlgHom) := by
  rw [← isCentralPoint_baseChangePointsMulEquiv_symm_iff,
    ν.baseChangePointsMulEquiv_symm_monoidAlgebraBaseChange]
  exact hν.mapValue _

/-- **Centrality of a homomorphism `D(X) → G` can be tested after an injective base change**
`k → K`, for instance an extension of fields, if `G` is flat over `k`. -/
@[simp]
theorem _root_.BialgHom.isCentralPoint_monoidAlgebraBaseChange_iff {H : Type v} [CommRing H]
    [_root_.Bialgebra k H] [Module.Flat k H] {X : Type*} [CommMonoid X] [FaithfulSMul k K]
    (ν : H →ₐc[k] MonoidAlgebra k X) :
    IsCentralPoint (toConv (ν.monoidAlgebraBaseChange K).toAlgHom) ↔
      IsCentralPoint (toConv ν.toAlgHom) := by
  have hφ : Function.Injective (MonoidAlgebra.mapAlgHom X (Algebra.ofId k K)) :=
    MonoidAlgebra.mapAlgHom_injective (FaithfulSMul.algebraMap_injective k K)
  rw [← isCentralPoint_baseChangePointsMulEquiv_symm_iff,
    ν.baseChangePointsMulEquiv_symm_monoidAlgebraBaseChange, isCentralPoint_mapValue_iff hφ]

end HopfAlgebra

namespace CommHopfAlgCat

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]

/-- The bundled base-change equivalence on points preserves and reflects universal centrality. -/
@[simp]
theorem isCentralPoint_baseChangePointsMulEquiv_iff
    (H : _root_.CommHopfAlgCat.{v} k) (A : CommAlgCat.{x} K)
    (g : HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A) :
    HopfAlgebra.IsCentralPoint (baseChangePointsMulEquiv (K := K) A H g) ↔
      HopfAlgebra.IsCentralPoint g := by
  let _ : Algebra k A := Algebra.compHom A (algebraMap k K)
  let _ : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  have he : baseChangePointsMulEquiv (K := K) A H g =
      (AlgHom.baseChangePointsMulEquiv
        (k := k) (K := K) (A := H) (R := A)).symm g := by
    apply WithConv.ext
    ext h
    rw [baseChangePointsMulEquiv_apply_apply,
      AlgHom.baseChangePointsMulEquiv_symm_apply]
  rw [he]
  exact HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff g

end CommHopfAlgCat

end TauCeti
