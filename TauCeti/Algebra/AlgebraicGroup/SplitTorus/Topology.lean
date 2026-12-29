/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.BaseChange
public import TauCeti.LinearAlgebra.Basis.IntegralCharacter
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# The point topology on a split torus

Let `A` be a commutative topological `R`-algebra. The points of the split torus `𝔾ₘ^σ` with values
in `A` are the families `σ → Aˣ` (`TauCeti.SplitTorus.pointsMulEquiv`). This file shows that the
point topology is the product topology, for the units topology on each factor `Aˣ`. The index type
`σ` may be infinite: every character involves only finitely many coordinates.

## Main declarations

* `TauCeti.DiagonalizableGroup.continuous_pointsMulEquiv_apply`: the value of a point of a
  diagonalizable group at a character depends continuously on the point.
* `TauCeti.SplitTorus.pointsContinuousMulEquiv`: the points of `𝔾ₘ^σ` with the point topology are
  isomorphic, as a topological group, to `σ → Aˣ`.
* `TauCeti.SplitTorus.isHomeomorph_pointsMulEquiv_trans_charEquiv`: for a split torus whose
  character group is a lattice with a basis, the coordinates of a point in this basis are a
  homeomorphism.
* `TauCeti.SplitTorus.isHomeomorph_pointsMulEquivOfSplitting`: the coordinates of the points of a
  group that a splitting defines are a homeomorphism.
-/

public section

open WithConv TauCeti.PointTopology
open scoped TensorProduct

/-- The value of a point of a diagonalizable group `D(G)` at a character `g` of the group depends
continuously on the point, for the point topology and the units topology. -/
@[fun_prop]
theorem TauCeti.DiagonalizableGroup.continuous_pointsMulEquiv_apply {R A G : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A] [TopologicalSpace A] [CommGroup G] (g : G) :
    Continuous fun x : WithConv (MonoidAlgebra R G →ₐ[R] A) ↦ pointsMulEquiv x g :=
  (GroupLike.continuous_characterValue (A := A) (⟨.single g 1,
    MonoidAlgebra.isGroupLikeElem_single_one _⟩ : GroupLike R (MonoidAlgebra R G))).congr
      fun x ↦ Units.ext (by simp)

namespace TauCeti.SplitTorus

variable {R σ A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalSemiring A]

variable (R σ A) in
/-- The points of the split torus `𝔾ₘ^σ` with values in `A`, with the point topology, are isomorphic
as a topological group to the families `σ → Aˣ`, where `Aˣ` has the units topology. The underlying
group isomorphism is `pointsMulEquiv`. -/
noncomputable def pointsContinuousMulEquiv :
    WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] A) ≃ₜ* (σ → Aˣ) where
  toMulEquiv := pointsMulEquiv
  continuous_toFun := continuous_pi fun i ↦
    -- The coordinate at `i` is the value of the character `Finsupp.single i 1`.
    (DiagonalizableGroup.continuous_pointsMulEquiv_apply (.ofAdd (.single i 1))).congr fun f ↦
      Units.ext (by simp)
  continuous_invFun := by
    refine continuous_withConv_iff.2 fun a ↦ ?_
    simp only [MulEquiv.invFun_eq_symm, pointsMulEquiv_symm_apply]
    induction a using MonoidAlgebra.induction_on with
    | of m =>
      obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
      simp only [MonoidAlgebra.of_apply, DiagonalizableGroup.point_single_one,
        freeAbelianCharEquiv_symm_apply_ofAdd]
      exact Units.continuous_val.comp <|
        continuous_finsetProd _ fun i _ ↦ (continuous_apply i).zpow _
    | add a b ha hb => simpa only [map_add] using! ha.add hb
    | smul r a ha => simpa only [map_smul] using! ha.const_smul r

/-- The underlying group isomorphism of `pointsContinuousMulEquiv` is `pointsMulEquiv`. -/
@[simp]
theorem coe_pointsContinuousMulEquiv :
    (pointsContinuousMulEquiv R σ A :
      WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] A) ≃* (σ → Aˣ)) =
      pointsMulEquiv :=
  (rfl)

/-- The forward map of `pointsContinuousMulEquiv` is `pointsMulEquiv`. -/
@[simp]
theorem pointsContinuousMulEquiv_apply
    (f : WithConv (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)) →ₐ[R] A)) :
    pointsContinuousMulEquiv R σ A f = pointsMulEquiv f :=
  (rfl)

/-- The inverse map of `pointsContinuousMulEquiv` is the inverse of `pointsMulEquiv`. -/
@[simp]
theorem pointsContinuousMulEquiv_symm_apply (u : σ → Aˣ) :
    (pointsContinuousMulEquiv R σ A).symm u = (pointsMulEquiv (R := R)).symm u :=
  (rfl)

/-- For the split torus whose character group is a lattice `Y` with a basis `v` indexed by `S`, the
isomorphism of the points with `S → Aˣ` that evaluates a point on the basis is a homeomorphism for
the point topology and the units topology. -/
theorem isHomeomorph_pointsMulEquiv_trans_charEquiv {Y S : Type*} [AddCommGroup Y]
    (v : Module.Basis S ℤ Y) :
    IsHomeomorph ((DiagonalizableGroup.pointsMulEquiv (R := R) (A := A)).trans
      (v.charEquiv Aˣ)) := by
  -- The coordinates of the lattice identify this torus with the standard split torus.
  convert ((MonoidAlgebra.domCongrBialgEquiv R R
    v.repr.symm.toAddEquiv.toMultiplicative).mapDomainContinuousMulEquiv.trans
      (pointsContinuousMulEquiv R S A)).toHomeomorph.isHomeomorph using 1
  ext x s
  simp

/-- Let `e` be a splitting of `G = Spec H` over `K`. For a topological `K`-algebra `A`, the
coordinates of the points of `G` in `A` that `e` defines are a homeomorphism for the point topology
and the units topology. -/
theorem isHomeomorph_pointsMulEquivOfSplitting {K H : Type*} [CommSemiring K] [Algebra R K]
    [Algebra K A] [IsScalarTower R K A] [Semiring H] [Bialgebra R H]
    (e : MonoidAlgebra K (Multiplicative (σ →₀ ℤ)) ≃ₐc[K] K ⊗[R] H) :
    IsHomeomorph (pointsMulEquivOfSplitting A e) := by
  convert ((baseChangePointsContinuousMulEquiv (K := K)).trans <|
    e.mapDomainContinuousMulEquiv.trans <|
      pointsContinuousMulEquiv K σ A).toHomeomorph.isHomeomorph using 1
  ext x i
  simp

end TauCeti.SplitTorus
