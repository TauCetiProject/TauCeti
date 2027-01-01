/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Continuous.GFinite.Algebraic
public import TauCeti.RepresentationTheory.LieHom
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The adjoint action on the complexified Lie algebra

For a real Lie group `G` with Lie algebra `𝔤₀`, the adjoint action extends complex-linearly to the
complexified Lie algebra `𝔤 = ℂ ⊗ 𝔤₀`. This is the action of `G`, and of its subgroups `K`, on `𝔤`
that appears in the definition of a `(𝔤, K)`-module (`TauCeti.GKModule`).

## Main definitions

* `TauCeti.Lie.complexAd I G`: the representation of `G` on `ℂ ⊗[ℝ] GroupLieAlgebra I G`, which is
  by Lie algebra endomorphisms (`TauCeti.Lie.instIsLieActionComplexAd`).

## Main results

* `TauCeti.Lie.complexAd_eq_baseChange`: `complexAd` as a representation obtained by extension of
  scalars.
* `TauCeti.Lie.toLieHom_complexAd`: `g` acts by the extension of scalars of the automorphism
  `tangentAd g` of `𝔤₀`.
* `TauCeti.Lie.instIsTrivialComplexAd`: a commutative Lie group acts trivially.
* `TauCeti.Lie.isContinuousGFinite_complexAd_comp`: the action is continuous, also along a
  continuous homomorphism `K → G`.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped ContDiff Manifold TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- The **complexified adjoint representation** of a real Lie group `G`, on `ℂ ⊗ Lie G`: the
extension of scalars of the adjoint representation. -/
-- The module structure is written as that of the Lie algebra `ℂ ⊗ Lie G`, so that unification finds
-- the Lie algebra from the representation in `Representation.IsLieAction` and `GKModule`.
def complexAd : @Representation ℂ G (ℂ ⊗[ℝ] GroupLieAlgebra I G) _ _
    LieRing.toAddCommGroup.toAddCommMonoid LieAlgebra.toModule :=
  Representation.baseChange ℂ (adjointRepresentation ℝ I G)

variable (I G) in
/-- The complexified adjoint representation is the extension of scalars of the adjoint
representation. -/
theorem complexAd_eq_baseChange :
    complexAd I G = Representation.baseChange ℂ (adjointRepresentation ℝ I G) :=
  (rfl)

@[simp]
theorem complexAd_tmul (g : G) (c : ℂ) (Y : GroupLieAlgebra I G) :
    complexAd I G g (c ⊗ₜ Y) = c ⊗ₜ[ℝ] tangentAd (I := I) g Y :=
  (LinearMap.congr_fun (Representation.baseChange_apply (adjointRepresentation ℝ I G) g) _).trans <|
    (LinearMap.baseChange_tmul ..).trans <| by
      rw [adjointRepresentation_apply, tangentAd_apply]

/-- The complexified adjoint representation acts by the extensions of scalars of the adjoint
automorphisms, as an equality of values. -/
theorem complexAd_apply (g : G) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    complexAd I G g X = (tangentAd (I := I) g).baseChange ℂ X := by
  induction X with
  | tmul c Y => rw [complexAd_tmul, LieEquiv.baseChange_tmul]
  | add X Y hX hY => rw [map_add, map_add, hX, hY]

/-- The complexified adjoint representation acts by Lie algebra endomorphisms. -/
instance instIsLieActionComplexAd : (complexAd I G).IsLieAction :=
  .of_lieHom (fun g ↦ (tangentAd (I := I) g).toLieHom.baseChange ℂ) fun g x ↦ by
    induction x with
    | tmul c Y => rw [complexAd_tmul, LieHom.baseChange_tmul, LieEquiv.coe_toLieHom]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The complexified adjoint representation acts by the extensions of scalars of the adjoint
automorphisms. -/
theorem toLieHom_complexAd (g : G) :
    (complexAd I G).toLieHom g = (tangentAd (I := I) g).toLieHom.baseChange ℂ :=
  LieHom.baseChange_ext fun Y ↦ by
    rw [Representation.toLieHom_apply, complexAd_tmul, LieHom.baseChange_tmul,
      LieEquiv.coe_toLieHom]

/-- The complexified adjoint representation extends the adjoint action along the inclusion
`Lie G → ℂ ⊗ Lie G`. -/
theorem toLieHom_complexAd_includeRight (g : G) (Y : GroupLieAlgebra I G) :
    (complexAd I G).toLieHom g (LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ Y) =
      LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ (tangentAd (I := I) g Y) := by
  simp only [Representation.toLieHom_apply, LieAlgebra.includeRight_apply, complexAd_tmul]

/-- The complexified adjoint representation of a commutative Lie group is trivial. -/
instance instIsTrivialComplexAd [IsMulCommutative G] : (complexAd I G).IsTrivial :=
  Representation.IsTrivial.baseChange (adjointRepresentation ℝ I G)

/-- The complexified adjoint representation of `G`, restricted along a continuous homomorphism
`j : K → G`, is a continuous locally finite representation of `K`. -/
theorem isContinuousGFinite_complexAd_comp [FiniteDimensional ℝ E] {K : Type*}
    [TopologicalSpace K] [Monoid K] {j : K →* G} (hj : Continuous j) :
    Representation.IsContinuousGFinite ((complexAd I G).comp j) where
  isGFinite x := by
    have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
    exact .of_finiteDimensional _
  continuous_dual_apply f x := by
    have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
    induction x with
    | tmul c X =>
      have h : Continuous (f.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ (GroupLieAlgebra I G) c) :=
        LinearMap.continuous_of_finiteDimensional _
      refine (h.comp (X.continuous_adjointContinuousLinearMap_apply.comp hj)).congr fun g ↦ ?_
      simp only [Function.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        TensorProduct.mk_apply, MonoidHom.comp_apply, complexAd_tmul, tangentAd_apply]
    | add x y hx hy => simp only [map_add]; exact hx.add hy

end TauCeti.Lie
