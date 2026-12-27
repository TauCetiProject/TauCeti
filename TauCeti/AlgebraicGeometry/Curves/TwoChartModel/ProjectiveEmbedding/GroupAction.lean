/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding.Automorphism
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Regular
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.BasePoint

/-!
# Algebraic group actions on the projective two-chart model

Let `F / k` be a function field, `z ∈ Fˣ` transcendental over `k` and `D = (z)_∞` its pole
divisor, and suppose that the section ring of `D` is generated in degree one, so that the
two-chart model `X` of `F` is a closed subscheme of the projective space `Proj (Sym_k L(D))`
(`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebra`). A `k`-automorphism `σ` of `F`
with `σ • D - D = div u` acts on `L(D)` by the twist `f ↦ u σ(f)`, and the projective
transformation of this twist maps the image of `X` into itself
(`TauCeti.AlgebraicGeometry.twoChartModel.mapsTo_range_toProjSymmetricAlgebra`), because the
embedding intertwines it with the automorphism of `X` induced by `σ`.

Now let `k` be algebraically closed and let a reduced affine group `Spec H` of finite type act
on `L(D)` through a comodule structure, hence on `Proj (Sym_k L(D))` by projective translation
(`TauCeti.Comodule.projectiveModObj`). If every rational point of `Spec H` acts on `L(D)` by such a
twist, then the action restricts uniquely to an algebraic action `Spec H × X ⟶ X` for which the
embedding is equivariant
(`twoChartModel.existsUnique_modObj_of_basePointsRepresentation_eq_twist`).
This is the shape of the group in Rosenlicht's proof that a curve of genus at least two has
finitely many automorphisms: the reduced stabilizer of the equations of a projective model
defined by an automorphism-invariant linear system, such as the tricanonical one, whose rational
points act on the sections by twists. A connected group acting on a curve of genus at least two
acts trivially (`TauCeti.AlgebraicGeometry.smul_eq_snd_of_two_le_genus`).

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, first and second lemmas.
* J. S. Milne, *Algebraic Groups* (2017), §§7.c–7.f.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv

namespace TauCeti

open _root_.AlgebraicGeometry

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

namespace AlgebraicGeometry.twoChartModel

open Divisor

variable (hF : IsFunctionField k F) {z : Fˣ} (hzt : Transcendental k (z : F))
  (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n)

include hzt in
/-- **Twists preserve the image of the pole-divisor embedding.** If `σ • D - D = div u` for the
pole divisor `D = (z)_∞`, the projective transformation of `Proj (Sym_k L(D))` induced by the
twist `f ↦ u σ(f)` of `L(D)` maps the image of the two-chart model into itself. -/
theorem mapsTo_range_toProjSymmetricAlgebra (σ : F ≃ₐ[k] F) (u : Fˣ)
    (hD : poles hF z = σ • poles hF z - principal hF u) :
    Set.MapsTo (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom
      (Set.range (toProjSymmetricAlgebra hF z hgen))
      (Set.range (toProjSymmetricAlgebra hF z hgen)) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom x, ?_⟩
  rw [← Scheme.Hom.comp_apply, homOfAlgHom_comp_toProjSymmetricAlgebra hF hzt σ u hD hgen,
    Scheme.Hom.comp_apply]

/-- The embedding of the two-chart model by the sections of the pole divisor, as a morphism over
`Spec k` into projective space with its coefficient structure morphism. This is the form on which
the projective translation action `TauCeti.Comodule.projectiveModObj` is defined. -/
noncomputable def toProjSymmetricAlgebraOver :
    Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k)) ⟶
      Over.mk (Proj.toSpecCoeff
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (riemannRochSpace (poles hF z)))) :=
  Over.homMk (toProjSymmetricAlgebra hF z hgen) (by
    rw [Proj.toSpecCoeff_homogeneousSubmodule]
    exact toProjSymmetricAlgebra_projToSpec hF z hgen)

/-- The underlying scheme morphism of `toProjSymmetricAlgebraOver` is the embedding by the
sections of the pole divisor. -/
@[simp]
theorem toProjSymmetricAlgebraOver_left :
    (toProjSymmetricAlgebraOver hF hgen).left = toProjSymmetricAlgebra hF z hgen := (rfl)

/-- The embedding over `Spec k` is a closed immersion. -/
instance isClosedImmersion_toProjSymmetricAlgebraOver_left :
    IsClosedImmersion (toProjSymmetricAlgebraOver hF hgen).left := by
  rw [toProjSymmetricAlgebraOver_left]
  infer_instance

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [IsReduced H]
  [Algebra.FiniteType k H] [Comodule k H (riemannRochSpace (poles hF z))]

include hzt in
/-- **A group acting by twists acts on the curve.** Over an algebraically closed field, let a
reduced affine group `Spec H` of finite type act on the sections `L(D)` of the pole divisor
`D = (z)_∞`, whose section ring is generated in degree one. If every rational point of `Spec H`
acts on `L(D)` by a twist `f ↦ u σ(f)` with `σ • D - D = div u`, then the projective translation
action of `Spec H` on `Proj (Sym_k L(D))` restricts uniquely to an action on the two-chart model
for which its embedding is equivariant. -/
theorem existsUnique_modObj_of_basePointsRepresentation_eq_twist
    (hρ : ∀ φ : H →ₐ[k] k, ∃ (σ : F ≃ₐ[k] F) (u : Fˣ)
      (hD : poles hF z = σ • poles hF z - principal hF u),
      Comodule.basePointsRepresentation (H := H) (riemannRochSpace (poles hF z)) (toConv φ) =
        (riemannRochSpaceTwistEquiv σ hF u hD).toLinearMap) :
    letI := Comodule.projectiveModObj k H (riemannRochSpace (poles hF z))
    ∃! a : ModObj ((Spec (.of H)).asOver (Spec (.of k)))
        (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))), letI := a;
      IsModHom ((Spec (.of H)).asOver (Spec (.of k))) (toProjSymmetricAlgebraOver hF hgen) := by
  have : IsReduced (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))).left :=
    inferInstanceAs (IsReduced (twoChartModel hF z.ne_zero))
  have : LocallyOfFiniteType (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))).hom :=
    inferInstanceAs (LocallyOfFiniteType (twoChartModel hF z.ne_zero ↘ Spec (.of k)))
  refine Comodule.existsUnique_modObj_of_mapsTo_range _ fun φ ↦ ?_
  -- The projective transformation of `φ` pulls coordinates back along the action of `φ⁻¹`,
  -- which is a twist by hypothesis.
  obtain ⟨σ, u, hD, h⟩ := hρ (toConv φ)⁻¹.ofConv
  rw [toConv_ofConv] at h
  have he : ((LinearMap.GeneralLinearGroup.generalLinearEquiv k _)
      (Representation.asGroupHom (Comodule.basePointsRepresentation (H := H)
        (riemannRochSpace (poles hF z))) (toConv φ))).symm =
      riemannRochSpaceTwistEquiv σ hF u hD := by
    ext f
    rw [← LinearEquiv.coe_inv, ← map_inv, ← map_inv,
      LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv, Representation.asGroupHom_apply, h,
      LinearEquiv.coe_toLinearMap]
  rw [Proj.symmetricAlgebraAut_apply, he, toProjSymmetricAlgebraOver_left]
  exact mapsTo_range_toProjSymmetricAlgebra hF hzt hgen σ u hD

end AlgebraicGeometry.twoChartModel

end TauCeti
