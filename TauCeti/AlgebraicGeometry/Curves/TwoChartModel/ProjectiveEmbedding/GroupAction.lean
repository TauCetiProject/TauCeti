/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.BasePoints
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.GroupAction
public import TauCeti.AlgebraicGeometry.GroupAction.ClosedSubscheme
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# Linear group schemes acting on an embedded model by twists

Let `F / k` be an algebraic function field over an algebraically closed field `k`, and let
`z ∈ Fˣ` be transcendental, with pole divisor `D = (z)_∞` whose section ring is generated in degree
one, so that the two-chart model `X` built from `z` is a closed subscheme of the projective space
`ℙ = Proj (Sym_k L(D))` (`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebra`). Let
`H` be a commutative Hopf algebra over `k` coacting on `L(D)`, so that the affine group scheme
`Spec H` acts algebraically on `ℙ` (`TauCeti.Comodule.projectiveModObj`). Suppose that every
rational point of `Spec H` acts on `L(D)` by a *twist* `f ↦ u σ(f)`, for an automorphism `σ` of
`F` and a unit `u` with `D = σ • D - div u`.

Translation by such a point is projective pullback by the twist
(`TauCeti.Comodule.translation_hom_left_projectiveModObj_eq_symmetricAlgebraMapIso`), and the
embedding intertwines the automorphism of `X` induced by `σ` with this projective transformation
(`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_comp_toProjSymmetricAlgebra`). So the
rational points of `Spec H` carry the rational points of `X` into `X`. When `H` is reduced and of
finite type, this is enough for the action to restrict: there is exactly one algebraic action
`Spec H ×_k X ⟶ X` for which the embedding is equivariant
(`TauCeti.AlgebraicGeometry.twoChartModel.existsUnique_modObj_isModHom_toProjSymmetricAlgebraOver`,
by `CategoryTheory.Over.Hom.existsUnique_modObj_iff_invariantPoints_of_isAlgClosed`).

If moreover every automorphism of `F` arises from some rational point in this way and `F` has
genus at least two, then `F` has finitely many `k`-automorphisms
(`TauCeti.AlgebraicGeometry.twoChartModel.finite_algEquiv_of_forall_basePointsRepresentation`):
the restricted action is one of a group scheme of finite type on `X`, whose rational points induce
every automorphism, and the identity component of such a group acts trivially on a curve of genus
at least two, so the automorphism group embeds into the finite group of its components
(`TauCeti.AlgebraicGeometry.twoChartModel.finite_algEquiv_of_forall_exists_translation`).
The reduced stabilizer in `GLₙ` of the equations of a tricanonical model satisfies all these
hypotheses (`TauCeti.exists_forall_range_basePointsRepresentation_reduction_eq`), which is how
Rosenlicht's argument shows that a curve of genus at least two has finitely many automorphisms
in every characteristic.

## Main results

* `TauCeti.AlgebraicGeometry.twoChartModel.existsUnique_modObj_isModHom_toProjSymmetricAlgebraOver`:
  a reduced group scheme of finite type acting on `ℙ` by twists acts on the embedded model, in a
  unique way making the embedding equivariant.
* `TauCeti.AlgebraicGeometry.twoChartModel.finite_algEquiv_of_forall_basePointsRepresentation`:
  if its rational points moreover realise every automorphism of `F`, and `F` has genus at least
  two, then `F` has finitely many automorphisms.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, second lemma and proof of the theorem, pp. 3–4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj WithConv
open _root_.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.twoChartModel

open Divisor Comodule

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {hF : IsFunctionField k F} {z : Fˣ}
  (hzt : Transcendental k (z : F))
  (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Comodule k H (riemannRochSpace (poles hF z))]

/-- A rational point of `Spec H` acting on `L((z)_∞)` by twists translates `Proj (Sym_k L((z)_∞))`
by the projective transformation of a twist. -/
private theorem exists_translation_hom_left_eq_symmetricAlgebraMapIso
    (hH : ∀ φ : WithConv (H →ₐ[k] k), ∃ (σ : F ≃ₐ[k] F) (u : Fˣ)
      (hu : poles hF z = σ • poles hF z - principal hF u),
      basePointsRepresentation (H := H) (riemannRochSpace (poles hF z)) φ =
        (riemannRochSpaceTwistEquiv σ hF u hu).toLinearMap)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    letI := projectiveModObj k H (riemannRochSpace (poles hF z))
    ∃ (σ : F ≃ₐ[k] F) (u : Fˣ) (hu : poles hF z = σ • poles hF z - principal hF u),
      (translation (Over.mk (Proj.toSpecCoeff
          (homogeneousSubmodule k (riemannRochSpace (poles hF z))))) g).hom.left =
        (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hu)).hom := by
  obtain ⟨p, hp⟩ := Spec.exists_algHom_eq_of_comp_map_algebraMap_eq_id g.left (Over.w g)
  obtain ⟨σ, u, hu, h⟩ := hH (toConv p)⁻¹
  exact ⟨σ, u, hu, translation_hom_left_projectiveModObj_eq_symmetricAlgebraMapIso _ g hp h.symm⟩

include hzt in
/-- **A group scheme acting by twists acts on the embedded model.** Over an algebraically closed
field `k`, let `z ∈ Fˣ` be transcendental, with pole divisor `D = (z)_∞` whose section ring is
generated in degree one, and let `H` be a reduced commutative Hopf algebra of finite type over `k`
coacting on `L(D)`, every rational point of `Spec H` acting by a twist `f ↦ u σ(f)` with
`D = σ • D - div u`. Then the action of `Spec H` on `Proj (Sym_k L(D))` restricts to the two-chart
model built from `z`: there is exactly one algebraic action of `Spec H` on the model for which
the embedding by the sections of `D` is equivariant. -/
theorem existsUnique_modObj_isModHom_toProjSymmetricAlgebraOver [IsAlgClosed k] [IsReduced H]
    [Algebra.FiniteType k H]
    (hH : ∀ φ : WithConv (H →ₐ[k] k), ∃ (σ : F ≃ₐ[k] F) (u : Fˣ)
      (hu : poles hF z = σ • poles hF z - principal hF u),
      basePointsRepresentation (H := H) (riemannRochSpace (poles hF z)) φ =
        (riemannRochSpaceTwistEquiv σ hF u hu).toLinearMap) :
    letI := projectiveModObj k H (riemannRochSpace (poles hF z))
    ∃! a : ModObj ((Spec (.of H)).asOver (Spec (.of k)))
        (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))),
      letI := a
      IsModHom ((Spec (.of H)).asOver (Spec (.of k))) (toProjSymmetricAlgebraOver hF z hgen) := by
  let := projectiveModObj k H (riemannRochSpace (poles hF z))
  have : IsReduced ((Spec (.of H)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsReduced (Spec (.of H)))
  have : LocallyOfFiniteType ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (LocallyOfFiniteType (Spec (.of H) ↘ Spec (.of k)))
  have : IsReduced (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))).left :=
    inferInstanceAs (IsReduced (twoChartModel hF z.ne_zero))
  have : LocallyOfFiniteType (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))).hom :=
    inferInstanceAs (LocallyOfFiniteType (twoChartModel hF z.ne_zero ↘ Spec (.of k)))
  -- It suffices that rational points of `Spec H` carry rational points of the model into it.
  refine (Over.Hom.existsUnique_modObj_iff_invariantPoints_of_isAlgClosed _).mpr fun g y ↦ ?_
  obtain ⟨σ, u, hu, h⟩ := exists_translation_hom_left_eq_symmetricAlgebraMapIso hH g
  have hg : g • (y ≫ toProjSymmetricAlgebraOver hF z hgen) =
      y ≫ toProjSymmetricAlgebraOver hF z hgen ≫ (translation _ g).hom := by
    rw [← Category.assoc, comp_translation_hom, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  -- The translate of the image of `y` is the image of the translate of `y` by `σ`.
  let τ : Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k)) ⟶
      Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k)) :=
    Over.homMk (homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom)
      (comp_over _ (Spec (.of k)))
  have hτ : g • (y ≫ toProjSymmetricAlgebraOver hF z hgen) =
      (y ≫ τ) ≫ toProjSymmetricAlgebraOver hF z hgen := by
    rw [hg]
    ext1
    simp only [Over.comp_left, h, toProjSymmetricAlgebraOver_left, Category.assoc, τ,
      Over.homMk_left, homOfAlgHom_comp_toProjSymmetricAlgebra hF hzt σ u hu hgen]
  exact ⟨Over.pointValue (y ≫ τ), by rw [hτ]; exact (Over.pointValue_comp _ _).symm⟩

include hzt hgen in
/-- **A group scheme realising every automorphism by twists makes the automorphism group
finite** (Rosenlicht, §2). Over an algebraically closed field `k`, let `F / k` be a function field
of genus at least two and `z ∈ Fˣ` transcendental, with pole divisor `D = (z)_∞` whose section ring
is generated in degree one. Let `H` be a reduced commutative Hopf algebra of finite type over `k`
coacting on `L(D)`, every rational point of `Spec H` acting by a twist `f ↦ u σ(f)` with
`D = σ • D - div u`, and suppose that for every automorphism `σ` of `F` some rational point acts by
a twist with automorphism `σ`. Then `F` has finitely many `k`-automorphisms. -/
theorem finite_algEquiv_of_forall_basePointsRepresentation [IsAlgClosed k] [IsReduced H]
    [Algebra.FiniteType k H] (hg : 2 ≤ genus k F)
    (hH : ∀ φ : WithConv (H →ₐ[k] k), ∃ (σ : F ≃ₐ[k] F) (u : Fˣ)
      (hu : poles hF z = σ • poles hF z - principal hF u),
      basePointsRepresentation (H := H) (riemannRochSpace (poles hF z)) φ =
        (riemannRochSpaceTwistEquiv σ hF u hu).toLinearMap)
    (hσ : ∀ σ : F ≃ₐ[k] F, ∃ (u : Fˣ) (hu : poles hF z = σ • poles hF z - principal hF u)
      (φ : WithConv (H →ₐ[k] k)),
      basePointsRepresentation (H := H) (riemannRochSpace (poles hF z)) φ =
        (riemannRochSpaceTwistEquiv σ hF u hu).toLinearMap) :
    Finite (F ≃ₐ[k] F) := by
  let := projectiveModObj k H (riemannRochSpace (poles hF z))
  obtain ⟨a, ha, -⟩ := existsUnique_modObj_isModHom_toProjSymmetricAlgebraOver hzt hgen hH
  let := a
  -- `Spec H` is a group scheme of finite type, so its identity component has finite index.
  let G := Grp.mk ((Spec (.of H)).asOver (Spec (.of k)))
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : LocallyOfFiniteType G.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Spec (.of H) ↘ Spec (.of k)))
  have : Finite (ConnectedComponents G.X.left) :=
    inferInstanceAs (Finite (ConnectedComponents (Spec (.of H))))
  have : G.identityComponentPoints.FiniteIndex := Grp.finiteIndex_identityComponentPoints G
  refine finite_algEquiv_of_forall_exists_translation_comp_toProjSymmetricAlgebra (G := G) hzt
    hgen hg fun σ ↦ ?_
  -- The rational point `Spec φ⁻¹` translates the projective space by the twist of `φ`.
  obtain ⟨u, hu, φ, hφ⟩ := hσ σ
  let p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X :=
    Over.homMk (Spec.map (CommRingCat.ofHom (φ⁻¹.ofConv : H →+* k)))
      (Spec.map_algHom_comp_map_algebraMap_self _)
  refine ⟨u, hu, p, ?_⟩
  have := congrArg Over.Hom.left (translation_hom_comp p (toProjSymmetricAlgebraOver hF z hgen))
  rw [Over.comp_left, Over.comp_left, toProjSymmetricAlgebraOver_left] at this
  rw [this, translation_hom_left_projectiveModObj_eq_symmetricAlgebraMapIso φ⁻¹ p rfl
    (by rw [inv_inv, hφ])]

end TauCeti.AlgebraicGeometry.twoChartModel
