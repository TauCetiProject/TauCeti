/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveAction.Action
public import TauCeti.AlgebraicGeometry.GroupAction.ClosedSubscheme
public import TauCeti.FieldTheory.FunctionField.Automorphism.ProjectiveStabilizer
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# The reduced stabilizer of a projective model acts on the curve

Let `F / k` be a function field with exact constants and genus `g`, and let `z ∈ Fˣ` have a pole
divisor `D = (z)_∞` of degree at least `2g + 1` whose section ring is generated in degree one.
The sections of `D` embed the two-chart model `X` built from `z` as a closed subscheme of the
projective space `ℙ = Proj (Sym_k L(D))`
(`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebraOver`). A basis `b` of `L(D)`
identifies the linear automorphisms of `L(D)` with `GLₙ`, and in every sufficiently large degree
`d` the closed subgroup of `GLₙ` stabilizing the degree-`d` equations of the model has the twists
`f ↦ u σ(f)` of `L(D)` as rational points. Over a perfect field its reduction `G` is an affine
group scheme of finite type, which acts on `ℙ` by projective transformations
(`TauCeti.Comodule.projectiveModObj`).

This file shows that `G` **acts on the curve**. Over an algebraically closed field there is a
unique algebraic action `G × X → X` for which the embedding of `X` into `ℙ` is equivariant
(`TauCeti.AlgebraicGeometry.twoChartModel.exists_forall_existsUnique_modObj_isModHom_reduction`):
a rational point of `G` acts on `ℙ` by the inverse of the projective transformation of a twist,
and twists map the embedded model onto itself, so the action restricts to the reduced closed
subscheme `X`. For every such action, a rational point acting on `L(D)` by the twist of `σ`
translates `X` by the inverse of the automorphism `homOfAlgHom σ` induced by `σ`
(`TauCeti.AlgebraicGeometry.twoChartModel.translation_inv_left_eq_homOfAlgHom`). Hence the
rational points of `G` induce **exactly the automorphisms of `X` coming from the automorphisms of
`F` that fix the linear equivalence class of `D`**
(`TauCeti.AlgebraicGeometry.twoChartModel.exists_forall_range_translation_inv_left_reduction`).
In summary, a group scheme locally of finite type with finitely many connected components acts on
`X` with these translations
(`TauCeti.AlgebraicGeometry.twoChartModel.exists_grp_modObj_range_translation_inv_left_eq`).

For a pluricanonical divisor `D`, for instance the tricanonical one in genus at least two, every
automorphism of `F` fixes the class of `D`. Rosenlicht's theorem on group actions on curves of
genus at least two (`TauCeti.AlgebraicGeometry.finite_range_translation`) then shows that `F` has
finitely many automorphisms (`TauCeti.finite_algEquiv_of_two_le_genus_of_isAlgClosed`).

## Main results

All in the namespace `TauCeti.AlgebraicGeometry.twoChartModel`:

* `toProjSymmetricAlgebraOver`: the embedding of the model into `Proj (Sym_k L(D))`, over `k`.
* `exists_forall_existsUnique_modObj_isModHom_reduction`: the reduced stabilizer acts on the model,
  uniquely so that the embedding is equivariant.
* `translation_inv_left_eq_homOfAlgHom`: a rational point acting by a twist of `σ` translates the
  model by the inverse of the automorphism induced by `σ`.
* `exists_forall_range_translation_inv_left_reduction`: the rational points of the reduced
  stabilizer induce exactly the automorphisms of `F` fixing the class of `D`.
* `exists_grp_modObj_range_translation_inv_left_eq`: Rosenlicht's group of the projective model.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, first and second lemmas.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.twoChartModel

open Divisor GeneralLinear

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

variable (hF : IsFunctionField k F) {z : Fˣ}
  (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n)

/-- The embedding of the two-chart model built from `z` into `Proj (Sym_k L((z)_∞))`
(`TauCeti.AlgebraicGeometry.twoChartModel.toProjSymmetricAlgebra`), as a morphism of schemes over
`Spec k`. The projective space lies over `Spec k` through its coefficient morphism
`Proj.toSpecCoeff`, the structure on which `TauCeti.Comodule.projectiveModObj` lets affine groups
act. -/
def toProjSymmetricAlgebraOver :
    Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k)) ⟶
      Over.mk (Proj.toSpecCoeff
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (riemannRochSpace (poles hF z)))) :=
  Over.homMk (toProjSymmetricAlgebra hF z hgen) (by
    simpa only [Over.mk_hom, TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def] using
      toProjSymmetricAlgebra_projToSpec hF z hgen)

/-- The underlying morphism of schemes is the embedding by the sections of `(z)_∞`. -/
@[simp]
theorem toProjSymmetricAlgebraOver_left :
    (toProjSymmetricAlgebraOver hF hgen).left = toProjSymmetricAlgebra hF z hgen :=
  (rfl)

instance isClosedImmersion_toProjSymmetricAlgebraOver_left :
    IsClosedImmersion (toProjSymmetricAlgebraOver hF hgen).left := by
  rw [toProjSymmetricAlgebraOver_left]
  infer_instance

/-- A rational point `Spec φ` of an affine group acting on `L(D)` translates `Proj (Sym_k L(D))`
by the inverse of the projective transformation of `f ↦ u σ(f)` when `φ` acts by this twist. -/
private theorem translation_hom_left_eq_symmetricAlgebraMapIso_inv {D : Divisor k F} {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Comodule k H (riemannRochSpace D)] (φ : H →ₐ[k] k)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hg : g.left = Spec.map (CommRingCat.ofHom (φ : H →+* k))) (σ : F ≃ₐ[k] F) (u : Fˣ)
    (hu : D = σ • D - principal hF u)
    (he : Comodule.basePointsRepresentation (riemannRochSpace D) (WithConv.toConv φ) =
      (riemannRochSpaceTwistEquiv σ hF u hu).toLinearMap) :
    letI := Comodule.projectiveModObj k H (riemannRochSpace D)
    (translation (Over.mk (Proj.toSpecCoeff
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (riemannRochSpace D)))) g).hom.left =
      (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hu)).inv := by
  have hlin : (LinearMap.GeneralLinearGroup.generalLinearEquiv k _)
      (Representation.asGroupHom (Comodule.basePointsRepresentation (riemannRochSpace D))
        (WithConv.toConv φ)) = riemannRochSpaceTwistEquiv σ hF u hu :=
    LinearEquiv.toLinearMap_injective (by
      rw [LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap,
        Representation.asGroupHom_apply, he])
  rw [Comodule.translation_hom_left_eq_symmetricAlgebraAut φ g hg, hlin,
    Proj.symmetricAlgebraAut_apply, Proj.symmetricAlgebraMapIso_symm, Iso.symm_hom]

/-- **The reduced stabilizer of the model acts on the curve.** Over an algebraically closed field,
let `F` have exact constants and let the pole divisor `D = (z)_∞` have degree at least `2g + 1`
and a section ring generated in degree one, so that the two-chart model `X` built from `z` is a
closed subscheme of `ℙ = Proj (Sym_k L(D))`. Let `b` be a basis of `L(D)`. In every sufficiently
large degree `d`, let `G` be the reduction of the closed subgroup of `GLₙ` stabilizing the
degree-`d` equations of the model defined by `b`, acting on `ℙ` through `b`. Then there is exactly
one algebraic action of `G` on `X` for which the embedding of `X` into `ℙ` is equivariant. -/
theorem exists_forall_existsUnique_modObj_isModHom_reduction [IsAlgClosed k]
    (hex : IsIntegrallyClosedIn k F)
    (hdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree (poles hF z)) {n : ℕ}
    (b : Module.Basis (Fin n) k (riemannRochSpace (poles hF z))) :
    ∃ N : ℕ, ∀ d ≥ N,
      let G := CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) (b.relationStabilizerHopfIdeal d)
      let Gr := CommHopfAlgCat.quotient G (HopfIdeal.reduction k G)
      letI := b.comoduleOfCoordinateBialgHom
        (CommHopfAlgCat.mkQuotient _ (b.relationStabilizerHopfIdeal d) ≫
          CommHopfAlgCat.mkQuotient G (HopfIdeal.reduction k G)).hom
      letI := Comodule.projectiveModObj k Gr (riemannRochSpace (poles hF z))
      ∃! a : ModObj ((Spec (.of Gr)).asOver (Spec (.of k)))
          (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))),
        letI := a
        IsModHom ((Spec (.of Gr)).asOver (Spec (.of k))) (toProjSymmetricAlgebraOver hF hgen) := by
  obtain ⟨N, hN⟩ := exists_forall_range_basePointsRepresentation_reduction_eq hF hex hdeg b
  refine ⟨N, fun d hd ↦ ?_⟩
  intro G Gr
  let := b.comoduleOfCoordinateBialgHom
    (CommHopfAlgCat.mkQuotient _ (b.relationStabilizerHopfIdeal d) ≫
      CommHopfAlgCat.mkQuotient G (HopfIdeal.reduction k G)).hom
  let := Comodule.projectiveModObj k Gr (riemannRochSpace (poles hF z))
  -- The group, a reduced quotient of `O(GLₙ)`, and the curve are reduced and of finite type, so
  -- by `existsUnique_modObj_iff_invariantPoints_of_isAlgClosed` it suffices that the rational
  -- points of the group map the rational points of the model into the model.
  have : IsReduced ((Spec (.of Gr)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsReduced (Spec (.of Gr)))
  have : LocallyOfFiniteType ((Spec (.of Gr)).asOver (Spec (.of k))).hom :=
    locallyOfFiniteType_specOverSpec
  have : IsReduced (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))).left :=
    inferInstanceAs (IsReduced (twoChartModel hF z.ne_zero))
  have : LocallyOfFiniteType (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))).hom :=
    inferInstanceAs (LocallyOfFiniteType (twoChartModel hF z.ne_zero ↘ Spec (.of k)))
  rw [Over.Hom.existsUnique_modObj_iff_invariantPoints_of_isAlgClosed]
  intro g y
  -- The rational point `g` is the spectrum of a character `φ`, which acts on `L(D)` by a twist,
  -- so `g` translates `ℙ` by the inverse of the projective transformation of that twist. This
  -- transformation maps the embedded model onto itself.
  obtain ⟨φ, hφ⟩ := exists_algHom_SpecMap_eq g.left ((Over.w g).trans (Spec.algebraMap_self k).symm)
  obtain ⟨σ, u, hu, he⟩ := (hN d hd).subset ⟨WithConv.toConv φ, rfl⟩
  have hgy : g • (y ≫ toProjSymmetricAlgebraOver hF hgen) =
      (y ≫ toProjSymmetricAlgebraOver hF hgen) ≫ (translation _ g).hom := by
    rw [comp_translation_hom, toUnit_unit, Category.id_comp]
  rw [hgy, Over.pointValue_comp,
    translation_hom_left_eq_symmetricAlgebraMapIso_inv hF φ g hφ.symm σ u hu he,
    Over.pointValue_comp]
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (symmetricAlgebraMapIso_image_range_toProjSymmetricAlgebra hF σ u hu
    hgen).symm.subset ⟨Over.pointValue y, rfl⟩
  refine ⟨x, ?_⟩
  rw [toProjSymmetricAlgebraOver_left, ← hx, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

variable {hF} in
/-- **Translation by a point acting by a twist is induced by the automorphism.** Let an affine
group `Spec H` act on `L(D)`, for the pole divisor `D = (z)_∞` of a transcendental `z` whose section
ring is generated in degree one, and so on `Proj (Sym_k L(D))`. For every algebraic action of
`Spec H` on the two-chart model built from `z` for which the embedding into `Proj (Sym_k L(D))` is
equivariant, a rational point `Spec φ` whose character `φ` acts on `L(D)` by the twist
`f ↦ u σ(f)` translates the model by the inverse of the automorphism `homOfAlgHom σ` induced by
`σ`. -/
theorem translation_inv_left_eq_homOfAlgHom (hzt : Transcendental k (z : F)) {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Comodule k H (riemannRochSpace (poles hF z))]
    [ModObj ((Spec (.of H)).asOver (Spec (.of k)))
      (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k)))]
    (ha : letI := Comodule.projectiveModObj k H (riemannRochSpace (poles hF z))
      IsModHom ((Spec (.of H)).asOver (Spec (.of k))) (toProjSymmetricAlgebraOver hF hgen))
    (φ : H →ₐ[k] k) (g : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hg : g.left = Spec.map (CommRingCat.ofHom (φ : H →+* k))) (σ : F ≃ₐ[k] F) (u : Fˣ)
    (hu : poles hF z = σ • poles hF z - principal hF u)
    (he : Comodule.basePointsRepresentation (riemannRochSpace (poles hF z)) (WithConv.toConv φ) =
      (riemannRochSpaceTwistEquiv σ hF u hu).toLinearMap) :
    (translation (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))) g).inv.left =
      homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom := by
  let := Comodule.projectiveModObj k H (riemannRochSpace (poles hF z))
  -- The embedding intertwines both the translation by `g` and `homOfAlgHom σ` with the projective
  -- transformation of the twist, in opposite directions.
  have hT := congrArg Over.Hom.left (translation_hom_comp g (toProjSymmetricAlgebraOver hF hgen))
  rw [Over.comp_left, Over.comp_left,
    translation_hom_left_eq_symmetricAlgebraMapIso_inv hF φ g hg σ u hu he,
    toProjSymmetricAlgebraOver_left] at hT
  have h1 : (translation (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))) g).hom.left ≫
      homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom = 𝟙 _ := by
    rw [← cancel_mono (toProjSymmetricAlgebra hF z hgen), Category.assoc,
      homOfAlgHom_comp_toProjSymmetricAlgebra hF hzt σ u hu hgen, ← Category.assoc, hT,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  rw [← Category.comp_id (translation _ g).inv.left, ← h1, ← Category.assoc, ← Over.comp_left,
    Iso.inv_hom_id, Over.id_left, Category.id_comp]

/-- **The rational points of the reduced stabilizer act by the automorphisms of the function
field.** Over a perfect field, let `F` have exact constants and let the pole divisor `D = (z)_∞`
of a transcendental `z` have degree at least `2g + 1` and a section ring generated in degree one.
Let `b` be a basis of `L(D)`. In every sufficiently large degree `d`, let `G` be the reduction of
the closed subgroup of `GLₙ` stabilizing the degree-`d` equations of the model defined by `b`. For
every algebraic action of `G` on the two-chart model `X` built from `z` for which the embedding of
`X` into `Proj (Sym_k L(D))` is equivariant, the inverse translations of `X` by the rational points
of `G` are exactly the automorphisms `homOfAlgHom σ` of `X` induced by the automorphisms `σ` of `F`
with `D = σ • D - div u` for some unit `u`. -/
theorem exists_forall_range_translation_inv_left_reduction [PerfectField k]
    (hex : IsIntegrallyClosedIn k F) (hzt : Transcendental k (z : F))
    (hdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree (poles hF z)) {n : ℕ}
    (b : Module.Basis (Fin n) k (riemannRochSpace (poles hF z))) :
    ∃ N : ℕ, ∀ d ≥ N,
      let G := CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) (b.relationStabilizerHopfIdeal d)
      let Gr := CommHopfAlgCat.quotient G (HopfIdeal.reduction k G)
      letI := b.comoduleOfCoordinateBialgHom
        (CommHopfAlgCat.mkQuotient _ (b.relationStabilizerHopfIdeal d) ≫
          CommHopfAlgCat.mkQuotient G (HopfIdeal.reduction k G)).hom
      letI := Comodule.projectiveModObj k Gr (riemannRochSpace (poles hF z))
      ∀ a : ModObj ((Spec (.of Gr)).asOver (Spec (.of k)))
          (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))),
        letI := a
        IsModHom ((Spec (.of Gr)).asOver (Spec (.of k))) (toProjSymmetricAlgebraOver hF hgen) →
        Set.range (fun g ↦ (translation (G := (Spec (.of Gr)).asOver (Spec (.of k)))
            (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))) g).inv.left) =
          {f | ∃ (σ : F ≃ₐ[k] F) (u : Fˣ), poles hF z = σ • poles hF z - principal hF u ∧
            f = homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom} := by
  obtain ⟨N, hN⟩ := exists_forall_range_basePointsRepresentation_reduction_eq hF hex hdeg b
  refine ⟨N, fun d hd ↦ ?_⟩
  intro G Gr
  let := b.comoduleOfCoordinateBialgHom
    (CommHopfAlgCat.mkQuotient _ (b.relationStabilizerHopfIdeal d) ≫
      CommHopfAlgCat.mkQuotient G (HopfIdeal.reduction k G)).hom
  intro a ha
  ext f
  constructor
  · -- A rational point is the spectrum of a character, which acts on `L(D)` by a twist.
    rintro ⟨g, rfl⟩
    obtain ⟨φ, hφ⟩ :=
      exists_algHom_SpecMap_eq g.left ((Over.w g).trans (Spec.algebraMap_self k).symm)
    obtain ⟨σ, u, hu, he⟩ := (hN d hd).subset ⟨WithConv.toConv φ, rfl⟩
    exact ⟨σ, u, hu, translation_inv_left_eq_homOfAlgHom hgen hzt ha φ g hφ.symm σ u hu he⟩
  · -- Every twist is the action of a character, whose spectrum is a rational point.
    rintro ⟨σ, u, hu, rfl⟩
    obtain ⟨φ, he⟩ := (hN d hd).superset ⟨σ, u, hu, rfl⟩
    let g : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of Gr)).asOver (Spec (.of k)) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (φ.ofConv : Gr →+* k)))
        (Spec.map_algHom_comp_map_algebraMap_self φ.ofConv)
    exact ⟨g, translation_inv_left_eq_homOfAlgHom hgen hzt ha φ.ofConv g rfl σ u hu he⟩

include hgen in
/-- **Rosenlicht's group of a projective model.** Over an algebraically closed field, let `F`
have exact constants and let the pole divisor `D = (z)_∞` of a transcendental `z` have degree at
least `2g + 1` and a section ring generated in degree one. Then a group scheme `G` locally of
finite type over `k`, with finitely many connected components, acts on the two-chart model `X`
built from `z` so that the inverse translations of `X` by the rational points of `G` are exactly
the automorphisms of `X` induced by the automorphisms `σ` of `F` with `D = σ • D - div u` for some
unit `u`. One such `G` is the reduced stabilizer of the equations of the embedded model, in a
large degree (`exists_forall_existsUnique_modObj_isModHom_reduction` and
`exists_forall_range_translation_inv_left_reduction`). -/
theorem exists_grp_modObj_range_translation_inv_left_eq [IsAlgClosed k]
    (hex : IsIntegrallyClosedIn k F) (hzt : Transcendental k (z : F))
    (hdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree (poles hF z)) :
    ∃ (G : Grp (Over (Spec (.of k)))) (_ : LocallyOfFiniteType G.X.hom)
      (_ : Finite (ConnectedComponents G.X.left))
      (_ : ModObj G.X (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k)))),
      Set.range (fun g ↦ (translation (G := G.X)
          (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))) g).inv.left) =
        {f | ∃ (σ : F ≃ₐ[k] F) (u : Fˣ), poles hF z = σ • poles hF z - principal hF u ∧
          f = homOfAlgHom hF hF z.ne_zero z.ne_zero hzt hzt σ.toAlgHom} := by
  have := finiteDimensional_riemannRochSpace hF (poles hF z)
  let b := Module.finBasis k (riemannRochSpace (poles hF z))
  obtain ⟨N₁, h₁⟩ := exists_forall_existsUnique_modObj_isModHom_reduction hF hgen hex hdeg b
  obtain ⟨N₂, h₂⟩ := exists_forall_range_translation_inv_left_reduction hF hgen hex hzt hdeg b
  let d := max N₁ N₂
  let H := CommHopfAlgCat.quotient (coordinateHopfAlgebra k (Module.finrank k
    (riemannRochSpace (poles hF z)))) (b.relationStabilizerHopfIdeal d)
  let Gr := CommHopfAlgCat.quotient H (HopfIdeal.reduction k H)
  let := b.comoduleOfCoordinateBialgHom
    (CommHopfAlgCat.mkQuotient _ (b.relationStabilizerHopfIdeal d) ≫
      CommHopfAlgCat.mkQuotient H (HopfIdeal.reduction k H)).hom
  let := Comodule.projectiveModObj k Gr (riemannRochSpace (poles hF z))
  obtain ⟨a, ha, -⟩ := h₁ d (le_max_left _ _)
  -- The coordinate ring of the reduced stabilizer is of finite type over `k`, hence Noetherian.
  have : IsNoetherianRing Gr := Algebra.FiniteType.isNoetherianRing k Gr
  exact ⟨Grp.mk ((Spec (.of Gr)).asOver (Spec (.of k))), locallyOfFiniteType_specOverSpec,
    finite_connectedComponents_of_noetherianSpace (X := PrimeSpectrum Gr), a,
    h₂ d (le_max_right _ _) a ha⟩

end TauCeti.AlgebraicGeometry.twoChartModel
