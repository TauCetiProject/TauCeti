/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GoodReduction.BaseChange
public import TauCeti.AlgebraicGeometry.Neron.AbelianScheme

/-!
# Good reduction of subvarieties is independent of the model

Let `A` be an abelian variety over the function field `K` of a connected Dedekind scheme `S`, and
`H ⊆ A` a closed subscheme. Whether `H` has good reduction at a point `s` of `S` is defined
through a model of `A`: an abelian scheme `𝒜` over `S` with generic fibre `A`, in which the closure
of `H` is required to be smooth over `s`
(`AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReductionAt`). This file shows that the answer
does not depend on the chosen abelian scheme (or, more generally, Néron model), and compares it
along a change of Dedekind base `g : T ⟶ S`.

An abelian scheme over `S` is the Néron model of its generic fibre
(`TauCeti.AlgebraicGeometry.AbelianScheme.neronModel`), so two abelian schemes with isomorphic
generic fibres are related by the unique isomorphism extending the given one
(`TauCeti.AlgebraicGeometry.Neron.NeronModel.extendIso`). That isomorphism carries closures onto
closures, so good reduction does not depend on the abelian scheme. More generally, for any two
Néron models of isomorphic objects, a closed subscheme of the generic fibre of the one has good
reduction in it exactly when its image has good reduction in the other
(`TauCeti.AlgebraicGeometry.Neron.NeronModel.hasGoodReductionAt_comap_iff`).

Combined with the invariance of good reduction under change of the base
(`AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_comap_iff`), this gives the comparison
across bases (`TauCeti.AlgebraicGeometry.AbelianScheme.hasGoodReductionAt_comap_iff`):
for a morphism `g : T ⟶ S` from another connected Dedekind scheme, good reduction of `H` at `g t`
computed in `𝒜` agrees with good reduction at `t` of the base change of `H` computed in any abelian
scheme over `T` whose generic fibre is the base change of `A`. The expected special case
`T = Spec 𝒪_{S,s}`, saying that good reduction at `s` depends only on the local ring at `s`, would
follow once a map of function fields `κ` over `Spec 𝒪_{S,s} ⟶ S` and the bound
`dim Spec 𝒪_{S,s} ≤ 1` are available; it is not stated in this file.

## Main results

* `TauCeti.AlgebraicGeometry.Neron.NeronModel.hasGoodReductionAt_comap_iff` and
  `TauCeti.AlgebraicGeometry.Neron.NeronModel.hasGoodReduction_comap_iff`: good reduction is
  independent of the Néron model.
* `TauCeti.AlgebraicGeometry.AbelianScheme.hasGoodReductionAt_comap_iff_of_isIso`: good reduction
  is independent of the abelian scheme with the given generic fibre.
* `TauCeti.AlgebraicGeometry.AbelianScheme.hasGoodReductionAt_comap_iff`: good reduction at `g t`
  agrees with good reduction at `t` in any abelian scheme over a Dedekind scheme `T` over `S` with
  the base-changed generic fibre.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Propositions 2 and 8, and §2.5, pp. 55–56.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry

namespace Neron.NeronModel

variable {η S : Scheme.{u}} {j : η ⟶ S} {A B : Over η} (M : NeronModel j A) (N : NeronModel j B)

/-- The isomorphism of Néron models extending `φ : A ≅ B` carries the closure of the inverse image
under `φ` of `V(J)` onto the closure of `V(J)`. The maps `ιA` and `ιB` are the maps from the marked
fibres to the total spaces, written so that they can be given in another form. -/
private theorem map_map_comap_eq {ιA : A.left ⟶ M.model.left} {ιB : B.left ⟶ N.model.left}
    (hA : M.genericι = ιA) (hB : N.genericι = ιB) (φ : A ≅ B) (J : B.left.IdealSheafData) :
    ((J.comap φ.hom.left).map ιA).map (M.extendHom N φ.hom).left = J.map ιB := by
  subst hA hB
  rw [← IdealSheafData.map_comp, genericι_comp_extendHom_left, IdealSheafData.map_comp,
    IdealSheafData.map_comap_of_isClosedImmersion, Hom.ker_eq_bot_of_isIso, sup_bot_eq]

/-- **Good reduction at a point is independent of the Néron model.** Let `M` and `N` be Néron
models of `A` and `B` relative to `j : η ⟶ S`, and `φ : A ≅ B`. A closed subscheme `V(J)` of `B`
has good reduction at `s` in `N` exactly when its inverse image under `φ` has good reduction at `s`
in `M`. Taking `φ` to be the identity, good reduction does not depend on the choice of Néron
model. -/
theorem hasGoodReductionAt_comap_iff (φ : A ≅ B) (J : B.left.IdealSheafData)
    [LocallyOfFinitePresentation (((J.comap φ.hom.left).map M.genericι).subschemeι ≫ M.model.hom)]
    [LocallyOfFinitePresentation ((J.map N.genericι).subschemeι ≫ N.model.hom)] {s : S} :
    (J.comap φ.hom.left).HasGoodReductionAt M.model.hom M.genericι s ↔
      J.HasGoodReductionAt N.model.hom N.genericι s :=
  (IdealSheafData.hasGoodReductionAt_iff_of_isIso (M.extendHom N φ.hom).left
    (Over.w (M.extendHom N φ.hom)) (map_map_comap_eq M N rfl rfl φ J)).symm

/-- **Good reduction is independent of the Néron model.** Let `M` and `N` be Néron models of `A`
and `B` relative to `j : η ⟶ S`, and `φ : A ≅ B`. A closed subscheme `V(J)` of `B` has good
reduction over `S` in `N` exactly when its inverse image under `φ` has good reduction over `S` in
`M`. -/
theorem hasGoodReduction_comap_iff (φ : A ≅ B) (J : B.left.IdealSheafData) :
    (J.comap φ.hom.left).HasGoodReduction M.model.hom M.genericι ↔
      J.HasGoodReduction N.model.hom N.genericι :=
  (IdealSheafData.hasGoodReduction_iff_of_isIso (M.extendHom N φ.hom).left
    (Over.w (M.extendHom N φ.hom)) (map_map_comap_eq M N rfl rfl φ J)).symm

end Neron.NeronModel

namespace AbelianScheme

section SameBase

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormalScheme S]

/-- **Good reduction at a point is independent of the abelian scheme.** Let `A` and `B` be abelian
schemes over a connected Dedekind scheme `S`, with generic fibres `ιA : Aη ⟶ A` and `ιB : Bη ⟶ B`,
and `φ : Aη ⟶ Bη` an isomorphism over the function field of `S`, not necessarily respecting the
group laws. A closed subscheme `V(J)` of `Bη` has good reduction at `s` in `B` exactly when its
inverse image under `φ` has good reduction at `s` in `A`. -/
theorem hasGoodReductionAt_comap_iff_of_isIso (hdim : topologicalKrullDim S ≤ 1)
    (A B : AbelianScheme S)
    {Aη Bη : Scheme.{u}} {ιA : Aη ⟶ A.toOver.left} {qA : Aη ⟶ Spec S.functionField}
    {ιB : Bη ⟶ B.toOver.left} {qB : Bη ⟶ Spec S.functionField}
    (hA : IsPullback ιA qA A.toOver.hom (S.fromSpecStalk (genericPoint S)))
    (hB : IsPullback ιB qB B.toOver.hom (S.fromSpecStalk (genericPoint S)))
    (φ : Aη ⟶ Bη) [IsIso φ] (hφ : φ ≫ qB = qA) (J : Bη.IdealSheafData) {s : S} :
    (J.comap φ).HasGoodReductionAt A.toOver.hom ιA s ↔ J.HasGoodReductionAt B.toOver.hom ιB s := by
  -- Mark the Néron models `A` and `B` by the given generic fibres.
  let M : Neron.NeronModel _ (Over.mk qA) := (A.neronModel hdim).ofIso
    (Over.isoMk (g := Over.mk qA) hA.isoPullback.symm
      (by rw [Iso.symm_hom]; exact hA.isoPullback_inv_snd))
  let N : Neron.NeronModel _ (Over.mk qB) := (B.neronModel hdim).ofIso
    (Over.isoMk (g := Over.mk qB) hB.isoPullback.symm
      (by rw [Iso.symm_hom]; exact hB.isoPullback_inv_snd))
  have hM : M.genericι = ιA := by
    rw [Neron.Model.ofIso_genericι, neronModel_genericι]
    exact hA.isoPullback_hom_fst
  have hN : N.genericι = ιB := by
    rw [Neron.Model.ofIso_genericι, neronModel_genericι]
    exact hB.isoPullback_hom_fst
  let φ' : Over.mk qA ≅ Over.mk qB := Over.isoMk (asIso φ) hφ
  exact (IdealSheafData.hasGoodReductionAt_iff_of_isIso (M.extendHom N φ'.hom).left
    (Over.w (M.extendHom N φ'.hom)) (Neron.NeronModel.map_map_comap_eq M N hM hN φ' J)).symm

end SameBase

section BaseChange

variable {S T : Scheme.{u}} [IsIntegral S] [IsIntegral T] [IsLocallyNoetherian T]
  [IsNormalScheme T]

/-- **Good reduction at a point is invariant under change of base.** Let `g : T ⟶ S` be a
morphism of integral schemes whose stalks are valuation rings, `T` being moreover a connected
Dedekind scheme, and `κ : Spec K(T) ⟶ Spec K(S)` a morphism of function fields over `g`. Let `A`
be an abelian scheme over `S` with generic fibre `ι : Aη ⟶ A`, and `B` an abelian scheme over `T`
with generic fibre `ι' : Bη ⟶ B`, such that `Bη` is the base change of `Aη` along `κ`, through
`γ`. A closed subscheme `V(J)` of `Aη` has good reduction at `g t` in `A` exactly when its inverse
image under `γ` has good reduction at `t` in `B`. Applied to `T = Spec 𝒪_{S,s}`, given a map of
function fields `κ` and the dimension bound, this would compute good reduction at `s` over the
local ring at `s`; that specialisation is not stated here. -/
theorem hasGoodReductionAt_comap_iff
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) (hT : topologicalKrullDim T ≤ 1)
    (A : AbelianScheme S) (B : AbelianScheme T) (g : T ⟶ S)
    {κ : Spec T.functionField ⟶ Spec S.functionField}
    (hκ : κ ≫ S.fromSpecStalk (genericPoint S) = T.fromSpecStalk (genericPoint T) ≫ g)
    {Aη Bη : Scheme.{u}} {ι : Aη ⟶ A.toOver.left} {q : Aη ⟶ Spec S.functionField}
    {ι' : Bη ⟶ B.toOver.left} {q' : Bη ⟶ Spec T.functionField}
    (h : IsPullback ι q A.toOver.hom (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' B.toOver.hom (T.fromSpecStalk (genericPoint T)))
    {γ : Bη ⟶ Aη} (hγ : IsPullback γ q' q κ) (J : Aη.IdealSheafData)
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ A.toOver.hom)] (t : T) :
    (J.comap γ).HasGoodReductionAt B.toOver.hom ι' t ↔
      J.HasGoodReductionAt A.toOver.hom ι (g t) := by
  -- The stalks of the Dedekind scheme `T` are valuation rings.
  have hT' (t : T) : ValuationRing (T.presheaf.stalk t) :=
    have (y : CodimensionOnePoint T) : IsDiscreteValuationRing (T.presheaf.stalk (y : T)) :=
      IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
    Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one hT t
  -- The base change `C = A ×_S T`, an abelian scheme over `T`.
  obtain ⟨C, g', hC⟩ : ∃ (C : AbelianScheme T) (g' : C.toOver.left ⟶ A.toOver.left),
      IsPullback g' C.toOver.hom A.toOver.hom g :=
    ⟨A.baseChange g, _, IsPullback.of_hasPullback A.toOver.hom g⟩
  -- The generic fibre of `C` maps to `Aη` by `δ`, and is also the base change of `Aη` along `κ`,
  -- so it is isomorphic to `Bη` over `K(T)`.
  let δ : pullback C.toOver.hom (T.fromSpecStalk (genericPoint T)) ⟶ Aη :=
    h.lift (pullback.fst _ _ ≫ g') (pullback.snd _ _ ≫ κ) (by
      rw [Category.assoc, hC.w, pullback.condition_assoc, Category.assoc, hκ])
  have hδ : IsPullback δ (pullback.snd _ _) q κ := by
    refine IsPullback.of_right ?_ (h.lift_snd _ _ _) h
    rw [h.lift_fst, hκ]
    exact (IsPullback.of_hasPullback _ _).paste_horiz hC
  have := hasGoodReductionAt_comap_iff_of_isIso hT C B (IsPullback.of_hasPullback _ _) h'
    (hδ.isoIsPullback _ _ hγ).hom (hδ.isoIsPullback_hom_snd _ _ hγ) (J.comap γ) (s := t)
  rw [← IdealSheafData.comap_comp, hδ.isoIsPullback_hom_fst _ _ hγ] at this
  exact this.symm.trans (IdealSheafData.hasGoodReductionAt_comap_iff hS J hT' hC h
    (IsPullback.of_hasPullback _ _) (h.lift_fst _ _ _) t)

end BaseChange

end AbelianScheme

end TauCeti.AlgebraicGeometry
