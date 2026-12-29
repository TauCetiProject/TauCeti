/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Basic
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Smooth
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Existence

/-!
# Coarse moduli schemes of quotient problems

Let `𝒫` be a moduli problem over `Ell/B` with an action of a group `H`, and let `𝒫/H` be a quotient
in the sense of Katz and Mazur (7.1.2). This file proves that the coarse moduli scheme of the
quotient is the quotient of the coarse moduli scheme (Katz–Mazur 8.1.5): the morphism
`M(𝒫) ⟶ M(𝒫/H)` is the categorical quotient by `H`. The base `B` is an arbitrary scheme, and nothing
is assumed about the order of `H` or its action. If `H` is finite and `M(𝒫)` is covered by invariant
affine opens, for instance if `𝒫` is affine over `Ell/B`, this gives an isomorphism

  `M(𝒫)/H ≅ M(𝒫/H)`.

A morphism out of `M(𝒫)` is a natural family of morphisms from the bases of the elliptic curves with
a `𝒫`-structure, so one has to show that an `H`-invariant natural family `g` on `𝒫` comes from a
unique natural family on `𝒫/H`. Let `δ` be a moduli problem which is étale and surjective over
`Ell/B` and represented by an object `U`; it exists over every base
(`TauCeti.AlgebraicGeometry.ModuliProblem.exists_representableBy_etale_surjective`). By definition
of `𝒫/H`, the morphism `𝕄(𝒫, δ) ⟶ 𝕄(𝒫/H, δ)` is the categorical quotient by `H`, so the value of `g`
on the universal structure over `𝕄(𝒫, δ)` factors through a morphism `v : 𝕄(𝒫/H, δ) ⟶ Z`. The
problem `(δ, δ)` is again representable, étale and surjective, so `𝕄(𝒫, δ, δ) ⟶ 𝕄(𝒫/H, δ, δ)` is
also a categorical quotient, and in particular an epimorphism. Hence `v` has the same composites
with the two projections from `𝕄(𝒫/H, δ, δ)`, and it descends to a natural family on `𝒫/H`. The
morphism `𝕄(𝒫, δ) ⟶ 𝕄(𝒫/H, δ)` need not be flat, so `𝒫/H`-structures need not come from
`𝒫`-structures fppf-locally; the argument does not use this.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.coarseQuotientIso`: the isomorphism
  `M(𝒫)/H ≅ M(𝒫/H)`, for a finite group `H` for which `M(𝒫)` is covered by invariant affine opens.
* `ModuliProblem.KatzMazurQuotientData.coarseModuliDataOfIsCategoricalQuotient`:
  a categorical quotient of `M(𝒫)` by `H`, as a coarse moduli scheme of `𝒫/H`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isCategoricalQuotient_map`: the
  morphism `M(𝒫) ⟶ M(𝒫/H)` is the categorical quotient by `H` in schemes.
* `TauCeti.AlgebraicGeometry.ModuliProblem.coarseModuli_quotient`: it is also the categorical
  quotient in schemes over `B`.
* `ModuliProblem.KatzMazurQuotientData.smoothOfRelativeDimension_one_structureMap`:
  if `H` is finite and `M(𝒫)` is a smooth relative curve over a locally Noetherian base with regular
  local rings, covered by invariant affine opens, then `M(𝒫/H)` is a smooth relative curve.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.1.2 and 8.1.5.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry.ModuliProblem

open RelRepData

variable {B : Scheme.{u}} {P P' : ModuliProblem B}

section Descent

variable {Q : ModuliProblem B} {D : P.RelRepData} {D' : P'.RelRepData} {q : P ⟶ P'}
  {DQ : Q.RelRepData} {U : EllObj B} {Z : Scheme.{u}}

/-- The value of a natural family `t` on the universal `𝒫'`-structure over `X`, composed with the
morphism `𝒫_X ⟶ 𝒫'_X` induced by `q`, is its value on the image under `q` of the universal
`𝒫`-structure. -/
private theorem base_map_mapRep_comp {t : ∀ X : EllObj B, P'.obj (op X) → (X.base ⟶ Z)}
    (ht : ∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P'.obj (op Y)), t X (P'.map f.op α) = f.base ≫ t Y α)
    (X : EllObj B) :
    (X.baseChangeFunctor.map (D.mapRep D' q X)).base ≫ t _ (D'.universal X) =
      t _ (q.app _ (D.universal X)) := by
  rw [← ht, map_baseChangeFunctor_map_mapRep]

/-- Let `𝒬` be represented by `U`, so that `(𝒬, 𝒬)` is represented over the scheme `𝒬_U`, by an
object `W` with two projections to `U`. Suppose that `𝒫_W ⟶ 𝒫'_W` is an epimorphism. If the value
on the universal `𝒫`-structure over `U` of a natural family `g` on `𝒫` factors through a morphism
`v` from `𝒫'_U`, then `v` identifies the points of `𝒫'_U` which carry the same `𝒫'`-structure.
Indeed two such points differ only by the choice of a `𝒬`-structure, so they come from a point of
`𝒫'_W`, and the two composites `𝒫'_W ⟶ 𝒫'_U ⟶ Z` agree after composition with `𝒫_W ⟶ 𝒫'_W`. -/
private theorem base_comp_eq_of_map_eq (R : Q.RepresentableBy U)
    (hUU : Epi ((U.baseChangeFunctor.obj (DQ.rep U)).baseChangeFunctor.map
      (D.mapRep D' q (U.baseChangeFunctor.obj (DQ.rep U)))).base)
    {g : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ Z)}
    (hg : ∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)), g X (P.map f.op α) = f.base ≫ g Y α)
    {v : (U.baseChangeFunctor.obj (D'.rep U)).base ⟶ Z}
    (hv : (U.baseChangeFunctor.map (D.mapRep D' q U)).base ≫ v = g _ (D.universal U))
    {Y : EllObj B} (k l : Y ⟶ U.baseChangeFunctor.obj (D'.rep U))
    (hkl : P'.map k.op (D'.universal U) = P'.map l.op (D'.universal U)) :
    k.base ≫ v = l.base ≫ v := by
  let W := U.baseChangeFunctor.obj (DQ.rep U)
  have hW (r : W ⟶ U) : (W.baseChangeFunctor.map (D.mapRep D' q W)).base ≫
      (D'.universalMap r).base ≫ v = g _ (D.universal W) := by
    rw [← Category.assoc, ← EllObj.comp_base, ← universalMap_comp_baseChangeFunctor_map_mapRep,
      EllObj.comp_base, Category.assoc, hv, ← hg, map_universalMap_universal]
  let pr := U.baseChangeFunctorHom (D'.rep U)
  let m : Y ⟶ W := DQ.classify (l ≫ pr) (R.homEquiv (k ≫ pr))
  let n := D'.classify m (P'.map k.op (D'.universal U))
  let r : W ⟶ U := R.homEquiv.symm (DQ.universal U)
  have hr : m ≫ r = k ≫ pr := R.homEquiv.injective <| by
    rw [R.homEquiv_comp, Equiv.apply_symm_apply, map_classify_universal]
  have hk : n ≫ D'.universalMap r = k := D'.hom_ext_universal
    (by rw [classify_comp_universalMap, classify_comp_baseChangeFunctorHom, hr])
    (by rw [classify_comp_universalMap, map_classify_universal])
  have hl : n ≫ D'.universalMap (U.baseChangeFunctorHom (DQ.rep U)) = l := D'.hom_ext_universal
    (by rw [classify_comp_universalMap, classify_comp_baseChangeFunctorHom,
      classify_comp_baseChangeFunctorHom])
    (by rw [classify_comp_universalMap, map_classify_universal, hkl])
  rw [← hk, ← hl, EllObj.comp_base, EllObj.comp_base, Category.assoc, Category.assoc,
    hUU.left_cancellation _ _ ((hW r).trans (hW _).symm)]

/-- Let `𝒬` be a rigidifier represented by `U`, and let `g` be a natural family of morphisms on `𝒫`
whose value on the universal `𝒫`-structure over `U` factors through a morphism `v` from `𝒫'_U`. If
`v` identifies the points of `𝒫'_U` which carry the same `𝒫'`-structure, then `g` comes from a
natural family on `𝒫'`. -/
private theorem exists_desc (R : Q.RepresentableBy U) (hf : DQ.HasProperty @Flat)
    (hl : DQ.HasProperty @LocallyOfFinitePresentation) (hs : DQ.HasProperty @Surjective)
    {g : ∀ X : EllObj B, P.obj (op X) → (X.base ⟶ Z)}
    (hg : ∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P.obj (op Y)), g X (P.map f.op α) = f.base ≫ g Y α)
    (v : (U.baseChangeFunctor.obj (D'.rep U)).base ⟶ Z)
    (hv : (U.baseChangeFunctor.map (D.mapRep D' q U)).base ≫ v = g _ (D.universal U))
    (hkl : ∀ {Y : EllObj B} (k l : Y ⟶ U.baseChangeFunctor.obj (D'.rep U)),
      P'.map k.op (D'.universal U) = P'.map l.op (D'.universal U) → k.base ≫ v = l.base ≫ v) :
    ∃ t : ∀ X : EllObj B, P'.obj (op X) → (X.base ⟶ Z),
      (∀ {X Y : EllObj B} (f : X ⟶ Y) (α : P'.obj (op Y)),
        t X (P'.map f.op α) = f.base ≫ t Y α) ∧ ∀ X α, t X (q.app (op X) α) = g X α := by
  let t := descInvariant v hkl fun X a ↦ DQ.isFppfLocallyPullback_universal R hf hl hs D' a
  have ht {X Y : EllObj B} (f : X ⟶ Y) (α : P'.obj (op Y)) :
      t X (P'.map f.op α) = f.base ≫ t Y α := (descInvariant_naturality v _ _ f α).symm
  refine ⟨t, ht, fun X α ↦ congrFun (congrFun (invariant_ext_of_isFppfLocallyPullback
    (t := fun X α ↦ t X (q.app (op X) α))
    (fun X a ↦ DQ.isFppfLocallyPullback_universal R hf hl hs D a)
    (fun f a ↦ by rw [← ht, NatTrans.naturality_apply]) (fun f a ↦ (hg f a).symm) ?_) X) α⟩
  rw [← hv, ← base_map_mapRep_comp (D' := D') ht]
  exact congrArg _ (descInvariant_self v _ _)

end Descent

namespace KatzMazurQuotientData

/-- **The coarse moduli scheme of a quotient problem is the quotient of the coarse moduli scheme**
(Katz–Mazur 8.1.5): if `K` exhibits `𝒫'` as the quotient `𝒫/H`, then the morphism `M(𝒫) ⟶ M(𝒫')` of
coarse moduli schemes induced by `𝒫 ⟶ 𝒫'` is the categorical quotient by the induced action of
`H`. -/
theorem isCategoricalQuotient_map {H : Type w} [Monoid H] (K : KatzMazurQuotientData P P' H)
    (C : CoarseModuliData P) (C' : CoarseModuliData P') :
    CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) (C.map C' K.q) := by
  obtain ⟨Q, U, DQ, ⟨R⟩, he, hs⟩ := exists_representableBy_etale_surjective B
  have hf : DQ.HasProperty @Flat :=
    DQ.hasProperty_iff.mpr fun X ↦ have := DQ.hasProperty_iff.mp he X; inferInstance
  have hl : DQ.HasProperty @LocallyOfFinitePresentation :=
    DQ.hasProperty_iff.mpr fun X ↦ have := DQ.hasProperty_iff.mp he X; inferInstance
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  -- `K` gives quotients by the morphisms `(mapRep _ _ _ U).left`, which are by definition the
  -- morphisms `(U.baseChangeFunctor.map (mapRep _ _ _ U)).base` in the descent lemmas
  have hU := K.isCategoricalQuotient_of_representableBy R DQ he hs
  have hUU := K.isCategoricalQuotient_of_representableBy (DQ.tensorRepresentableBy R)
    (DQ.tensor DQ) (he.tensor he) (hs.tensor hs)
  refine .of_existsUnique_comp_eq (fun h ↦ ?_) fun Z f hf' ↦ ?_
  · simp
  · let g (X : EllObj B) (α : P.obj (op X)) : X.base ⟶ Z := C.classify X α ≫ f
    have hg {X Y : EllObj B} (a : X ⟶ Y) (α : P.obj (op Y)) :
        g X (P.map a.op α) = a.base ≫ g Y α := by simp [g]
    have hinv (h : H) : (K.relRep.schemeAction K.act U h).asIso.hom ≫ g _ (K.relRep.universal U) =
        g _ (K.relRep.universal U) := by
      rw [schemeAction_asIso_hom]
      refine (base_map_mapRep_comp hg U).trans ?_
      dsimp only [g]
      rw [← C.classify_map_assoc C, ← CoarseModuliData.mapIso_hom, ← C.mapAut_apply_asIso]
      exact congrArg _ (hf' h)
    have hv := hU.comp_desc _ hinv
    obtain ⟨t, ht, htq⟩ := exists_desc R hf hl hs hg (hU.desc _ hinv) hv
      (base_comp_eq_of_map_eq R ⟨fun _ _ ↦ hUU.hom_ext⟩ hg hv)
    refine ⟨C'.desc t ht, C.hom_ext fun X α ↦ by simp [htq, g], fun φ hφ ↦
      C'.hom_ext fun X α ↦ ?_⟩
    rw [C'.classify_desc]
    have hφ' {X Y : EllObj B} (a : X ⟶ Y) (α : P'.obj (op Y)) :
        C'.classify X (P'.map a.op α) ≫ φ = a.base ≫ C'.classify Y α ≫ φ := by simp
    refine congrFun (congrFun (invariant_ext_of_isFppfLocallyPullback
      (t := fun X α ↦ C'.classify X α ≫ φ)
      (fun X a ↦ DQ.isFppfLocallyPullback_universal R hf hl hs K.relRep' a)
      (fun a α ↦ (hφ' a α).symm) (fun a α ↦ (ht a α).symm) (hU.hom_ext ?_)) X) α
    refine (base_map_mapRep_comp (t := fun X α ↦ C'.classify X α ≫ φ) hφ' U).trans
      (.trans ?_ (base_map_mapRep_comp ht U).symm)
    simp [htq, g, ← hφ]

/-- The morphism `M(𝒫) ⟶ M(𝒫')` of `isCategoricalQuotient_map` is also the categorical quotient by
`H` in schemes over `B`. -/
theorem isCategoricalQuotient_overHomMk_map {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P') :
    CategoryTheory.IsCategoricalQuotient (C.mapAutOver.comp K.act)
      (Over.homMk (C.map C' K.q) : Over.mk C.structureMap ⟶ Over.mk C'.structureMap) :=
  .of_map (Over.forget B) (fun h ↦ by ext1; simp) <| by
    rw [← MonoidHom.comp_assoc, C.forget_mapAut_comp_mapAutOver]
    exact K.isCategoricalQuotient_map C C'

/-- **A quotient of `M(𝒫)` by `H` is a coarse moduli scheme of `𝒫/H`** (Katz–Mazur 8.1.5): if
`q : M(𝒫) ⟶ M` is a categorical quotient by `H`, then `M` underlies coarse moduli data for `𝒫'`, for
which `q` is the morphism induced by `𝒫 ⟶ 𝒫'` (`map_coarseModuliDataOfIsCategoricalQuotient`). They
are transported from given coarse moduli data `C'` for `𝒫'`. -/
@[expose]
noncomputable def coarseModuliDataOfIsCategoricalQuotient {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    {M : Scheme.{u}} {q : C.M ⟶ M}
    (hq : CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) q) : CoarseModuliData P' :=
  C'.ofIso <| (K.isCategoricalQuotient_map C C').nonempty_isColimit.some
    |>.coconePointUniqueUpToIso hq.nonempty_isColimit.some

/-- The morphism of coarse moduli schemes induced by `𝒫 ⟶ 𝒫/H` is the given quotient morphism. -/
@[simp]
theorem map_coarseModuliDataOfIsCategoricalQuotient {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    {M : Scheme.{u}} {q : C.M ⟶ M}
    (hq : CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) q) :
    C.map (K.coarseModuliDataOfIsCategoricalQuotient C C' hq) K.q = q :=
  (C.map_ofIso C' _ K.q).trans <| (K.isCategoricalQuotient_map C C').nonempty_isColimit.some
    |>.comp_coconePointUniqueUpToIso_hom hq.nonempty_isColimit.some (SingleObj.star H)

/-- The given quotient morphism is a morphism over `B`. -/
@[simp]
theorem comp_coarseModuliDataOfIsCategoricalQuotient_structureMap {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    {M : Scheme.{u}} {q : C.M ⟶ M}
    (hq : CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) q) :
    q ≫ (K.coarseModuliDataOfIsCategoricalQuotient C C' hq).structureMap = C.structureMap :=
  (congrArg (· ≫ (K.coarseModuliDataOfIsCategoricalQuotient C C' hq).structureMap)
    (K.map_coarseModuliDataOfIsCategoricalQuotient C C' hq)).symm.trans (C.map_structureMap _ K.q)

/-- The classifying morphism of the `𝒫/H`-structure given by a `𝒫`-structure `α` is that of `α`
followed by the given quotient morphism. -/
@[simp]
theorem coarseModuliDataOfIsCategoricalQuotient_classify {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    {M : Scheme.{u}} {q : C.M ⟶ M}
    (hq : CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) q) (X : EllObj B)
    (α : P.obj (op X)) :
    (K.coarseModuliDataOfIsCategoricalQuotient C C' hq).classify X (K.q.app _ α) =
      C.classify X α ≫ q :=
  (C.classify_map _ K.q X α).symm.trans
    (congrArg (C.classify X α ≫ ·) (K.map_coarseModuliDataOfIsCategoricalQuotient C C' hq))

/-- **Smoothness of the coarse moduli scheme of a quotient problem.** Let `B` be locally Noetherian
with regular local rings, let `H` be finite, and let `M(𝒫)` be a smooth relative curve over `B`
which is covered by invariant affine opens, for instance an affine one. Then `M(𝒫/H)` is a smooth
relative curve over `B`. The order of `H` need not be invertible on `B`. -/
theorem smoothOfRelativeDimension_one_structureMap {H : Type w} [Group H] [Finite H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    [IsLocallyNoetherian B] [∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)]
    [SmoothOfRelativeDimension 1 C.structureMap]
    (hC : InvariantQuotient.HasInvariantAffineCover (C.mapAut.comp K.act)) :
    SmoothOfRelativeDimension 1 C'.structureMap :=
  InvariantQuotient.smoothOfRelativeDimension_one_of_isCategoricalQuotient C.structureMap
    C'.structureMap (C.mapAutOver.comp K.act)
    (by rwa [← MonoidHom.comp_assoc, C.forget_mapAut_comp_mapAutOver]) _
    (K.isCategoricalQuotient_overHomMk_map C C')

section Finite

variable {H : Type v} [Group H] (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P)
  (C' : CoarseModuliData P')

variable [Finite H] (hC : InvariantQuotient.HasInvariantAffineCover (C.mapAut.comp K.act))

/-- **The isomorphism `M(𝒫)/H ≅ M(𝒫/H)`** (Katz–Mazur 8.1.5), for a finite group `H` such that the
coarse moduli scheme `M(𝒫)` is covered by invariant affine opens, for instance if `𝒫` is affine over
`Ell/B` (`CoarseModuliData.hasInvariantAffineCover`). It identifies the projection
`M(𝒫) ⟶ M(𝒫)/H` with the morphism induced by `𝒫 ⟶ 𝒫/H`
(`projection_comp_coarseQuotientIso_hom`). -/
noncomputable def coarseQuotientIso :
    InvariantQuotient.quotient (C.mapAut.comp K.act) ≅ C'.M :=
  (InvariantQuotient.isCategoricalQuotient_projection hC).nonempty_isColimit.some
    |>.coconePointUniqueUpToIso (K.isCategoricalQuotient_map C C').nonempty_isColimit.some

/-- The projection `M(𝒫) ⟶ M(𝒫)/H` followed by `coarseQuotientIso` is the morphism induced by
`𝒫 ⟶ 𝒫/H`. -/
@[reassoc (attr := simp)]
theorem projection_comp_coarseQuotientIso_hom :
    InvariantQuotient.projection _ hC ≫ (K.coarseQuotientIso C C' hC).hom = C.map C' K.q :=
  (InvariantQuotient.isCategoricalQuotient_projection hC).nonempty_isColimit.some
    |>.comp_coconePointUniqueUpToIso_hom
      (K.isCategoricalQuotient_map C C').nonempty_isColimit.some (SingleObj.star H)

/-- The morphism induced by `𝒫 ⟶ 𝒫/H` followed by the inverse of `coarseQuotientIso` is the
projection `M(𝒫) ⟶ M(𝒫)/H`. -/
@[reassoc (attr := simp)]
theorem map_comp_coarseQuotientIso_inv :
    C.map C' K.q ≫ (K.coarseQuotientIso C C' hC).inv = InvariantQuotient.projection _ hC := by
  rw [Iso.comp_inv_eq, projection_comp_coarseQuotientIso_hom]

include hC in
/-- For a finite group `H` such that `M(𝒫)` is covered by invariant affine opens, the morphism
`M(𝒫) ⟶ M(𝒫/H)` is integral. -/
theorem isIntegralHom_map : IsIntegralHom (C.map C' K.q) := by
  rw [← K.projection_comp_coarseQuotientIso_hom C C' hC]
  infer_instance

end Finite

end KatzMazurQuotientData

/-- **The coarse moduli scheme of a quotient problem is the quotient over `B`** (Katz–Mazur 8.1.5),
in terms of classifying morphisms: there are an action `ρ` of `H` on `M(𝒫)` over `B` and a morphism
`q : M(𝒫) ⟶ M(𝒫/H)` over `B`, compatible with the action on `𝒫`, with `𝒫 ⟶ 𝒫/H` and with the
classifying morphisms, such that `q` is the categorical quotient by `ρ` in schemes over `B`. They
are the morphisms of `KatzMazurQuotientData.isCategoricalQuotient_overHomMk_map`. -/
theorem coarseModuli_quotient {H : Type w} [Monoid H] (K : KatzMazurQuotientData P P' H)
    (C : CoarseModuliData P) (C' : CoarseModuliData P') :
    ∃ (ρ : H →* Aut (Over.mk C.structureMap))
      (q : Over.mk C.structureMap ⟶ Over.mk C'.structureMap),
      (∀ (h : H) X α, C.classify X α ≫ (ρ h).asIso.hom.left =
        C.classify X ((K.act h).asIso.hom.app _ α)) ∧
      (∀ X α, C.classify X α ≫ q.left = C'.classify X (K.q.app _ α)) ∧
        CategoryTheory.IsCategoricalQuotient ρ q :=
  ⟨_, _, by simp, by simp, K.isCategoricalQuotient_overHomMk_map C C'⟩

end TauCeti.AlgebraicGeometry.ModuliProblem
