/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Existence

/-!
# The universal property of Katz–Mazur quotients

Let `q : 𝒫 ⟶ 𝒫/H` be the quotient of a relatively representable moduli problem over `Ell/B` by an
action of a group `H`, in the sense of Katz and Mazur (`ModuliProblem.KatzMazurQuotientData`). The
definition only says that `𝒫_U ⟶ (𝒫/H)_U` is the categorical quotient by `H` when the object `U` of
`Ell/B` represents a moduli problem which is étale and surjective over `Ell/B`. This file proves
that `q` is the categorical quotient among relatively representable moduli problems (Katz–Mazur
7.1.3): every `H`-invariant morphism `g : 𝒫 ⟶ F` to a relatively representable moduli problem
factors uniquely through `q`. In particular `𝒫/H` is determined by the action up to a unique
isomorphism. The base `B` is an arbitrary scheme, and nothing is assumed about the order of `H`,
about its action, or about `𝒫` being affine.

Let `δ` be a moduli problem which is étale and surjective over `Ell/B` and represented by an object
`U`; it exists over every base
(`TauCeti.AlgebraicGeometry.ModuliProblem.exists_representableBy_etale_surjective_quasiCompact`).
By definition of `𝒫/H`, the morphism `𝒫_U ⟶ F_U` induced by `g` factors through a morphism
`(𝒫/H)_U ⟶ F_U`, that is, through an `F`-structure `v` over `(𝒫/H)_U`. The problem `(δ, δ)` is again
representable, étale and surjective, so for the object `W` representing it, `𝒫_W ⟶ (𝒫/H)_W` is also
a categorical quotient, and in particular an epimorphism. Hence the two pull-backs of `v` to
`(𝒫/H)_W` agree, and `v` descends to a morphism `𝒫/H ⟶ F`
(`TauCeti.AlgebraicGeometry.ModuliProblem.existsUnique_app_eq_of_isFppfLocallyPullback`). The
morphism `𝒫_U ⟶ (𝒫/H)_U` need not be flat, so `𝒫/H`-structures need not come from `𝒫`-structures
fppf-locally; the argument does not use this.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.desc`: the morphism `𝒫/H ⟶ F`
  induced by an invariant morphism `𝒫 ⟶ F`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isoOfIso`: the isomorphism
  `𝒫/H ≅ 𝒬/H` induced by an equivariant isomorphism `𝒫 ≅ 𝒬`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.iso`: the isomorphism between two
  quotients of `𝒫` by the same action.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.existsUnique_desc`: the universal
  property of `𝒫/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.hom_ext`: a morphism from `𝒫/H` is
  determined by its composite with the quotient morphism.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 7.1.2 and 7.1.3.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u w

namespace TauCeti.AlgebraicGeometry.ModuliProblem

open RelRepData

variable {B : Scheme.{u}} {P P' F : ModuliProblem B}

section Descent

variable {Q : ModuliProblem B} {D : P.RelRepData} {D' : P'.RelRepData} {q : P ⟶ P'}
  {DQ : Q.RelRepData} {U : EllObj B}

/-- Let `𝒬` be represented by `U`, so that `(𝒬, 𝒬)` is represented over the scheme `𝒬_U`, by an
object `W` with two projections to `U`. Suppose that `𝒫_W ⟶ 𝒫'_W` is an epimorphism. If the value
at the universal `𝒫`-structure over `U` of a morphism `g : 𝒫 ⟶ F` is the pull-back of an
`F`-structure `v` over `𝒫'_U`, then `v` has the same pull-backs along two arrows along which the
universal `𝒫'`-structure has the same pull-backs. Indeed two such arrows differ only by the choice
of a `𝒬`-structure, so they come from an arrow to `𝒫'_W`, and the two pull-backs of `v` to `𝒫'_W`
have the same pull-back to `𝒫_W`. -/
private theorem map_eq_of_map_universal_eq (D'' : F.RelRepData) (R : Q.RepresentableBy U)
    (hW : Epi (D.mapRep D' q (U.baseChangeFunctor.obj (DQ.rep U)))) {g : P ⟶ F}
    {v : F.obj (op (U.baseChangeFunctor.obj (D'.rep U)))}
    (hv : F.map (U.baseChangeFunctor.map (D.mapRep D' q U)).op v = g.app _ (D.universal U))
    {Y : EllObj B} (k l : Y ⟶ U.baseChangeFunctor.obj (D'.rep U))
    (hkl : P'.map k.op (D'.universal U) = P'.map l.op (D'.universal U)) :
    F.map k.op v = F.map l.op v := by
  let W := U.baseChangeFunctor.obj (DQ.rep U)
  have key (r : W ⟶ U) : F.map (W.baseChangeFunctor.map (D.mapRep D' q W)).op
      (F.map (D'.universalMap r).op v) = g.app _ (D.universal W) := by
    rw [← Functor.map_comp_apply, ← op_comp, ← universalMap_comp_baseChangeFunctor_map_mapRep,
      op_comp, Functor.map_comp_apply, hv, ← NatTrans.naturality_apply, map_universalMap_universal]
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
  rw [← hk, ← hl, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
    D''.map_baseChangeFunctor_map_injective _ ((key r).trans (key _).symm)]

end Descent

namespace KatzMazurQuotientData

variable {H : Type w} [Monoid H] (K : KatzMazurQuotientData P P' H)

/-- **The universal property of `𝒫/H`** (Katz–Mazur 7.1.3): if `K` exhibits `𝒫'` as the quotient
`𝒫/H`, every `H`-invariant morphism from `𝒫` to a relatively representable moduli problem factors
uniquely through the quotient morphism `𝒫 ⟶ 𝒫'`. -/
theorem existsUnique_desc (D'' : F.RelRepData) (g : P ⟶ F)
    (hg : ∀ h : H, (K.act h).asIso.hom ≫ g = g) : ∃! ψ : P' ⟶ F, K.q ≫ ψ = g := by
  obtain ⟨Q, U, DQ, ⟨R⟩, he, hs, -⟩ := exists_representableBy_etale_surjective_quasiCompact B
  have hf : DQ.HasProperty @Flat := he.mono fun _ _ f (_ : Etale f) ↦ inferInstance
  have hl : DQ.HasProperty @LocallyOfFinitePresentation :=
    he.mono fun _ _ f (_ : Etale f) ↦ inferInstance
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hU := K.isCategoricalQuotient_of_representableBy R DQ he hs
  have hW := K.isCategoricalQuotient_of_representableBy (DQ.tensorRepresentableBy R)
    (DQ.tensor DQ) (he.tensor he) (hs.tensor hs)
  have hepi {X : EllObj B} (h : CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act X)
      (K.relRep.mapRep K.relRep' K.q X).left) : Epi (K.relRep.mapRep K.relRep' K.q X) :=
    have : Epi (K.relRep.mapRep K.relRep' K.q X).left := ⟨fun _ _ ↦ h.hom_ext⟩
    Over.epi_of_epi_left _
  have := hepi hU
  have cover {P : ModuliProblem B} (D : P.RelRepData) (X : EllObj B) (a : P.obj (op X)) :
      IsFppfLocallyPullback (D.universal U) a := DQ.isFppfLocallyPullback_universal R hf hl hs D a
  have hq {φ : P' ⟶ F} : F.map (U.baseChangeFunctor.map (K.relRep.mapRep K.relRep' K.q U)).op
      (φ.app _ (K.relRep'.universal U)) = (K.q ≫ φ).app _ (K.relRep.universal U) := by
    rw [← NatTrans.naturality_apply, map_baseChangeFunctor_map_mapRep, NatTrans.comp_app_apply]
  -- the invariant morphism `𝒫_U ⟶ F_U` induced by `g` factors through the quotient `𝒫'_U`
  have hinv (h : H) := schemeAction_asIso_hom_comp_mapRep_left (D := K.relRep) (D' := D'') (hg h) U
  let t : K.relRep'.rep U ⟶ D''.rep U := Over.homMk (hU.desc _ hinv) <| hU.hom_ext <| by
    rw [reassoc_of% hU.comp_desc _ hinv, Over.w, Over.w]
  have ht : K.relRep.mapRep K.relRep' K.q U ≫ t = K.relRep.mapRep D'' g U :=
    Over.OverMorphism.ext (hU.comp_desc _ hinv)
  have hv : F.map (U.baseChangeFunctor.map (K.relRep.mapRep K.relRep' K.q U)).op
      ((D''.representableBy U).homEquiv t) = g.app _ (K.relRep.universal U) := by
    rw [map_baseChangeFunctor_map_homEquiv, ht, homEquiv_mapRep]
  obtain ⟨ψ, hψ, -⟩ := existsUnique_app_eq_of_isFppfLocallyPullback D'' _
    (map_eq_of_map_universal_eq D'' R (hepi hW) hv) (cover K.relRep')
  refine ⟨ψ, hom_ext_of_isFppfLocallyPullback D'' (cover K.relRep) ?_, fun ψ' hψ' ↦
    hom_ext_of_isFppfLocallyPullback D'' (cover K.relRep') ?_⟩
  · rw [← hq, hψ, hv]
  · refine D''.map_baseChangeFunctor_map_injective (K.relRep.mapRep K.relRep' K.q U) ?_
    rw [hq, hψ', hψ, hv]

/-- Morphisms from `𝒫/H` to a relatively representable moduli problem are equal when their
composites with the quotient morphism are. -/
theorem hom_ext (D'' : F.RelRepData) {a b : P' ⟶ F} (hab : K.q ≫ a = K.q ≫ b) : a = b :=
  (K.existsUnique_desc D'' (K.q ≫ b) fun h ↦ K.act_asIso_hom_comp_q_assoc h b).unique hab rfl

/-- The morphism `𝒫/H ⟶ F` induced by an `H`-invariant morphism `g` from `𝒫` to a relatively
representable moduli problem `F`. It is the unique one whose composite with the quotient morphism is
`g` (`q_comp_desc`, `hom_ext`). -/
noncomputable def desc (D'' : F.RelRepData) (g : P ⟶ F)
    (hg : ∀ h : H, (K.act h).asIso.hom ≫ g = g) : P' ⟶ F :=
  (K.existsUnique_desc D'' g hg).choose

/-- The quotient morphism followed by the morphism induced by `g` is `g`. -/
@[reassoc (attr := simp)]
theorem q_comp_desc (D'' : F.RelRepData) (g : P ⟶ F)
    (hg : ∀ h : H, (K.act h).asIso.hom ≫ g = g) : K.q ≫ K.desc D'' g hg = g :=
  (K.existsUnique_desc D'' g hg).choose_spec.1

section Uniqueness

section IsoOfIso

variable {Q Q' : ModuliProblem B} (K' : KatzMazurQuotientData Q Q' H) (e : P ≅ Q)
  (h : ∀ x : H, (K.act x).asIso.hom ≫ e.hom = e.hom ≫ (K'.act x).asIso.hom)

/-- An equivariant isomorphism `𝒫 ≅ 𝒬` induces an isomorphism `𝒫/H ≅ 𝒬/H` of Katz–Mazur quotients,
the unique one compatible with the quotient morphisms (`q_comp_isoOfIso_hom`). -/
noncomputable def isoOfIso : P' ≅ Q' where
  hom := K.desc K'.relRep' (e.hom ≫ K'.q) fun x ↦ by
    rw [reassoc_of% h, K'.act_asIso_hom_comp_q]
  inv := K'.desc K.relRep' (e.inv ≫ K.q) fun x ↦ by
    rw [← cancel_epi e.hom, ← reassoc_of% h, e.hom_inv_id_assoc,
      K.act_asIso_hom_comp_q]
  hom_inv_id := K.hom_ext K.relRep' (by simp)
  inv_hom_id := K'.hom_ext K'.relRep' (by simp)

/-- The first quotient morphism followed by `isoOfIso` is `e` followed by the second. -/
@[reassoc (attr := simp)]
theorem q_comp_isoOfIso_hom : K.q ≫ (K.isoOfIso K' e h).hom = e.hom ≫ K'.q := by
  simp [isoOfIso]

/-- The second quotient morphism followed by the inverse of `isoOfIso` is the inverse of `e`
followed by the first. -/
@[reassoc (attr := simp)]
theorem q_comp_isoOfIso_inv : K'.q ≫ (K.isoOfIso K' e h).inv = e.inv ≫ K.q := by
  simp [isoOfIso]

end IsoOfIso

variable {P'' : ModuliProblem B} (K' : KatzMazurQuotientData P P'' H) (h : K.act = K'.act)

/-- **Uniqueness of `𝒫/H`**: two Katz–Mazur quotients of `𝒫` by the same action of `H` are
isomorphic, by the unique isomorphism compatible with the quotient morphisms (`q_comp_iso_hom`). -/
noncomputable def iso : P' ≅ P'' :=
  K.isoOfIso K' (Iso.refl P) (by simp [h])

/-- The first quotient morphism followed by the comparison isomorphism is the second. -/
@[reassoc (attr := simp)]
theorem q_comp_iso_hom : K.q ≫ (K.iso K' h).hom = K'.q := by
  simp [iso]

/-- The second quotient morphism followed by the inverse of the comparison isomorphism is the
first. -/
@[reassoc (attr := simp)]
theorem q_comp_iso_inv : K'.q ≫ (K.iso K' h).inv = K.q := by
  simp [iso]

end Uniqueness

end KatzMazurQuotientData

end TauCeti.AlgebraicGeometry.ModuliProblem
