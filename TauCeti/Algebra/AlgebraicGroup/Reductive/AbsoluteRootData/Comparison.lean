/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Conjugation
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# The based root datum of a reductive group does not depend on choices

An absolute root datum `D` of a reductive group `G` over a field `k`
(`TauCeti.AbsoluteRootData`) consists of a torus `T` of `G` which is maximal over an algebraic
closure, and a based root datum `Ψ` with an identification of its weights with the characters of
`T`. This file compares two of them: `D` for a group `G`, and `D'` for a group `G'`, through an
isomorphism `ψ : G ≃ G'` over the algebraic closure. If `G' = G` and `ψ` is the identity, this
compares the based root data of `G` given by two choices of a torus and a base. In general `ψ` is
given by its coordinate map `e`, from the coordinate algebra of `G'` to that of `G`.

Over the algebraic closure there is a point `g` of `G'` with `ψ(T) = g T' g⁻¹`, and `ψ` and
conjugation by `g` identify `X^*(T)` with `X^*(T')`. This matches the roots, and it matches the
reflections because it matches the absolute Weyl groups, so it is an equivalence of root data.
Another choice of `g` changes it by an element of the Weyl group. As the Weyl group permutes the
bases simply transitively, exactly one of these equivalences matches the bases. This is the
canonical equivalence `D.comparison D' e`. It does not change if `ψ` is composed with an inner
automorphism of `G`.

Let `σ` be an absolute Galois automorphism for which `σ(ψ)` and `ψ` differ by an inner automorphism
of `G`. If `ψ` is defined over `k`, this holds for all `σ`. Then `D.comparison D' e` intertwines the
actions of `σ` on the characters of the tori up to the Weyl group, and the actions on the based root
data exactly. Hence the based root datum with its Galois action, from which the dual group and the
`L`-group are constructed, depends only on `G`, up to a canonical isomorphism, and it is the same
for the inner forms of `G`.

## Main definitions

* `TauCeti.AbsoluteRootData.IsConjugation`: an equivalence between two absolute root data is induced
  by `ψ` and conjugation by a point over the algebraic closure.
* `TauCeti.AbsoluteRootData.comparison`: the canonical equivalence of based root data.

## Main results

* `TauCeti.AbsoluteRootData.characterMulEquiv_mem_absoluteWeylGroup_iff`: an automorphism of the
  root datum acts on the characters of the torus through the absolute Weyl group exactly when it
  belongs to the Weyl group of the root datum.
* `TauCeti.AbsoluteRootData.isConjugation_self_iff`: the automorphisms of one absolute root datum
  induced by conjugation through the identity of `G` are the Weyl group.
* `TauCeti.AbsoluteRootData.exists_characterMulEquiv_weightEquiv_eq`: the isomorphisms of characters
  induced by conjugation come from equivalences of root data.
* `TauCeti.AbsoluteRootData.existsUnique_isConjugation_map_base_eq`: exactly one equivalence is
  induced by conjugation and matches the bases.
* `TauCeti.AbsoluteRootData.comparison_self`, `TauCeti.AbsoluteRootData.comp_comparison` and
  `TauCeti.AbsoluteRootData.symm_comparison`: the canonical equivalences are compatible.
* `TauCeti.AbsoluteRootData.comparison_trans_conjIso`: the canonical equivalence only depends on `ψ`
  up to inner automorphisms.
* `TauCeti.AbsoluteRootData.comparison_conjIso`: the canonical equivalence of an absolute root datum
  with itself through an inner automorphism is the identity.
* `TauCeti.AbsoluteRootData.IsConjugation.torusGaloisAction_mul_inv_mem_weylGroup`: conjugations
  intertwine the actions on the root data of the tori, up to the Weyl group, of the Galois
  automorphisms which change `ψ` by an inner automorphism.
  `TauCeti.AbsoluteRootData.IsConjugation.torusGaloisAction_mul_inv_autCongr_mul_mem_weylGroup` is
  the statement for a Galois automorphism which changes `ψ` by any automorphism of `G` that acts on
  the root datum of `D`.
* `TauCeti.AbsoluteRootData.autCongr_comparison_eq_galoisAction`: an automorphism of the root datum
  of `D` which the canonical equivalence carries to the Galois action on the torus of `D'`, up to
  the Weyl group, determines the Galois action on the based root datum of `D'`.
* `TauCeti.AbsoluteRootData.autCongr_comparison_galoisAction`: the canonical equivalence intertwines
  the actions of these Galois automorphisms on the based root data, and
  `TauCeti.AbsoluteRootData.autCongr_comparison_dualGaloisAction` states this for the duals.
* `TauCeti.AbsoluteRootData.galoisAction_eq_one_congr`: a Galois automorphism which changes `ψ` by
  an inner automorphism acts trivially on the based root datum of `D` exactly when it does on that
  of `D'`.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10 and §21.1.
-/

public section

open CategoryTheory RootPairing
open scoped TensorProduct

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H H' H'' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H' ι' X' Y')
  (D'' : AbsoluteRootData H'' ι'' X'' Y'')
  (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
  (e' : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H''.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj)

/-! ### The absolute Weyl group -/

/-- The root datum transported to the characters of the torus. -/
private noncomputable abbrev characterDatum : RootDatum ι
    (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus))
    (Module.Dual ℤ
      (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus))) :=
  D.rootDatum.mapDual (.refl ι) D.characterEquiv

/-- The equivalence of the root datum with its transport to the characters of the torus. -/
private noncomputable abbrev characterDatumEquiv : D.rootDatum.Equiv D.characterDatum :=
  D.rootDatum.equivMapDual (.refl ι) D.characterEquiv

/-- The characters of the torus, with the type tags `Multiplicative (Additive _)` which arise from
the weight lattice of `D.characterDatum`. -/
private noncomputable abbrev characterTag :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
      Multiplicative (CommHopfAlgCat.additiveCharacterGroup
        (CommHopfAlgCat.quotient H.obj D.torus)) :=
  (MulEquiv.multiplicativeAdditive _).symm

/-- `D.torusRestriction` with the type tags of `D.characterTag`. -/
private noncomputable abbrev taggedTorusRestriction :=
  (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure k) (AlgebraicClosure k)
    D.characterTag).toBialgHom.comp D.torusRestriction

private theorem toMulAut_autCongr_characterDatumEquiv (f : D.rootDatum.Aut) :
    MulDistribMulAction.toMulAut D.characterDatum.Aut (Multiplicative
        (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus)))
        (D.characterDatumEquiv.autCongr f) =
      (D.characterTag.symm.trans (D.characterMulEquiv D f.weightEquiv)).trans D.characterTag := by
  ext1 χ
  obtain ⟨x, rfl⟩ : ∃ x, Multiplicative.ofAdd (D.characterEquiv x) = χ :=
    ⟨D.characterEquiv.symm χ.toAdd, by rw [LinearEquiv.apply_symm_apply, ofAdd_toAdd]⟩
  have he (x : X) : D.characterDatumEquiv.weightEquiv x = D.characterEquiv x :=
    LinearEquiv.congr_fun (D.rootDatum.equivMapDual_weightEquiv _ _) x
  have hsmul := (D.characterDatumEquiv.autCongr_smul f x).trans (he (f • x))
  rw [he] at hsmul
  simp only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
    ← Multiplicative.ofAdd_smul, hsmul, ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply,
    MulEquiv.symm_symm, MulEquiv.trans_apply, MulEquiv.multiplicativeAdditive_apply, toAdd_ofAdd,
    characterMulEquiv_apply, MulEquiv.multiplicativeAdditive_symm_apply, ofMul_toMul]

private theorem nontrivialAdjointWeights_taggedTorusRestriction :
    Derivation.nontrivialAdjointWeights D.taggedTorusRestriction =
      Set.range fun i ↦ Multiplicative.ofAdd (D.characterDatum.root i) := by
  ext χ
  obtain ⟨χ, rfl⟩ := D.characterTag.surjective χ
  have hχ := D.torus.mem_absoluteRoots_iff D.isTorus (χ := .ofMul χ)
  rw [toMul_ofMul, ← torusRestriction_def] at hχ
  rw [MulEquiv.mem_nontrivialAdjointWeights_domCongr_iff, ← hχ, D.mem_absoluteRoots_iff]
  refine exists_congr fun i ↦ ?_
  simp only [mapDual_root_apply, _root_.Equiv.refl_symm, _root_.Equiv.refl_apply,
    MulEquiv.multiplicativeAdditive_symm_apply, Multiplicative.ofAdd.injective.eq_iff]

/-- **An automorphism of the root datum acts on the characters of the torus through the absolute
Weyl group exactly when it belongs to the Weyl group of the root datum.** -/
theorem characterMulEquiv_mem_absoluteWeylGroup_iff {f : D.rootDatum.Aut} :
    D.characterMulEquiv D f.weightEquiv ∈ D.torus.absoluteWeylGroup D.isTorus ↔
      f ∈ D.rootDatum.weylGroup := by
  have hsurj := D.torusRestriction_surjective
  have hsurj' : Function.Surjective D.taggedTorusRestriction :=
    (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure k) (AlgebraicClosure k)
      D.characterTag).surjective.comp hsurj
  -- The statement can be tested on the root datum transported to the characters of the torus.
  have key (f : D.rootDatum.Aut) :
      D.characterMulEquiv D f.weightEquiv ∈ D.torus.absoluteWeylGroup D.isTorus ↔
        MulDistribMulAction.toMulAut D.characterDatum.Aut _ (D.characterDatumEquiv.autCongr f) ∈
          BialgHom.weylGroup D.taggedTorusRestriction hsurj' := by
    rw [toMulAut_autCongr_characterDatumEquiv, D.torus.absoluteWeylGroup_def,
      (BialgHom.isConjugationEquiv_domCongr _ _).symm_trans_trans_mem_weylGroup_iff hsurj hsurj']
    simp only [torusRestriction_def]
  have hrefl (i : ι) : MulDistribMulAction.toMulAut D.characterDatum.Aut _
      (Equiv.reflection D.characterDatum i) ∈
        BialgHom.weylGroup D.taggedTorusRestriction hsurj' := by
    have h := (key (Equiv.reflection D.rootDatum i)).mp <| by
      rw [Equiv.reflection_weightEquiv]
      exact D.characterMulEquiv_reflection_mem_absoluteWeylGroup i
    rwa [Equiv.autCongr_reflection, D.rootDatum.equivMapDual_indexEquiv] at h
  -- The group is smooth and connected over the algebraic closure.
  have hH := (reductiveCommHopfAlgProperty_iff k H).mp D.reductive
  have hsmooth : Algebra.Smooth k H.obj := hH.1
  have hconn : ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] H.obj)) :=
    hH.2.1.connectedSpace_algebraicClosureBaseChange
  have := D.characterDatumEquiv.isReduced
  rw [key, BialgHom.weylGroup_eq_map_weylGroup
    D.nontrivialAdjointWeights_taggedTorusRestriction hrefl, Subgroup.mem_map_iff_mem
      MulDistribMulAction.toMulAut_multiplicative_injective,
    ← D.characterDatumEquiv.map_weylGroup]
  exact Subgroup.mem_map_iff_mem
    (f := (D.characterDatumEquiv.autCongr : D.rootDatum.Aut →* D.characterDatum.Aut))
    D.characterDatumEquiv.autCongr.injective

/-! ### Equivalences of root data induced by conjugation -/

/-- Let `D` and `D'` be absolute root data of `G` and `G'`, with tori `T` and `T'`, and let `e` be
the coordinate map of an isomorphism `ψ : G ≃ G'` over the algebraic closure. An equivalence `f`
between `D` and `D'` is **induced by conjugation** through `ψ` if it is so on the characters of the
tori: some point `g` of `G'` over the algebraic closure satisfies `ψ(T) = g T' g⁻¹`, and the weight
map `X^*(T) → X^*(T')` is the pullback of characters along `T' → T`, `t ↦ ψ⁻¹(g t g⁻¹)`. For two
absolute root data of the same group, `ψ` is usually the identity. -/
def IsConjugation (f : D.rootDatum.Equiv D'.rootDatum) : Prop :=
  HopfIdeal.IsCharacterConjugation e D.isTorus D'.isTorus (D.characterMulEquiv D' f.weightEquiv)

variable {D D' D'' e e'}

/-- An equivalence of absolute root data is induced by conjugation exactly when it is so on the
characters of the tori. -/
theorem isConjugation_iff {f : D.rootDatum.Equiv D'.rootDatum} :
    D.IsConjugation D' e f ↔ HopfIdeal.IsCharacterConjugation e D.isTorus D'.isTorus
      (D.characterMulEquiv D' f.weightEquiv) :=
  Iff.rfl

/-- **The automorphisms of an absolute root datum induced by conjugation through the identity of `G`
are the Weyl group.** -/
theorem isConjugation_self_iff {f : D.rootDatum.Aut} :
    D.IsConjugation D (.refl _) f ↔ f ∈ D.rootDatum.weylGroup := by
  rw [isConjugation_iff, HopfIdeal.isCharacterConjugation_self_iff,
    characterMulEquiv_mem_absoluteWeylGroup_iff]

variable (D) in
/-- The identity of an absolute root datum is induced by conjugation through the identity of `G`. -/
theorem isConjugation_id : D.IsConjugation D (.refl _) (Equiv.id D.rootDatum) := by
  rw [← Equiv.one_eq_id]
  exact isConjugation_self_iff.mpr (one_mem _)

/-- **Changing `ψ` by an inner automorphism of `G` does not change the equivalences induced by
conjugation**: `ψ` and `ψ ∘ Ad(g)` induce the same ones. -/
@[simp]
theorem isConjugation_trans_conjIso_iff {f : D.rootDatum.Equiv D'.rootDatum}
    (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    D.IsConjugation D' (e ≪≫ GaloisPoints.conjIso g) f ↔ D.IsConjugation D' e f := by
  rw [isConjugation_iff, HopfIdeal.isCharacterConjugation_trans_conjIso_iff, isConjugation_iff]

/-- The inverse of an equivalence induced by conjugation through `ψ` is induced by conjugation
through `ψ⁻¹`. -/
theorem IsConjugation.symm {f : D.rootDatum.Equiv D'.rootDatum} (h : D.IsConjugation D' e f) :
    D'.IsConjugation D e.symm (RootPairing.Equiv.symm _ _ f) := by
  rw [isConjugation_iff, Equiv.weightEquiv_symm, characterMulEquiv_symm]
  exact (isConjugation_iff.mp h).symm

/-- Equivalences induced by conjugation compose: if `f` is induced through `ψ : G ≃ G'` and `f'`
through `ψ' : G' ≃ G''`, then the composite is induced through `ψ' ∘ ψ`. -/
theorem IsConjugation.comp {f' : D'.rootDatum.Equiv D''.rootDatum}
    {f : D.rootDatum.Equiv D'.rootDatum} (hf' : D'.IsConjugation D'' e' f')
    (hf : D.IsConjugation D' e f) : D.IsConjugation D'' (e' ≪≫ e) (Equiv.comp f' f) := by
  rw [isConjugation_iff, Equiv.weightEquiv_comp, D.characterMulEquiv_trans D' D'']
  exact (isConjugation_iff.mp hf).trans (isConjugation_iff.mp hf')

/-- **Two equivalences induced by conjugation through the same `ψ` differ by an element of the Weyl
group.** -/
theorem IsConjugation.exists_weylGroup_comp_eq {f f' : D.rootDatum.Equiv D'.rootDatum}
    (hf : D.IsConjugation D' e f) (hf' : D.IsConjugation D' e f') :
    ∃ w ∈ D'.rootDatum.weylGroup, Equiv.comp w f = f' := by
  have h := hf'.comp hf.symm
  rw [Iso.self_symm_id] at h
  exact ⟨_, isConjugation_self_iff.mp h, by
    rw [Equiv.comp_assoc, RootPairing.Equiv.symm_comp_self, Equiv.id_comp]⟩

/-- **An isomorphism of characters which is induced by conjugation comes from an equivalence of root
data**: it is the map on characters given by the weight map of an equivalence `f`. -/
theorem exists_characterMulEquiv_weightEquiv_eq
    {u : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H'.obj D'.torus)}
    (hu : HopfIdeal.IsCharacterConjugation e D.isTorus D'.isTorus u) :
    ∃ f : D.rootDatum.Equiv D'.rootDatum, D.characterMulEquiv D' f.weightEquiv = u := by
  -- The isomorphism matches the roots, and it matches the coroots because it matches the Weyl
  -- groups.
  have := D'.torus.finite_absoluteWeylGroup D'.isTorus
  let g : X ≃ₗ[ℤ] X' := D.characterEquiv.trans
    ((MulEquiv.toAdditive u).toIntLinearEquiv.trans D'.characterEquiv.symm)
  have hg : D.characterMulEquiv D' g = u :=
    (D.characterMulEquiv_eq_iff D').mpr fun x ↦ by simp [g]
  have hroot : g '' Set.range D.rootDatum.root = Set.range D'.rootDatum.root := by
    ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    have h := hu.apply_mem_absoluteRoots_iff (χ := (D.characterEquiv x).toMul)
    rw [← hg, characterMulEquiv_apply, D.mem_absoluteRoots_iff, D'.mem_absoluteRoots_iff] at h
    rw [g.injective.mem_set_image]
    simpa using h.symm
  have hrefl (i : ι) : D'.characterMulAut
      ((g.symm.trans (D.rootDatum.reflection i)).trans g) ∈
        D'.torus.absoluteWeylGroup D'.isTorus := by
    rw [characterMulAut_apply, D'.characterMulEquiv_trans D D', D'.characterMulEquiv_trans D D,
      D.characterMulEquiv_symm, hg, ← HopfIdeal.isCharacterConjugation_self_iff]
    have h := (hu.symm.trans (HopfIdeal.isCharacterConjugation_self_iff.mpr
      (D.characterMulEquiv_reflection_mem_absoluteWeylGroup i))).trans hu
    rwa [Iso.refl_trans, Iso.self_symm_id] at h
  obtain ⟨f, hf⟩ := exists_weightEquiv_eq_of_conj_mem D.rootDatum D'.rootDatum
    D'.characterMulAut_injective _ hrefl
    (fun j ↦ by
      rw [characterMulAut_apply]
      exact D'.characterMulEquiv_reflection_mem_absoluteWeylGroup j) hroot
  exact ⟨f, by rw [hf, hg]⟩

variable (D D' e) in
/-- **Absolute root data of two groups which are isomorphic over the algebraic closure are
equivalent through a conjugation.** -/
theorem exists_isConjugation : ∃ f, D.IsConjugation D' e f := by
  obtain ⟨u, hu⟩ := HopfIdeal.exists_isCharacterConjugation e D.isMaximalTorus_baseChange
    D'.isMaximalTorus_baseChange
  obtain ⟨f, rfl⟩ := exists_characterMulEquiv_weightEquiv_eq hu
  exact ⟨f, isConjugation_iff.mpr hu⟩

/-- **The absolute Galois automorphisms carry the equivalences induced by conjugation through `ψ` to
those through the conjugates of `ψ`**: if `f` is induced by conjugation through `ψ`, then
`σ ∘ f ∘ σ⁻¹` is induced by conjugation through `σ(ψ)`. -/
theorem IsConjugation.conj_torusGaloisAction {f : D.rootDatum.Equiv D'.rootDatum}
    (hf : D.IsConjugation D' e f) (σ : Field.absoluteGaloisGroup k) :
    D.IsConjugation D'
      (CommHopfAlgCat.scalarConjIso (Field.absoluteGaloisGroup.toAlgEquiv σ) e)
      (Equiv.comp (D'.torusGaloisAction σ)
        (Equiv.comp f (RootPairing.Equiv.symm _ _ (D.torusGaloisAction σ)))) := by
  simp only [isConjugation_iff, Equiv.weightEquiv_comp, Equiv.weightEquiv_symm,
    D.characterMulEquiv_trans D' D', D.characterMulEquiv_trans D D', characterMulEquiv_symm,
    characterMulEquiv_torusGaloisAction]
  exact (isConjugation_iff.mp hf).conj_galois_scalarConjIso σ

/-- **An equivalence induced by conjugation intertwines the Galois action of a form with a twist of
that of the group, up to the Weyl group**: let `σ(ψ)` differ from `ψ` by an automorphism of `G` over
the algebraic closure with coordinate map `a`, such that `θ⁻¹` is induced by conjugation through
this automorphism. Then an equivalence induced by conjugation through `ψ` carries `θ` composed with
the action of `σ` for `D` to the action of `σ` for `D'`, up to the Weyl group. -/
theorem IsConjugation.torusGaloisAction_mul_inv_autCongr_mul_mem_weylGroup
    {f : D.rootDatum.Equiv D'.rootDatum} (hf : D.IsConjugation D' e f)
    {σ : Field.absoluteGaloisGroup k}
    {a : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj} {θ : D.rootDatum.Aut}
    (ha : D.IsConjugation D a (RootPairing.Equiv.symm _ _ θ))
    (hσ : CommHopfAlgCat.scalarConjIso (Field.absoluteGaloisGroup.toAlgEquiv σ) e ≪≫ a = e) :
    D'.torusGaloisAction σ * (f.autCongr (θ * D.torusGaloisAction σ))⁻¹ ∈
      D'.rootDatum.weylGroup := by
  -- `σ ∘ f ∘ σ⁻¹ ∘ θ⁻¹` is induced by conjugation through `ψ`, so it differs from `f` by the Weyl
  -- group.
  have h := ((hf.conj_torusGaloisAction σ).comp ha).comp hf.symm
  rw [hσ, Iso.self_symm_id] at h
  simpa only [Equiv.comp_assoc, ← Equiv.inv_eq_symm, ← Equiv.autCongr_apply, map_inv, map_mul,
    mul_inv_rev, ← Equiv.mul_eq_comp] using isConjugation_self_iff.mp h

/-- **An equivalence induced by conjugation intertwines the Galois actions on the root data of the
tori up to the Weyl group**, for every absolute Galois automorphism `σ` which changes `ψ` by an
inner automorphism, `σ(ψ) = ψ ∘ Ad(g)`. If `ψ` is defined over `k`, for instance the identity of
`G`, then this holds for all `σ` with `g = 1`. -/
theorem IsConjugation.torusGaloisAction_mul_inv_mem_weylGroup
    {f : D.rootDatum.Equiv D'.rootDatum} (hf : D.IsConjugation D' e f)
    {σ : Field.absoluteGaloisGroup k} {g : GaloisPoints k H.obj (AlgebraicClosure k)}
    (hσ : e.hom.hom.scalarConj σ = (e.hom ≫ (GaloisPoints.conjIso g).hom).hom) :
    D'.torusGaloisAction σ * (f.autCongr (D.torusGaloisAction σ))⁻¹ ∈ D'.rootDatum.weylGroup := by
  -- Conjugation through `Ad(g)⁻¹` induces the identity.
  have hg : D.IsConjugation D (GaloisPoints.conjIso g).symm (RootPairing.Equiv.symm _ _ 1) := by
    rw [Equiv.one_eq_id, ← Iso.refl_trans (GaloisPoints.conjIso g)]
    exact ((isConjugation_trans_conjIso_iff g).mpr D.isConjugation_id).symm
  -- By definition `toAlgEquiv σ` is `σ`.
  have he := GaloisPoints.scalarConjIso_eq_trans_conjIso_iff
    (σ := Field.absoluteGaloisGroup.toAlgEquiv σ) |>.mpr hσ
  simpa only [one_mul] using hf.torusGaloisAction_mul_inv_autCongr_mul_mem_weylGroup hg
    (by rw [he, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl])

/-! ### The canonical comparison -/

variable (D D' e) in
/-- Exactly one equivalence between two absolute root data is induced by conjugation through `ψ` and
matches the bases. -/
theorem existsUnique_isConjugation_map_base_eq :
    ∃! f : D.rootDatum.Equiv D'.rootDatum, D.IsConjugation D' e f ∧ D.base.map f = D'.base := by
  have := D'.finite_index
  obtain ⟨f, hf⟩ := D.exists_isConjugation D' e
  obtain ⟨⟨w, hw⟩, hwb, huniq⟩ := (D.base.map f).existsUnique_map_eq D'.base
  refine ⟨Equiv.comp w f, ⟨?_, ?_⟩, fun f' hf' ↦ ?_⟩
  · simpa only [Iso.refl_trans] using (isConjugation_self_iff.mpr hw).comp hf
  · rw [Base.map_comp]
    exact hwb
  · obtain ⟨v, hv, rfl⟩ := hf.exists_weylGroup_comp_eq hf'.1
    have hb := hf'.2
    rw [Base.map_comp] at hb
    have hvw : v = w := congrArg Subtype.val (huniq ⟨v, hv⟩ hb)
    rw [hvw]

variable (D D' e) in
/-- **The canonical equivalence of based root data** given by absolute root data of two reductive
groups `G` and `G'` and an isomorphism `ψ : G ≃ G'` over the algebraic closure with coordinate map
`e`: the only equivalence which is induced by conjugation through `ψ` and matches the bases. For two
absolute root data of the same group and `ψ` the identity, it identifies the based root data given
by two choices of a maximal torus and a base. -/
noncomputable def comparison : D.rootDatum.Equiv D'.rootDatum :=
  (D.existsUnique_isConjugation_map_base_eq D' e).choose

variable (D D' e) in
/-- The canonical equivalence is induced by conjugation. -/
theorem isConjugation_comparison : D.IsConjugation D' e (D.comparison D' e) :=
  (D.existsUnique_isConjugation_map_base_eq D' e).choose_spec.1.1

variable (D D' e) in
/-- The canonical equivalence matches the bases. -/
@[simp]
theorem map_base_comparison : D.base.map (D.comparison D' e) = D'.base :=
  (D.existsUnique_isConjugation_map_base_eq D' e).choose_spec.1.2

/-- An equivalence is the canonical one exactly when it is induced by conjugation and matches the
bases. -/
theorem comparison_eq_iff {f : D.rootDatum.Equiv D'.rootDatum} :
    D.comparison D' e = f ↔ D.IsConjugation D' e f ∧ D.base.map f = D'.base :=
  ⟨fun h ↦ h ▸ ⟨D.isConjugation_comparison D' e, D.map_base_comparison D' e⟩,
    fun h ↦ ((D.existsUnique_isConjugation_map_base_eq D' e).choose_spec.2 f h).symm⟩

variable (D) in
/-- The canonical equivalence of an absolute root datum with itself through the identity of `G` is
the identity. -/
@[simp]
theorem comparison_self : D.comparison D (.refl _) = Equiv.id D.rootDatum :=
  comparison_eq_iff.mpr ⟨D.isConjugation_id, D.base.map_id⟩

variable (D D' e) in
/-- **The canonical equivalence only depends on `ψ` up to inner automorphisms of `G`**: `ψ` and
`ψ ∘ Ad(g)` give the same one. -/
@[simp]
theorem comparison_trans_conjIso (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    D.comparison D' (e ≪≫ GaloisPoints.conjIso g) = D.comparison D' e :=
  comparison_eq_iff.mpr ⟨(isConjugation_trans_conjIso_iff g).mpr (D.isConjugation_comparison D' e),
    D.map_base_comparison D' e⟩

variable (D) in
/-- The canonical equivalence of an absolute root datum with itself through an inner automorphism of
`G` is the identity. -/
@[simp]
theorem comparison_conjIso (g : GaloisPoints k H.obj (AlgebraicClosure k)) :
    D.comparison D (GaloisPoints.conjIso g) = Equiv.id D.rootDatum := by
  rw [← Iso.refl_trans (GaloisPoints.conjIso g), comparison_trans_conjIso, comparison_self]

variable (D D' D'' e e') in
/-- **The canonical equivalences are compatible with composition.** -/
@[simp]
theorem comp_comparison :
    Equiv.comp (D'.comparison D'' e') (D.comparison D' e) = D.comparison D'' (e' ≪≫ e) :=
  (comparison_eq_iff.mpr
    ⟨(D'.isConjugation_comparison D'' e').comp (D.isConjugation_comparison D' e),
      by rw [Base.map_comp, map_base_comparison, map_base_comparison]⟩).symm

variable (D D' e) in
/-- The inverse of the canonical equivalence is the canonical equivalence in the other direction. -/
@[simp]
theorem symm_comparison :
    RootPairing.Equiv.symm _ _ (D.comparison D' e) = D'.comparison D e.symm := by
  have h := congrArg (fun f ↦ Equiv.comp f (RootPairing.Equiv.symm _ _ (D.comparison D' e)))
    (D.comp_comparison D' D e e.symm)
  simp only [Equiv.comp_assoc, RootPairing.Equiv.self_comp_symm, Equiv.id_comp, Iso.symm_self_id,
    comparison_self, Equiv.comp_id] at h
  exact h.symm

variable (D D' e) in
/-- **The Galois action on the based root datum through the canonical equivalence**: suppose that
the canonical equivalence carries an automorphism `δ` of the root datum of `D` to the action of `σ`
on the characters of the torus of `D'`, up to the Weyl group. If `β` preserves the base and agrees
with `δ` up to the Weyl group, then the canonical equivalence carries `β` to the action of `σ` on
the based root datum of `D'`. -/
theorem autCongr_comparison_eq_galoisAction {σ : Field.absoluteGaloisGroup k}
    {δ β : D.rootDatum.Aut}
    (hδ : D'.torusGaloisAction σ * ((D.comparison D' e).autCongr δ)⁻¹ ∈ D'.rootDatum.weylGroup)
    (hβ : β ∈ D.base.basedAut) (h : β * δ⁻¹ ∈ D.rootDatum.weylGroup) :
    (D.comparison D' e).autCongr β = D'.galoisAction σ := by
  have hbased : (D.comparison D' e).autCongr β ∈ D'.base.basedAut := by
    rwa [← D.map_base_comparison D' e, Base.autCongr_mem_basedAut_map_iff]
  have hw : (D.comparison D' e).autCongr (β * δ⁻¹) ∈ D'.rootDatum.weylGroup :=
    (D.comparison D' e).map_weylGroup ▸ Subgroup.mem_map_of_mem
      ((D.comparison D' e).autCongr : D.rootDatum.Aut →* D'.rootDatum.Aut) h
  refine ((D'.galoisAction_eq_iff hbased).mpr ⟨_, mul_mem hw (inv_mem hδ), ?_⟩).symm
  rw [map_mul, map_inv]
  group

variable (D D') in
/-- **The canonical equivalence intertwines the Galois actions on the based root data**, for every
absolute Galois automorphism `σ` which changes `ψ` by an inner automorphism, `σ(ψ) = ψ ∘ Ad(g)`. So
the based root datum of a reductive group with its Galois action does not depend on the torus, the
base, or the presentation of the root datum, and it does not change under inner twists. -/
theorem autCongr_comparison_galoisAction {σ : Field.absoluteGaloisGroup k}
    {g : GaloisPoints k H.obj (AlgebraicClosure k)}
    (hσ : e.hom.hom.scalarConj σ = (e.hom ≫ (GaloisPoints.conjIso g).hom).hom) :
    (D.comparison D' e).autCongr (D.galoisAction σ) = D'.galoisAction σ := by
  obtain ⟨w, hw, h⟩ := D.exists_weylGroup_mul_eq_galoisAction σ
  exact D.autCongr_comparison_eq_galoisAction D' e
    ((D.isConjugation_comparison D' e).torusGaloisAction_mul_inv_mem_weylGroup hσ)
    (D.galoisAction_mem_basedAut σ) (by rwa [← h, mul_inv_cancel_right])

variable (D D') in
/-- **The canonical equivalence of the dual root data intertwines the dual Galois actions**, for
every absolute Galois automorphism `σ` which changes `ψ` by an inner automorphism,
`σ(ψ) = ψ ∘ Ad(g)`. So the dual based root datum with its Galois action, which determines the
L-group, does not depend on the choices either, and it does not change under inner twists. -/
theorem autCongr_comparison_dualGaloisAction {σ : Field.absoluteGaloisGroup k}
    {g : GaloisPoints k H.obj (AlgebraicClosure k)}
    (hσ : e.hom.hom.scalarConj σ = (e.hom ≫ (GaloisPoints.conjIso g).hom).hom) :
    (RootPairing.Equiv.symm _ _ (D.comparison D' e).flip).autCongr
        (D.base.dualGaloisAction D.basedGaloisAction σ : D.rootDatum.flip.Aut) =
      D'.base.dualGaloisAction D'.basedGaloisAction σ :=
  (D.base.coe_dualGaloisAction_of_autCongr _ (D.comparison D' e) (by
    rw [coe_basedGaloisAction_apply, coe_basedGaloisAction_apply,
      D.autCongr_comparison_galoisAction D' hσ])).symm

variable (D D') in
/-- Whether an absolute Galois automorphism `σ` acts trivially on the based root datum depends only
on the group, and it does not change if the group is replaced by another one through an isomorphism
`ψ` over the algebraic closure with `σ(ψ) = ψ ∘ Ad(g)`. For instance, if `G` has a split maximal
torus, then the action is trivial for the absolute root data of all other maximal tori too. -/
theorem galoisAction_eq_one_congr {σ : Field.absoluteGaloisGroup k}
    {g : GaloisPoints k H.obj (AlgebraicClosure k)}
    (hσ : e.hom.hom.scalarConj σ = (e.hom ≫ (GaloisPoints.conjIso g).hom).hom) :
    D.galoisAction σ = 1 ↔ D'.galoisAction σ = 1 := by
  rw [← D.autCongr_comparison_galoisAction D' hσ, map_eq_one_iff _ (MulEquiv.injective _)]

end TauCeti.AbsoluteRootData
