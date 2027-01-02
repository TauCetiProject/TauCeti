/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Inertia
public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Representable
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GeometricJ
import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.CategoryTheory.Aut.Basic

/-!
# Inertia of the action on naive level structures away from `j = 0` and `j = 1728`

Let `A` be a commutative group. The automorphisms of `A` act on the moduli problem of naive
`A`-structures over `Ell/B` (`TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelAction`), and hence
on its coarse moduli scheme `M`. The automorphism `a ↦ a⁻¹` of `A` acts trivially on `M`, because
negation is an automorphism of every elliptic curve. This file proves that, away from the curves
with `j = 0` or `j = 1728`, there is no other inertia: if an automorphism `σ` of `A` fixes a point
of `M` given by an elliptic curve `E` with `j ≠ 0, 1728` over a field, then `σ` acts trivially on
all of `M`.

Indeed, over an algebraically closed field, `σ` then changes the level structure `φ : A →* E` by an
automorphism of `E`. The only
automorphisms of `E` are the identity and the negation
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.hom_eq_id_or_eq_neg`), so `φ ∘ σ = φ` or
`φ ∘ σ = φ⁻¹`. As `φ` is injective, `σ` is the identity or `a ↦ a⁻¹`.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.map_naiveLevelAction_eq_id_of_classify_eq`: the
  statement for a point with values in a field.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.mapAut_naiveLevelAction_eq_one_of_mem_inertia`: the
  statement for the inertia groups of the points of a fine moduli scheme.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.7.2 and §8.5.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry MonObj TauCeti.SchemeInertia

universe u

namespace TauCeti.AlgebraicGeometry

open ModuliProblem

variable {B : Scheme.{u}} {A : Type} [CommGroup A]

namespace CoarseModuliData

variable {K : Type u} [Field K]

/-- If an automorphism `σ` of `A` changes a naive `A`-structure `α` on an elliptic curve with
`j ≠ 0, 1728` over a field only by an isomorphism of `Ell/B` over the identity of the base, then `σ`
is the identity or `a ↦ a⁻¹`. -/
private theorem forall_eq_or_forall_eq_inv {σ : (MulAut A)ᵐᵒᵖ}
    {E : EllipticCurveGeom (Spec (.of K))} {s : Spec (.of K) ⟶ B} (h0 : E.j ≠ 0) (h1 : E.j ≠ 1728)
    {α : (naiveLevel B A).obj (op ⟨_, s, E⟩)}
    (e : (⟨_, s, E⟩ : EllObj B) ≅ ⟨_, s, E⟩) (he : e.hom.base = 𝟙 _)
    (hα : (naiveLevel B A).map e.hom.op α = (naiveLevelAction B A σ).asIso.hom.app _ α) :
    (∀ a, σ.unop a = a) ∨ ∀ a, σ.unop a = a⁻¹ := by
  have hσ (a : A) : (naiveLevelEquiv _ ((naiveLevel B A).map e.hom.op α)).val a =
      (naiveLevelEquiv _ α).val (σ.unop a) :=
    DFunLike.congr_fun ((congrArg (fun α ↦ (naiveLevelEquiv _ α).val) hα).trans
      (naiveLevelEquiv_naiveLevelAction_hom_app σ _ α)) a
  have hinj := (naiveLevelEquiv _ α).property.injective
  let e' : E.carrier ≅ E.carrier := ⟨e.hom.total, e.inv.total,
    by rw [← EllObj.comp_total, e.hom_inv_id, EllObj.id_total],
    by rw [← EllObj.comp_total, e.inv_hom_id, EllObj.id_total]⟩
  let X : EllObj B := ⟨_, s, E⟩
  obtain h | h := EllipticCurveGeom.hom_eq_id_or_eq_neg h0 h1 e'
    (e.hom.total_structureMap.trans (by rw [he, Category.comp_id]))
    (e.hom.zero_total.trans (by rw [he, Category.id_comp]))
  · refine .inl fun a ↦ hinj ((hσ a).symm.trans ?_)
    rw [EllObj.hom_ext (h.trans X.id_total.symm), op_id, Functor.map_id_apply]
  · have h' : e.hom = X.negIso.hom := EllObj.hom_ext (h.trans X.negIso_hom_total.symm)
    exact .inr fun a ↦ hinj ((hσ a).symm.trans (h' ▸ naiveLevelEquiv_map_negIso_hom X α a))

/-- The case of `map_naiveLevelAction_eq_id_of_classify_eq` for an algebraically closed field. -/
private theorem map_naiveLevelAction_eq_id_of_isAlgClosed (C : CoarseModuliData (naiveLevel B A))
    [IsAlgClosed K] (σ : (MulAut A)ᵐᵒᵖ) {E : EllipticCurveGeom (Spec (.of K))}
    {s : Spec (.of K) ⟶ B} (h0 : E.j ≠ 0) (h1 : E.j ≠ 1728)
    {α : (naiveLevel B A).obj (op ⟨_, s, E⟩)}
    (h : C.classify _ ((naiveLevelAction B A σ).asIso.hom.app _ α) = C.classify _ α) :
    C.map C (naiveLevelAction B A σ).asIso.hom = 𝟙 _ := by
  obtain ⟨e, he, heα⟩ := C.injective_algClosed _ _ _ _ _ _ h
  refine C.hom_ext fun X β ↦ ?_
  rw [C.classify_map, Category.comp_id]
  obtain hσ | hσ := forall_eq_or_forall_eq_inv h0 h1 e he heα
  · congr 1
    refine (naiveLevelEquiv X).injective (Subtype.ext (MonoidHom.ext fun a ↦ ?_))
    simp [hσ]
  · have hβ : (naiveLevelAction B A σ).asIso.hom.app _ β =
        (naiveLevel B A).map X.negIso.hom.op β := by
      refine (naiveLevelEquiv X).injective (Subtype.ext (MonoidHom.ext fun a ↦ ?_))
      rw [naiveLevelEquiv_map_negIso_hom]
      simp [hσ]
    rw [hβ, C.classify_natural, EllObj.negIso_hom_base, Category.id_comp]

/-- **Inertia away from `j = 0` and `j = 1728`.** Let `C` be a coarse moduli scheme of the naive
`A`-structures. If an automorphism `σ` of `A` fixes the point of `C` given by an elliptic curve with
`j ≠ 0, 1728` over a field, then `σ` acts trivially on `C`. -/
theorem map_naiveLevelAction_eq_id_of_classify_eq (C : CoarseModuliData (naiveLevel B A))
    (σ : (MulAut A)ᵐᵒᵖ) {E : EllipticCurveGeom (Spec (.of K))} {s : Spec (.of K) ⟶ B}
    (h0 : E.j ≠ 0) (h1 : E.j ≠ 1728) {α : (naiveLevel B A).obj (op ⟨_, s, E⟩)}
    (h : C.classify _ ((naiveLevelAction B A σ).asIso.hom.app _ α) = C.classify _ α) :
    C.map C (naiveLevelAction B A σ).asIso.hom = 𝟙 _ := by
  -- base change to an algebraic closure of `K`
  let y : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K _))
  let k := (⟨_, s, E⟩ : EllObj B).baseChangeFunctorHom (Over.mk y)
  let := ((Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField K)).toField
  have hy : Function.Injective y.appTop := y.appTop.hom.injective
  -- the source of `k` is the triple `⟨_, y ≫ s, E.baseChange y⟩` by definition of
  -- `EllObj.baseChangeFunctor`
  refine C.map_naiveLevelAction_eq_id_of_isAlgClosed σ (E := E.baseChange y) (s := y ≫ s)
    (α := (naiveLevel B A).map k.op α) ?_ ?_ ?_
  · rw [EllipticCurveGeom.j_baseChange]
    exact (map_ne_zero_iff _ hy).mpr h0
  · rw [EllipticCurveGeom.j_baseChange, ← map_ofNat y.appTop.hom 1728]
    exact hy.ne h1
  · refine (congrArg (C.classify _)
      (NatTrans.naturality_apply (naiveLevelAction B A σ).asIso.hom k.op α)).trans ?_
    exact (C.classify_natural k _).trans (congr(_ ≫ $h).trans (C.classify_natural k α).symm)

/-- **Inertia groups away from `j = 0` and `j = 1728`.** Let the problem of naive `A`-structures be
represented by an elliptic curve `V`. If an automorphism of `A` is in the inertia group of a point
of the base of `V` at which neither `j` nor `j - 1728` vanishes, then it acts trivially on the base
of `V`. -/
theorem mapAut_naiveLevelAction_eq_one_of_mem_inertia {V : EllObj B}
    (r : (naiveLevel B A).RepresentableBy V) {σ : (MulAut A)ᵐᵒᵖ} {x : V.base}
    (hx : x ∈ V.base.basicOpen (V.curve.j * (V.curve.j - 1728)))
    (h : σ ∈ inertia ((ofRepresentableBy r).mapAut.comp (naiveLevelAction B A)) x) :
    (ofRepresentableBy r).mapAut (naiveLevelAction B A σ) = 1 := by
  let C := ofRepresentableBy r
  -- `y` is also a morphism to `C.M`, which is `V.base` by `ofRepresentableBy_M`; `hy` and `hc` use
  -- this
  let y := V.base.fromSpecResidueField x
  let k := V.baseChangeFunctorHom (Over.mk y)
  have hy : y ≫ C.map C (naiveLevelAction B A σ).asIso.hom = y := by
    have h' := (mem_inertia _).mp h
    rw [MonoidHom.comp_apply, mapAut_apply_asIso, mapIso_hom] at h'
    exact h'
  have hj : IsUnit (y.appTop (V.curve.j * (V.curve.j - 1728))) := by
    have hy' : y ⁻¹ᵁ V.base.basicOpen (V.curve.j * (V.curve.j - 1728)) = ⊤ :=
      Scheme.fromSpecResidueField_preimage_eq_top _ hx
    have := y.isUnit_appLE_of_le_preimage_basicOpen (V.curve.j * (V.curve.j - 1728))
      (W := y ⁻¹ᵁ ⊤) le_rfl hy'.ge
    rwa [Scheme.Hom.appLE_eq_app] at this
  rw [map_mul, map_sub, map_ofNat, IsUnit.mul_iff,
    ← EllipticCurveGeom.j_baseChange] at hj
  have hc : C.classify _ (r.homEquiv k) = y := by
    rw [ofRepresentableBy_classify, Equiv.symm_apply_apply]
    exact V.baseChangeFunctorHom_base _
  refine Aut.ext_asIso_hom ?_
  rw [mapAut_apply_asIso, mapIso_hom, Aut.one_asIso, Iso.refl_hom]
  -- the source of `k` is the triple `⟨_, y ≫ V.structureMap, V.curve.baseChange y⟩` by definition
  -- of `EllObj.baseChangeFunctor`
  refine C.map_naiveLevelAction_eq_id_of_classify_eq σ
    (E := V.curve.baseChange y) (s := y ≫ V.structureMap) (α := r.homEquiv k) hj.1.ne_zero
    (sub_ne_zero.mp hj.2.ne_zero) ?_
  rw [← C.classify_map C]
  exact congr($hc ≫ _).trans (hy.trans hc.symm)

end CoarseModuliData

end TauCeti.AlgebraicGeometry
