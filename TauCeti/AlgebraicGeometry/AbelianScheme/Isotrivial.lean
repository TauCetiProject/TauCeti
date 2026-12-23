/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianScheme.Product

/-!
# Isotrivial abelian schemes

Let `k` be a field and `S` a scheme over `k`. An abelian scheme `A` over `S` is **isotrivial over
`k`** when it becomes constant after a finite étale surjective base change: there are a finite
étale surjective morphism `q : S' ⟶ S`, an abelian variety `B` over `k` and an isomorphism of
abelian schemes `A ×_S S' ≅ B ×_k S'` over `S'`. The field `k` is part of the notion, since it
supplies the constant family `B ×_k S'`. One abelian variety `B` serves every connected component
of `S`. For `S = Spec K` with `K` a field extension of `k`, a finite étale surjective `S'` is the
spectrum of a nonzero finite étale `K`-algebra, so the condition says that `A` becomes isomorphic
to `B` over some finite separable extension of `K`.

Isotriviality is stable under base change along morphisms of `k`-schemes, under products and
under isomorphism, and the constant family `B ×_k S` is isotrivial. Since a finite étale
surjective base change does not change the relative dimension and `B ×_k S'` has constant
relative dimension `dim B`, an isotrivial abelian scheme has constant relative dimension
(`TauCeti.AlgebraicGeometry.AbelianScheme.IsIsotrivial.relativeDimension_eq`). So an abelian
scheme whose relative dimension takes two different values, such as the disjoint union of two
abelian varieties of different dimensions over `Spec k ⊔ Spec k`, is not isotrivial.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsotrivial`: the predicate, characterized by
  `TauCeti.AlgebraicGeometry.AbelianScheme.isIsotrivial_iff`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsotrivial_baseChange_ofAbelianVariety`: the constant
  family `B ×_k S` is isotrivial.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsotrivial_iff_of_iso`: isomorphic abelian schemes
  are isotrivial together.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsotrivial_baseChange`: the base change of an
  isotrivial abelian scheme along a morphism of `k`-schemes is isotrivial. For an integral `S`,
  this applies to the generic fibre.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIsotrivial_prod`: the fibre product of two isotrivial
  abelian schemes is isotrivial.
* `TauCeti.AlgebraicGeometry.AbelianScheme.relativeDimension_of_isIsotrivial`: an isotrivial
  abelian scheme has relative dimension `dim B` at every point, for an abelian variety `B` over `k`,
  and `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsotrivial.exists_smoothOfRelativeDimension`: it
  is smooth of some constant relative dimension.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

namespace AbelianScheme

universe u

variable {k : Type u} [Field k] {S T : Scheme.{u}} [S.Over (Spec (.of k))]

variable (k) in
/-- An abelian scheme `A` over a `k`-scheme `S` is **isotrivial over `k`** when there are a
finite étale surjective morphism `q : S' ⟶ S`, an abelian variety `B` over `k` and an isomorphism
of abelian schemes over `S'` between the base change of `A` along `q` and the base change of `B`
along the composite `S' ⟶ S ⟶ Spec k`. -/
def IsIsotrivial (A : AbelianScheme S) : Prop :=
  ∃ (S' : Scheme.{u}) (q : S' ⟶ S), IsFinite q ∧ Etale q ∧ Surjective q ∧
    ∃ B : AbelianVariety k,
      Nonempty (A.baseChange q ≅ (ofAbelianVariety B).baseChange (q ≫ S ↘ Spec (.of k)))

/-- The defining property of `IsIsotrivial`. -/
theorem isIsotrivial_iff {A : AbelianScheme S} :
    A.IsIsotrivial k ↔ ∃ (S' : Scheme.{u}) (q : S' ⟶ S), IsFinite q ∧ Etale q ∧ Surjective q ∧
      ∃ B : AbelianVariety k,
        Nonempty (A.baseChange q ≅ (ofAbelianVariety B).baseChange (q ≫ S ↘ Spec (.of k))) :=
  Iff.rfl

/-- An isomorphism between two base changes induces one between their base changes along a further
morphism `r : S'' ⟶ S'`, written as base changes along the composites. -/
private noncomputable def baseChangeIsoOfComp {R S' S'' : Scheme.{u}} {A : AbelianScheme S}
    {C : AbelianScheme R} {q : S' ⟶ S} {g : S' ⟶ R} (e : A.baseChange q ≅ C.baseChange g)
    (r : S'' ⟶ S') {q' : S'' ⟶ S} {g' : S'' ⟶ R} (hq : r ≫ q = q') (hg : r ≫ g = g') :
    A.baseChange q' ≅ C.baseChange g' :=
  (A.baseChangeCompIsoOfEq r hq).symm ≪≫ (baseChangeFunctor r).mapIso e ≪≫
    C.baseChangeCompIsoOfEq r hg

/-- Isomorphisms of the factors induce an isomorphism of the fibre products of abelian schemes. -/
private noncomputable def prodIsoOfIso {A A' B B' : AbelianScheme S} (e : A ≅ B) (e' : A' ≅ B') :
    A.prod A' ≅ B.prod B' :=
  (prod.isLimit A A').conePointUniqueUpToIso (prodIsProd A A') ≪≫ Limits.prod.mapIso e e' ≪≫
    (prodIsProd B B').conePointUniqueUpToIso (prod.isLimit B B')

/-- The constant family `B ×_k S` of an abelian variety `B` over `k` is isotrivial over `k`, with
the identity of `S` as finite étale surjective cover. -/
theorem isIsotrivial_baseChange_ofAbelianVariety (B : AbelianVariety k) :
    ((ofAbelianVariety B).baseChange (S ↘ Spec (.of k))).IsIsotrivial k :=
  ⟨S, 𝟙 S, inferInstance, inferInstance, inferInstance, B,
    ⟨(ofAbelianVariety B).baseChangeCompIsoOfEq (𝟙 S) rfl⟩⟩

/-- An abelian scheme isomorphic to an isotrivial abelian scheme is isotrivial. -/
theorem IsIsotrivial.of_iso {A A' : AbelianScheme S} (h : A.IsIsotrivial k) (e : A ≅ A') :
    A'.IsIsotrivial k := by
  obtain ⟨S', q, hfin, het, hsurj, B, ⟨e'⟩⟩ := h
  exact ⟨S', q, hfin, het, hsurj, B, ⟨(baseChangeFunctor q).mapIso e.symm ≪≫ e'⟩⟩

/-- Isomorphic abelian schemes are isotrivial together. -/
theorem isIsotrivial_iff_of_iso {A A' : AbelianScheme S} (e : A ≅ A') :
    A.IsIsotrivial k ↔ A'.IsIsotrivial k :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The base change of an isotrivial abelian scheme along a morphism `f : T ⟶ S` of `k`-schemes is
isotrivial, through the finite étale surjective cover `S' ×_S T ⟶ T`. -/
theorem isIsotrivial_baseChange [T.Over (Spec (.of k))] {A : AbelianScheme S}
    (h : A.IsIsotrivial k) (f : T ⟶ S) [f.IsOver (Spec (.of k))] :
    (A.baseChange f).IsIsotrivial k := by
  obtain ⟨S', q, _, _, _, B, ⟨e⟩⟩ := h
  refine ⟨pullback q f, pullback.snd q f, inferInstance, inferInstance, inferInstance, B,
    ⟨A.baseChangeCompIsoOfEq (pullback.snd q f) rfl ≪≫
      baseChangeIsoOfComp e (pullback.fst q f) pullback.condition ?_⟩⟩
  rw [← Category.assoc, pullback.condition, Category.assoc, comp_over]

/-- The fibre product over `S` of two isotrivial abelian schemes is isotrivial, through the fibre
product of their finite étale surjective covers and the product of their constant fibres. -/
theorem isIsotrivial_prod {A A' : AbelianScheme S} (h : A.IsIsotrivial k)
    (h' : A'.IsIsotrivial k) : (A.prod A').IsIsotrivial k := by
  obtain ⟨S₁, q₁, _, _, _, B, ⟨e⟩⟩ := h
  obtain ⟨S₂, q₂, _, _, _, B', ⟨e'⟩⟩ := h'
  -- The common refinement `S₁ ×_S S₂ ⟶ S` of the two covers.
  let r : pullback q₁ q₂ ⟶ S := pullback.fst q₁ q₂ ≫ q₁
  let p := r ≫ S ↘ Spec (.of k)
  -- Over the refinement, the product is the product of the constant families of `B` and `B'`.
  let C := (ofAbelianVariety B).prod (ofAbelianVariety B')
  refine ⟨pullback q₁ q₂, r, inferInstance, inferInstance, inferInstance, C.toAbelianVariety, ?_⟩
  rw [ofAbelianVariety_toAbelianVariety]
  exact ⟨baseChangeProdIso r A A' ≪≫
    prodIsoOfIso (baseChangeIsoOfComp e (pullback.fst q₁ q₂) rfl
        (by simp only [p, r, Category.assoc]))
      (baseChangeIsoOfComp e' (pullback.snd q₁ q₂) pullback.condition.symm
        (by simp only [p, r, Category.assoc, pullback.condition_assoc])) ≪≫
    (baseChangeProdIso p (ofAbelianVariety B) (ofAbelianVariety B')).symm⟩

/-- If the base change of `A` along a surjective morphism `q : S' ⟶ S` is isomorphic to the base
change of an abelian variety `B` over `k`, then `A` has relative dimension `dim B` at every point of
`S`. -/
theorem relativeDimension_eq_dim_of_baseChange_iso {S' : Scheme.{u}} {A : AbelianScheme S}
    (q : S' ⟶ S) [Surjective q] (B : AbelianVariety k)
    (e : A.baseChange q ≅ (ofAbelianVariety B).baseChange (q ≫ S ↘ Spec (.of k))) (s : S) :
    (A.relativeDimension s : WithBot ℕ∞) = B.dim := by
  obtain ⟨s', rfl⟩ := q.surjective s
  rw [← relativeDimension_baseChange, relativeDimension_eq_of_iso (toOverFunctor.mapIso e),
    relativeDimension_baseChange, AbelianVariety.relativeDimension_ofAbelianVariety]

/-- An isotrivial abelian scheme over `S` has relative dimension `dim B` at every point of `S`,
for an abelian variety `B` over `k`. -/
theorem relativeDimension_of_isIsotrivial {A : AbelianScheme S} (h : A.IsIsotrivial k) :
    ∃ B : AbelianVariety k, ∀ s, (A.relativeDimension s : WithBot ℕ∞) = B.dim := by
  obtain ⟨S', q, _, _, _, B, ⟨e⟩⟩ := h
  exact ⟨B, relativeDimension_eq_dim_of_baseChange_iso q B e⟩

/-- An isotrivial abelian scheme has the same relative dimension at any two points. -/
theorem IsIsotrivial.relativeDimension_eq {A : AbelianScheme S} (h : A.IsIsotrivial k)
    (s t : S) : A.relativeDimension s = A.relativeDimension t := by
  obtain ⟨B, hB⟩ := relativeDimension_of_isIsotrivial h
  exact_mod_cast (hB s).trans (hB t).symm

/-- An isotrivial abelian scheme is smooth of some constant relative dimension over its base. -/
theorem IsIsotrivial.exists_smoothOfRelativeDimension {A : AbelianScheme S}
    (h : A.IsIsotrivial k) : ∃ n : ℕ, SmoothOfRelativeDimension n A.toOver.hom := by
  simp_rw [smoothOfRelativeDimension_iff]
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · exact ⟨0, fun s ↦ hS.elim s⟩
  · exact ⟨A.relativeDimension s₀, fun s ↦ h.relativeDimension_eq s s₀⟩

end AbelianScheme

end AlgebraicGeometry

end TauCeti
