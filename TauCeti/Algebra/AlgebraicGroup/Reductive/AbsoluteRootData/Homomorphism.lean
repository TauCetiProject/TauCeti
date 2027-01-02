/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Based.Hom

/-!
# Morphisms of based root data of reductive groups

Let `G` and `G'` be reductive groups over a field `k`, with absolute root data `D` and `D'` on tori
`T` and `T'`. Let `G' → G` be a homomorphism over `k` which maps `T'` into `T` and matches the
roots, for example a central isogeny, a `z`-extension, or the inclusion of the derived group. The
restriction of characters `X^*(T) → X^*(T')` is then a morphism `f` from the root datum of `D` to
that of `D'`. It is equivariant for the Galois actions on the characters of the tori. However, the
based root data carry other Galois actions, which preserve the bases, and `f` need not match the
bases.

This file starts from the morphism `f` of root data. The *based morphism* `D.basedHom D' f` is the
only morphism which matches the bases and agrees with `f` up to the Weyl group. It is equivariant
for the Galois actions on the based root data exactly when `f` is equivariant for the actions on the
tori up to the Weyl group (`TauCeti.AbsoluteRootData.isGaloisEquivariant_iff`). This condition is
the definition of `TauCeti.AbsoluteRootData.IsGaloisEquivariant`. It holds if `f` is given by a
homomorphism of tori over `k`. It also holds for the canonical equivalences between the absolute
root data of one group, or of two inner forms.

## Main definitions

* `TauCeti.AbsoluteRootData.basedHom`: the based morphism.
* `TauCeti.AbsoluteRootData.IsGaloisEquivariant`: morphisms of root data which are equivariant for
  the Galois actions on the tori up to the Weyl group.

## Main results

* `TauCeti.AbsoluteRootData.basedHom_eq_iff` and
  `TauCeti.AbsoluteRootData.basedHom_eq_basedHom_iff`: the characterization of the based morphism.
* `TauCeti.AbsoluteRootData.basedHom_id` and `TauCeti.AbsoluteRootData.basedHom_comp`: the based
  morphisms are functorial.
* `TauCeti.AbsoluteRootData.isGaloisEquivariant_def`: equivariance in terms of the actions on the
  characters of the tori.
* `TauCeti.AbsoluteRootData.isGaloisEquivariant_iff`: equivariance in terms of the based morphism.
* `TauCeti.AbsoluteRootData.isGaloisEquivariant_of_additiveCharacterMap`: the morphisms given by
  homomorphisms of tori over `k` are equivariant.
* `TauCeti.AbsoluteRootData.isGaloisEquivariant_comparison`: the canonical equivalences are
  equivariant.

## References

* A. Borel, *Automorphic L-functions*, §§1–2.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §§4.1 and 5.3.
-/

public section

open CategoryTheory RootPairing

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H H' H'' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H' ι' X' Y')
  (D'' : AbsoluteRootData H'' ι'' X'' Y'')

/-! ### The based morphism -/

section BasedHom

variable (f : D.rootDatum.Hom D'.rootDatum)

/-- **The based morphism** of a morphism `f` between two absolute root data: the morphism which
matches the bases and agrees with `f` up to the Weyl group of the target. -/
noncomputable def basedHom : D.rootDatum.Hom D'.rootDatum :=
  have := D'.finite_index
  f.basedPart D.base D'.base

/-- The based morphism is the based part for the two bases. The instance argument is
`TauCeti.AbsoluteRootData.finite_index`. -/
theorem basedHom_eq_basedPart [Finite ι'] : D.basedHom D' f = f.basedPart D.base D'.base :=
  (rfl)

/-- The based morphism maps simple roots to simple roots. -/
theorem indexEquiv_basedHom_mem_support {i : ι} (hi : i ∈ D.base.support) :
    (D.basedHom D' f).indexEquiv i ∈ D'.base.support :=
  have := D'.finite_index
  f.indexEquiv_basedPart_mem_support _ _ hi

/-- The flip of the based morphism maps simple coroots to simple coroots. -/
theorem indexEquiv_flip_basedHom_mem_support {i : ι'} (hi : i ∈ D'.base.flip.support) :
    (D.basedHom D' f).flip.indexEquiv i ∈ D.base.flip.support := by
  rw [Hom.flip_indexEquiv, Base.flip_support,
    ← Hom.mem_support_indexEquiv_iff _ fun _ ↦ D.indexEquiv_basedHom_mem_support D' f,
    _root_.Equiv.apply_symm_apply]
  rwa [Base.flip_support] at hi

/-- The based morphism is `w ∘ f` for some element `w` of the Weyl group of the target. -/
theorem exists_weylGroup_comp_eq_basedHom :
    ∃ w ∈ D'.rootDatum.weylGroup, w.toHom.comp f = D.basedHom D' f :=
  have := D'.finite_index
  f.exists_weylGroup_comp_eq_basedPart _ _

variable {D D' f}

/-- **The based morphism of `f` is the only morphism of the form `w ∘ f`**, with `w` in the Weyl
group of the target, which maps simple roots to simple roots. -/
theorem basedHom_eq_iff {g : D.rootDatum.Hom D'.rootDatum}
    (hg : ∀ i ∈ D.base.support, g.indexEquiv i ∈ D'.base.support) :
    D.basedHom D' f = g ↔ ∃ w ∈ D'.rootDatum.weylGroup, w.toHom.comp f = g :=
  have := D'.finite_index
  Hom.basedPart_eq_iff hg

/-- **Two morphisms have the same based morphism exactly when they agree up to the Weyl group** of
the target. -/
theorem basedHom_eq_basedHom_iff {g : D.rootDatum.Hom D'.rootDatum} :
    D.basedHom D' f = D.basedHom D' g ↔ ∃ w ∈ D'.rootDatum.weylGroup, w.toHom.comp f = g :=
  have := D'.finite_index
  Hom.basedPart_eq_basedPart_iff _ _

/-- A morphism which maps simple roots to simple roots is its own based morphism. -/
theorem basedHom_eq_self (hf : ∀ i ∈ D.base.support, f.indexEquiv i ∈ D'.base.support) :
    D.basedHom D' f = f :=
  have := D'.finite_index
  Hom.basedPart_eq_self hf

variable (D D' f)

/-- Taking the based morphism twice is the same as taking it once. -/
@[simp]
theorem basedHom_basedHom : D.basedHom D' (D.basedHom D' f) = D.basedHom D' f :=
  basedHom_eq_self fun _ ↦ D.indexEquiv_basedHom_mem_support D' f

/-- **The based morphism does not change on composing with the Weyl group of the target.** -/
theorem basedHom_weylGroup_comp {w : D'.rootDatum.Aut} (hw : w ∈ D'.rootDatum.weylGroup) :
    D.basedHom D' (w.toHom.comp f) = D.basedHom D' f :=
  have := D'.finite_index
  f.basedPart_weylGroup_comp _ _ hw

/-- **The based morphism does not change on composing with the Weyl group of the source.** -/
theorem basedHom_comp_weylGroup {w : D.rootDatum.Aut} (hw : w ∈ D.rootDatum.weylGroup) :
    D.basedHom D' (f.comp w.toHom) = D.basedHom D' f :=
  have := D'.finite_index
  f.basedPart_comp_weylGroup _ _ hw

/-- The based morphism of the identity is the identity. -/
@[simp]
theorem basedHom_id : D.basedHom D (.id _) = .id _ :=
  basedHom_eq_self fun _ hi ↦ hi

/-- **Based morphisms are functorial.** -/
theorem basedHom_comp (g : D'.rootDatum.Hom D''.rootDatum) :
    D.basedHom D'' (g.comp f) = (D'.basedHom D'' g).comp (D.basedHom D' f) :=
  have := D'.finite_index
  have := D''.finite_index
  f.basedPart_comp _ _ g _

/-- The canonical equivalence between two absolute root data is its own based morphism. -/
@[simp]
theorem basedHom_comparison (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) :
    D.basedHom D' (D.comparison D' e).toHom = (D.comparison D' e).toHom := by
  classical
  refine basedHom_eq_self fun i hi ↦ ?_
  rw [← D.map_base_comparison D' e, Base.support_map_eq]
  exact Finset.mem_image_of_mem _ hi

/-- The based morphism of `f` is injective on weights exactly when `f` is. -/
@[simp]
theorem weightMap_basedHom_injective_iff :
    Function.Injective (D.basedHom D' f).weightMap ↔ Function.Injective f.weightMap :=
  have := D'.finite_index
  f.weightMap_basedPart_injective_iff _ _

/-- The based morphism of `f` is injective on coweights exactly when `f` is. -/
@[simp]
theorem coweightMap_basedHom_injective_iff :
    Function.Injective (D.basedHom D' f).coweightMap ↔ Function.Injective f.coweightMap :=
  have := D'.finite_index
  f.coweightMap_basedPart_injective_iff _ _

/-- **The based morphism of `f` has the same image on coweights as `f`.** -/
@[simp]
theorem range_coweightMap_basedHom :
    (D.basedHom D' f).coweightMap.range = f.coweightMap.range :=
  have := D'.finite_index
  f.range_coweightMap_basedPart _ _

/-- The image of the flip of the based morphism of `f` on weights, which are the coweights of the
root data, is the image of `f` on coweights. -/
theorem range_weightMap_flip_basedHom :
    (D.basedHom D' f).flip.weightMap.range = f.coweightMap.range := by
  rw [Hom.flip_weightMap, range_coweightMap_basedHom]

end BasedHom

/-! ### Equivariance for the Galois group -/

/-- A morphism `f` between two absolute root data is **Galois equivariant** if it intertwines the
actions of the absolute Galois group on the characters of the tori up to the Weyl group of the
target. -/
def IsGaloisEquivariant (f : D.rootDatum.Hom D'.rootDatum) : Prop :=
  ∀ σ, ∃ w ∈ D'.rootDatum.weylGroup,
    w.toHom.comp ((D'.torusGaloisAction σ).toHom.comp f) = f.comp (D.torusGaloisAction σ).toHom

variable {D D' D''} {f : D.rootDatum.Hom D'.rootDatum}

/-- The definition of Galois equivariance: for every `σ` in the absolute Galois group there is an
element `w` of the Weyl group of the target with `w ∘ σ ∘ f = f ∘ σ`, for the actions on the
characters of the tori. -/
theorem isGaloisEquivariant_def : D.IsGaloisEquivariant D' f ↔
    ∀ σ, ∃ w ∈ D'.rootDatum.weylGroup,
      w.toHom.comp ((D'.torusGaloisAction σ).toHom.comp f) =
        f.comp (D.torusGaloisAction σ).toHom := by
  rw [IsGaloisEquivariant]

/-- **A morphism is Galois equivariant exactly when its based morphism intertwines the Galois
actions on the based root data.** -/
theorem isGaloisEquivariant_iff : D.IsGaloisEquivariant D' f ↔
    ∀ σ, (D'.galoisAction σ).toHom.comp (D.basedHom D' f) =
      (D.basedHom D' f).comp (D.galoisAction σ).toHom := by
  have := D.finite_index
  have := D'.finite_index
  simp only [isGaloisEquivariant_def, galoisAction_apply, basedHom_eq_basedPart,
    Hom.basedPart_toHom_comp_basedPart_iff]

/-- A morphism which intertwines the Galois actions on the characters of the tori is Galois
equivariant. -/
theorem isGaloisEquivariant_of_torusGaloisAction
    (h : ∀ σ, (D'.torusGaloisAction σ).toHom.comp f = f.comp (D.torusGaloisAction σ).toHom) :
    D.IsGaloisEquivariant D' f :=
  isGaloisEquivariant_def.mpr fun σ ↦ ⟨1, one_mem _, by simp [h, Equiv.one_eq_id]⟩

/-- **Homomorphisms of tori over the base field give equivariant morphisms.** Let `u` be the
coordinate map of a homomorphism `T' → T` over `k` of the tori of `D'` and `D`. A morphism of root
data which is the pullback of characters along this homomorphism is Galois equivariant. -/
theorem isGaloisEquivariant_of_additiveCharacterMap
    {u : CommHopfAlgCat.quotient H.obj D.torus ⟶ CommHopfAlgCat.quotient H'.obj D'.torus}
    (hu : ∀ x, D'.characterEquiv (f.weightMap x) =
      CommHopfAlgCat.additiveCharacterMap u (D.characterEquiv x)) :
    D.IsGaloisEquivariant D' f := by
  refine isGaloisEquivariant_of_torusGaloisAction fun σ ↦
    Hom.weightMap_injective (LinearMap.ext fun x ↦ D'.characterEquiv.injective ?_)
  have h := D'.characterEquiv_torusGaloisAction_smul σ (f.weightMap x)
  rw [hu, ← CommHopfAlgCat.additiveCharacterMap_smul, ← characterEquiv_torusGaloisAction_smul,
    ← hu] at h
  simpa only [Hom.comp_weightMap, LinearMap.comp_apply, Equiv.weightMap_apply_eq_smul] using h

variable (D) in
/-- The identity is Galois equivariant. -/
theorem isGaloisEquivariant_id : D.IsGaloisEquivariant D (.id _) :=
  isGaloisEquivariant_iff.mpr fun σ ↦ by simp

/-- Galois equivariant morphisms compose. -/
theorem IsGaloisEquivariant.comp {g : D'.rootDatum.Hom D''.rootDatum}
    (hg : D'.IsGaloisEquivariant D'' g) (hf : D.IsGaloisEquivariant D' f) :
    D.IsGaloisEquivariant D'' (g.comp f) := by
  refine isGaloisEquivariant_iff.mpr fun σ ↦ ?_
  simpa [basedHom_comp D D' D'', isGaloisEquivariant_iff.mp hf] using
    congr(($(isGaloisEquivariant_iff.mp hg σ)).comp (D.basedHom D' f))

/-- Composing with an element of the Weyl group of the target does not change whether a morphism is
Galois equivariant. -/
theorem isGaloisEquivariant_weylGroup_comp_iff {w : D'.rootDatum.Aut}
    (hw : w ∈ D'.rootDatum.weylGroup) :
    D.IsGaloisEquivariant D' (w.toHom.comp f) ↔ D.IsGaloisEquivariant D' f := by
  rw [isGaloisEquivariant_iff, isGaloisEquivariant_iff, basedHom_weylGroup_comp D D' f hw]

/-- The based morphism of `f` is Galois equivariant exactly when `f` is. -/
@[simp]
theorem isGaloisEquivariant_basedHom_iff :
    D.IsGaloisEquivariant D' (D.basedHom D' f) ↔ D.IsGaloisEquivariant D' f := by
  rw [isGaloisEquivariant_iff, isGaloisEquivariant_iff, basedHom_basedHom]

variable (D D') in
/-- **The canonical equivalences are Galois equivariant.** Let `ψ` be an isomorphism of the two
groups over the algebraic closure, with coordinate map `e`, and suppose that every absolute Galois
automorphism changes it by an inner automorphism. For two absolute root data of one group take the
identity. -/
theorem isGaloisEquivariant_comparison {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
      H'.obj ≅ CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
    (he : ∀ σ, ∃ g : GaloisPoints k H.obj (AlgebraicClosure k),
      e.hom.hom.scalarConj σ = (e.hom ≫ (GaloisPoints.conjIso g).hom).hom) :
    D.IsGaloisEquivariant D' (D.comparison D' e).toHom := by
  refine isGaloisEquivariant_iff.mpr fun σ ↦ ?_
  obtain ⟨g, hg⟩ := he σ
  rw [basedHom_comparison, ← D.autCongr_comparison_galoisAction D' hg, Equiv.autCongr_toHom_comp]

end TauCeti.AbsoluteRootData
