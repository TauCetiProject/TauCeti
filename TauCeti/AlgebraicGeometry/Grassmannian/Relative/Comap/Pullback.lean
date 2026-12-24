/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Classified

/-!
# The relative Grassmannian of a quotient of a pulled back sheaf

Let `f : X ⟶ S` be a morphism of schemes, `E` a quasi-coherent sheaf on `S`, and
`p : f^* E ⟶ F` an epimorphism of quasi-coherent sheaves on `X`. The Grassmannian `G(k, F)` is a
closed subscheme of `G(k, f^* E)`, and the latter is the base change `X ×_S G(k, E)`. This file
studies the resulting closed immersion

`G(k, F) ⟶ X ×_S G(k, E)`

over `X` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianToPullback`). Its second projection
`G(k, F) ⟶ G(k, E)` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianToBaseChange`) sends the
point classifying a quotient `g^* F ⟶ Q`, for `g : T ⟶ X`, to the point classifying the composite
`(g ≫ f)^* E ≅ g^* f^* E ⟶ g^* F ⟶ Q`.

For `E` free of rank `n` the target is the product of `X` with the Grassmannian of rank-`k`
quotients of a free module of rank `n`, so every presentation `𝒪_X^n ⟶ F` embeds `G(k, F)` in such a
product. For `F = Ω_{X/k}` and `X` embedded in affine space, this is the ambient space of the graph
of the Gauss map.

The computation on points rests on the functoriality of the base change comparison
`G(k, f^* E) ⟶ G(k, E)` in `f` (`AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom_comp`).

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianToBaseChange p k`: the morphism
  `G(k, F) ⟶ G(k, E)` over `f` induced by `p : f^* E ⟶ F`.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianToPullback p k`: the closed immersion
  `G(k, F) ⟶ X ×_S G(k, E)` over `X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom_comp`: the comparison
  `G(k, h^* f^* E) ⟶ G(k, f^* E) ⟶ G(k, E)` is the comparison along `h ≫ f`.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_pullbackGrassmannianHom` and
  `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianToBaseChange`: the
  two morphisms to `G(k, E)` on classified quotients.
* `AlgebraicGeometry.Scheme.Modules.Hom.isClosedImmersion_grassmannianToPullback`: the morphism
  `G(k, F) ⟶ X ×_S G(k, E)` is a closed immersion.

## References

* J. Alper, *Stacks and moduli*, proof of Theorem 1.4.5.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {T X S : Scheme.{u}} (h : T ⟶ X) (f : X ⟶ S) (E : S.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- Two morphisms out of a relative Grassmannian over `T` are equal if they agree over the affine
opens `V'` of `T` lying over an affine open of `X` which lies over an affine open of `S`. -/
private theorem grassmannian_hom_ext_of_affineTriples {F : T.Modules} [F.IsQuasicoherent]
    {Z : Scheme.{u}} {a b : F.grassmannian k ⟶ Z}
    (hab : ∀ (V' : T.affineOpens) (V : X.affineOpens) (W : S.affineOpens),
      V'.val ≤ h ⁻¹ᵁ V.val → V.val ≤ f ⁻¹ᵁ W.val →
        F.grassmannianι k V' ≫ a = F.grassmannianι k V' ≫ b) : a = b := by
  have hcover := (h.isBasis_range_affineOpens_le_preimage_le_preimage f).isOpenCover
  let 𝒰 := T.openCoverOfIsOpenCover _ hcover
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ (grassmannianToBase F k)) a b ?_
  rintro ⟨_, ⟨⟨V', V, W⟩, hV'V, hVW⟩, rfl⟩
  have H := (isPullback_grassmannianι F k V').flip
  have K := 𝒰.isPullback_pullbackHom (grassmannianToBase F k) ⟨_, ⟨(V', V, W), hV'V, hVW⟩, rfl⟩
  dsimp only [𝒰, Scheme.openCoverOfIsOpenCover_f] at K
  exact (H.isoIsPullback_inv_fst_assoc _ _ K a).symm.trans <|
    (congrArg ((H.isoIsPullback _ _ K).inv ≫ ·) (hab V' V W hV'V hVW)).trans
      (H.isoIsPullback_inv_fst_assoc _ _ K b)

/-- **Functoriality of the base change of relative Grassmannians.** For `h : T ⟶ X` and
`f : X ⟶ S`, the comparison `G(k, h^* f^* E) ⟶ G(k, f^* E) ⟶ G(k, E)` is the comparison
`G(k, (h ≫ f)^* E) ⟶ G(k, E)` along the composite, under `(h ≫ f)^* E ≅ h^* f^* E`. -/
@[reassoc]
theorem pullbackGrassmannianHom_comp :
    h.pullbackGrassmannianHom ((Modules.pullback f).obj E) k ≫ f.pullbackGrassmannianHom E k =
      Modules.Hom.grassmannianComap (E' := (Modules.pullback (h ≫ f)).obj E)
          (E := (Modules.pullback h).obj ((Modules.pullback f).obj E))
          ((Modules.pullbackComp h f).inv.app E) k ≫
        (h ≫ f).pullbackGrassmannianHom E k := by
  refine h.grassmannian_hom_ext_of_affineTriples f k fun V' V W hV'V hVW ↦ ?_
  have hV'W : V'.val ≤ (h ≫ f) ⁻¹ᵁ W.val := fun _ hx ↦ hVW (hV'V hx)
  rw [h.grassmannianι_pullbackGrassmannianHom_assoc _ k hV'V,
    f.grassmannianι_pullbackGrassmannianHom E k hVW,
    Modules.Hom.grassmannianι_grassmannianComap_assoc,
    (h ≫ f).grassmannianι_pullbackGrassmannianHom E k hV'W]
  let M₁ := (Modules.pullback f).obj E
  let M₂ := (Modules.pullback h).obj M₁
  let M₃ := (Modules.pullback (h ≫ f)).obj E
  let := (f.appLE W.val V.val hVW).hom.toAlgebra
  let := (h.appLE V.val V'.val hV'V).hom.toAlgebra
  let := ((h ≫ f).appLE W.val V'.val hV'W).hom.toAlgebra
  have : IsScalarTower Γ(S, W.val) Γ(X, V.val) Γ(T, V'.val) := .of_algebraMap_eq fun r ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  let := Module.compHom Γ(M₁, V.val) (f.appLE W.val V.val hVW).hom
  have := IsScalarTower.of_compHom Γ(S, W.val) Γ(X, V.val) Γ(M₁, V.val)
  let := Module.compHom Γ(M₂, V'.val) (h.appLE V.val V'.val hV'V).hom
  have := IsScalarTower.of_compHom Γ(X, V.val) Γ(T, V'.val) Γ(M₂, V'.val)
  let := Module.compHom Γ(M₂, V'.val) ((h ≫ f).appLE W.val V'.val hV'W).hom
  have := IsScalarTower.of_compHom Γ(S, W.val) Γ(T, V'.val) Γ(M₂, V'.val)
  let := Module.compHom Γ(M₃, V'.val) ((h ≫ f).appLE W.val V'.val hV'W).hom
  have := IsScalarTower.of_compHom Γ(S, W.val) Γ(T, V'.val) Γ(M₃, V'.val)
  have : IsScalarTower Γ(S, W.val) Γ(X, V.val) Γ(M₂, V'.val) := .of_algebraMap_smul fun r x ↦ by
    rw [← algebraMap_smul Γ(T, V'.val) (algebraMap Γ(S, W.val) Γ(X, V.val) r) x,
      ← algebraMap_smul Γ(T, V'.val) r x, ← IsScalarTower.algebraMap_apply]
  have h₁ := f.isBaseChange_pullbackSectionsLE_appLE E W.property V.property hVW
  have h₂ := h.isBaseChange_pullbackSectionsLE_appLE M₁ V.property V'.property hV'V
  have h₃ := (h ≫ f).isBaseChange_pullbackSectionsLE_appLE E W.property V'.property hV'W
  let ψ : M₃ ⟶ M₂ := (Modules.pullbackComp h f).inv.app E
  have key := IsBaseChange.grassmannianComap_comp_grassmannianSchemeHom h₃ (h₁.comp h₂)
    LinearMap.id Function.surjective_id (ψ.appₗ V'.val)
    (Modules.Hom.appₗ_surjective_of_epi_of_isAffineOpen ψ V'.val V'.property) (fun m ↦ ?_) k
  · rw [LinearMap.grassmannianComap_id, Category.comp_id,
      ← IsBaseChange.grassmannianSchemeHom_comp (hf := h₁) (hg := h₂)] at key
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ grassmannianι E k W) key.symm).trans (Category.assoc _ _ _))
  · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.id_apply,
      LinearMap.coe_toLinearMapOfCompHom, Modules.Hom.appₗ_apply]
    exact f.pullbackSectionsLE_comp E W.val h V.val hVW hV'V m

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {T X S : Scheme.{u}} {f : X ⟶ S} {E : S.Modules} [E.IsQuasicoherent]

section Classify

variable {g : T ⟶ X} {k : ℕ} {Q : FiniteLocallyFreeSheaf T}

/-- **The base change comparison on points.** For `g : T ⟶ X`, the comparison
`G(k, f^* E) ⟶ G(k, E)` sends the point classifying a quotient `q : g^* f^* E ⟶ Q` to the point
classifying `(g ≫ f)^* E ≅ g^* f^* E ⟶ Q`. -/
@[reassoc]
theorem grassmannianClassifyingHom_pullbackGrassmannianHom
    (q : (Modules.pullback g).obj ((Modules.pullback f).obj E) ⟶ Q.obj) [Epi q]
    (hk : ∀ x, Q.rank x = k) :
    q.grassmannianClassifyingHom hk ≫ f.pullbackGrassmannianHom E k =
      ((Modules.pullbackComp g f).inv.app E ≫ q).grassmannianClassifyingHom hk := by
  rw [grassmannianClassifyingHom_def, grassmannianClassifyingHom_def, Category.assoc,
    g.pullbackGrassmannianHom_comp f, grassmannianSection_comp_assoc]

end Classify

variable {F : X.Modules} [F.IsQuasicoherent] (p : (Modules.pullback f).obj E ⟶ F) [Epi p] (k : ℕ)

/-- For an epimorphism `p : f^* E ⟶ F` with `f : X ⟶ S`, the morphism `G(k, F) ⟶ G(k, E)` over `f`:
the closed immersion `G(k, F) ⟶ G(k, f^* E)` induced by `p` followed by the base change comparison
`G(k, f^* E) ⟶ G(k, E)`. -/
def grassmannianToBaseChange : grassmannian F k ⟶ grassmannian E k :=
  p.grassmannianComap k ≫ f.pullbackGrassmannianHom E k

theorem grassmannianToBaseChange_def :
    p.grassmannianToBaseChange k = p.grassmannianComap k ≫ f.pullbackGrassmannianHom E k :=
  (rfl)

/-- The morphism `G(k, F) ⟶ G(k, E)` induced by `p : f^* E ⟶ F` lies over `f`. -/
@[reassoc (attr := simp)]
theorem grassmannianToBaseChange_toBase :
    p.grassmannianToBaseChange k ≫ grassmannianToBase E k = grassmannianToBase F k ≫ f := by
  rw [grassmannianToBaseChange_def, Category.assoc, Scheme.Hom.pullbackGrassmannianHom_toBase,
    grassmannianComap_toBase_assoc]

variable {k} in
/-- **The morphism `G(k, F) ⟶ G(k, E)` on points.** For `g : T ⟶ X`, it sends the point classifying
a quotient `q : g^* F ⟶ Q` to the point classifying the composite
`(g ≫ f)^* E ≅ g^* f^* E ⟶ g^* F ⟶ Q`. -/
@[reassoc]
theorem grassmannianClassifyingHom_grassmannianToBaseChange {g : T ⟶ X}
    {Q : FiniteLocallyFreeSheaf T} (q : (Modules.pullback g).obj F ⟶ Q.obj) [Epi q]
    (hk : ∀ x, Q.rank x = k) :
    q.grassmannianClassifyingHom hk ≫ p.grassmannianToBaseChange k =
      ((Modules.pullbackComp g f).inv.app E ≫
        (Modules.pullback g).map p ≫ q).grassmannianClassifyingHom hk := by
  rw [grassmannianToBaseChange_def, grassmannianClassifyingHom_grassmannianComap_assoc,
    grassmannianClassifyingHom_pullbackGrassmannianHom]

section Classified

variable {k} {g : T ⟶ X} (j : T ⟶ grassmannian F k) (hj : j ≫ grassmannianToBase F k = g)

/-- For `j : T ⟶ G(k, F)` over `g : T ⟶ X`, the quotient of `(g ≫ f)^* E` classified by
`T ⟶ G(k, F) ⟶ G(k, E)` is the quotient of `g^* F` classified by `j`. The projection from
`(g ≫ f)^* E` is the composite `(g ≫ f)^* E ≅ g^* f^* E ⟶ g^* F` followed by the projection from
`g^* F` (`grassmannianClassifiedQuotientπ_grassmannianToBaseChangeClassifiedQuotientIso_hom`). -/
def grassmannianToBaseChangeClassifiedQuotientIso :
    ((g ≫ f).grassmannianClassifiedQuotient (j ≫ p.grassmannianToBaseChange k)
      (by rw [Category.assoc, grassmannianToBaseChange_toBase, reassoc_of% hj])).obj ≅
      (g.grassmannianClassifiedQuotient j hj).obj :=
  grassmannianClassifiedQuotientIsoOfEq
    ((Modules.pullbackComp g f).inv.app E ≫ (Modules.pullback g).map p ≫
      g.grassmannianClassifiedQuotientπ j hj) (g.rank_grassmannianClassifiedQuotient j hj) _ _
    (by rw [← grassmannianClassifyingHom_grassmannianToBaseChange,
      grassmannianClassifyingHom_grassmannianClassifiedQuotientπ])

@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_grassmannianToBaseChangeClassifiedQuotientIso_hom :
    (g ≫ f).grassmannianClassifiedQuotientπ (j ≫ p.grassmannianToBaseChange k)
        (by rw [Category.assoc, grassmannianToBaseChange_toBase, reassoc_of% hj]) ≫
      (p.grassmannianToBaseChangeClassifiedQuotientIso j hj).hom =
      (Modules.pullbackComp g f).inv.app E ≫ (Modules.pullback g).map p ≫
        g.grassmannianClassifiedQuotientπ j hj :=
  grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom _ _ _ _ _

end Classified

/-- **The Grassmannian of a quotient of a pulled back sheaf.** For an epimorphism `p : f^* E ⟶ F`
with `f : X ⟶ S`, the closed immersion `G(k, F) ⟶ X ×_S G(k, E)` over `X`. -/
def grassmannianToPullback :
    grassmannian F k ⟶ Limits.pullback f (grassmannianToBase E k) :=
  Limits.pullback.lift (grassmannianToBase F k) (p.grassmannianToBaseChange k)
    (p.grassmannianToBaseChange_toBase k).symm

@[reassoc (attr := simp)]
theorem grassmannianToPullback_fst :
    p.grassmannianToPullback k ≫ Limits.pullback.fst _ _ = grassmannianToBase F k :=
  Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem grassmannianToPullback_snd :
    p.grassmannianToPullback k ≫ Limits.pullback.snd _ _ = p.grassmannianToBaseChange k :=
  Limits.pullback.lift_snd _ _ _

/-- The closed immersion `G(k, F) ⟶ X ×_S G(k, E)` is the closed immersion `G(k, F) ⟶ G(k, f^* E)`
induced by `p` followed by the isomorphism `G(k, f^* E) ≅ X ×_S G(k, E)`. -/
theorem grassmannianToPullback_eq_grassmannianComap_comp :
    p.grassmannianToPullback k =
      p.grassmannianComap k ≫ (f.isPullback_pullbackGrassmannianHom E k).isoPullback.hom := by
  apply Limits.pullback.hom_ext
  · simp
  · simp [grassmannianToBaseChange_def]

/-- For an epimorphism `p : f^* E ⟶ F`, the morphism `G(k, F) ⟶ X ×_S G(k, E)` is a closed
immersion. No finiteness of `E` or `F` is needed. -/
instance isClosedImmersion_grassmannianToPullback :
    IsClosedImmersion (p.grassmannianToPullback k) := by
  rw [grassmannianToPullback_eq_grassmannianComap_comp]
  infer_instance

end AlgebraicGeometry.Scheme.Modules.Hom
