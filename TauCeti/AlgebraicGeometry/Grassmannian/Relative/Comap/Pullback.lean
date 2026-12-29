/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Classified

import TauCeti.AlgebraicGeometry.Scheme.Sections.Tower

/-!
# The relative Grassmannian of a quotient of a pulled back sheaf

Let `f : X ⟶ S` be a morphism of schemes, `E` a quasi-coherent sheaf on `S`, and
`p : f^* E ⟶ F` an epimorphism of quasi-coherent sheaves on `X`. The Grassmannian `G(k, F)` is a
closed subscheme of `G(k, f^* E)`, and the latter is the base change `X ×_S G(k, E)`. This file
studies the resulting closed immersion

`G(k, F) ⟶ X ×_S G(k, E)`

over `X` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianToPullback`). Its second projection
`G(k, F) ⟶ G(k, E)` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianPullbackHom`) sends the
point classifying a quotient `g^* F ⟶ Q`, for `g : T ⟶ X`, to the point classifying the composite
`(g ≫ f)^* E ≅ g^* f^* E ⟶ g^* F ⟶ Q`.

For `E` free of rank `n` the target is the product of `X` with the Grassmannian of rank-`k`
quotients of a free module of rank `n`, so every presentation `𝒪_X^n ⟶ F` embeds `G(k, F)` in such a
product. For `F = Ω_{X/k}` and `X` embedded in affine space, this is the ambient space of the graph
of the Gauss map.

The computation on points rests on the functoriality of the base change comparison
`G(k, f^* E) ⟶ G(k, E)` in `f` (`AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom_comp`).

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianPullbackHom p k`: the morphism
  `G(k, F) ⟶ G(k, E)` over `f` induced by `p : f^* E ⟶ F`.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianToPullback p k`: the closed immersion
  `G(k, F) ⟶ X ×_S G(k, E)` over `X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom_comp`: the comparison
  `G(k, h^* f^* E) ⟶ G(k, f^* E) ⟶ G(k, E)` is the comparison along `h ≫ f`.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_pullbackGrassmannianHom` and
  `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianPullbackHom`: the
  two morphisms to `G(k, E)` on classified quotients.
* `AlgebraicGeometry.Scheme.Modules.Hom.isClosedImmersion_grassmannianToPullback`: the morphism
  `G(k, F) ⟶ X ×_S G(k, E)` is a closed immersion.
* `AlgebraicGeometry.Scheme.Modules.Hom.isPullback_grassmannianPullbackHom`: for an isomorphism
  `p : f^* E ⟶ F`, the Grassmannian `G(k, F)` is the base change `X ×_S G(k, E)`.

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
  refine h.grassmannian_hom_ext_of_affineTriples f fun V' V W hV'V hVW ↦ ?_
  have hV'W : V'.val ≤ (h ≫ f) ⁻¹ᵁ W.val := fun _ hx ↦ hVW (hV'V hx)
  rw [h.grassmannianι_pullbackGrassmannianHom_assoc _ k hV'V,
    f.grassmannianι_pullbackGrassmannianHom E k hVW,
    Modules.Hom.grassmannianι_grassmannianComap_assoc,
    (h ≫ f).grassmannianι_pullbackGrassmannianHom E k hV'W]
  -- On this chart both sides are induced by base changes of `Γ(E, W)`: to `Γ((h ≫ f)^* E, V')`
  -- directly (`h₃`), and to `Γ(h^* f^* E, V')` through `Γ(f^* E, V)` (`h₁.comp h₂`). The instances
  -- below are the scalar towers for these base changes.
  let M₁ := (Modules.pullback f).obj E
  let M₂ := (Modules.pullback h).obj M₁
  let M₃ := (Modules.pullback (h ≫ f)).obj E
  let := (f.appLE W.val V.val hVW).hom.toAlgebra
  let := (h.appLE V.val V'.val hV'V).hom.toAlgebra
  let := ((h ≫ f).appLE W.val V'.val hV'W).hom.toAlgebra
  have := h.isScalarTower_appLE f hVW hV'V
  let := Module.compHom Γ(M₁, V.val) (f.appLE W.val V.val hVW).hom
  have := IsScalarTower.of_compHom Γ(S, W.val) Γ(X, V.val) Γ(M₁, V.val)
  let := Module.compHom Γ(M₂, V'.val) (h.appLE V.val V'.val hV'V).hom
  have := IsScalarTower.of_compHom Γ(X, V.val) Γ(T, V'.val) Γ(M₂, V'.val)
  let := Module.compHom Γ(M₂, V'.val) ((h ≫ f).appLE W.val V'.val hV'W).hom
  have := IsScalarTower.of_compHom Γ(S, W.val) Γ(T, V'.val) Γ(M₂, V'.val)
  let := Module.compHom Γ(M₃, V'.val) ((h ≫ f).appLE W.val V'.val hV'W).hom
  have := IsScalarTower.of_compHom Γ(S, W.val) Γ(T, V'.val) Γ(M₃, V'.val)
  have : IsScalarTower Γ(S, W.val) Γ(X, V.val) Γ(M₂, V'.val) := .to₁₂₄ _ _ Γ(T, V'.val) _
  have h₁ := f.isBaseChange_pullbackSectionsLE_appLE E W.property V.property hVW
  have h₂ := h.isBaseChange_pullbackSectionsLE_appLE M₁ V.property V'.property hV'V
  have h₃ := (h ≫ f).isBaseChange_pullbackSectionsLE_appLE E W.property V'.property hV'W
  -- The two base changes of `Γ(E, W)` correspond under `(h ≫ f)^* E ≅ h^* f^* E`.
  let ψ : M₃ ⟶ M₂ := (Modules.pullbackComp h f).inv.app E
  have key := IsBaseChange.grassmannianComap_comp_grassmannianSchemeHom h₃ (h₁.comp h₂)
    LinearMap.id Function.surjective_id (ψ.appₗ V'.val)
    (Modules.Hom.appₗ_surjective_of_epi_of_isAffineOpen ψ V'.val V'.property) (fun m ↦ ?_) k
  · rw [LinearMap.grassmannianComap_id, Category.comp_id,
      ← IsBaseChange.grassmannianSchemeHom_comp (hf := h₁) (hg := h₂)] at key
    exact (reassoc_of% key.symm) (grassmannianι E k W)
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
def grassmannianPullbackHom : grassmannian F k ⟶ grassmannian E k :=
  p.grassmannianComap k ≫ f.pullbackGrassmannianHom E k

theorem grassmannianPullbackHom_def :
    p.grassmannianPullbackHom k = p.grassmannianComap k ≫ f.pullbackGrassmannianHom E k :=
  (rfl)

/-- The morphism `G(k, F) ⟶ G(k, E)` induced by `p : f^* E ⟶ F` lies over `f`. -/
@[reassoc (attr := simp)]
theorem grassmannianPullbackHom_toBase :
    p.grassmannianPullbackHom k ≫ grassmannianToBase E k = grassmannianToBase F k ≫ f := by
  rw [grassmannianPullbackHom_def, Category.assoc, Scheme.Hom.pullbackGrassmannianHom_toBase,
    grassmannianComap_toBase_assoc]

variable {k} in
/-- **The morphism `G(k, F) ⟶ G(k, E)` on points.** For `g : T ⟶ X`, it sends the point classifying
a quotient `q : g^* F ⟶ Q` to the point classifying the composite
`(g ≫ f)^* E ≅ g^* f^* E ⟶ g^* F ⟶ Q`. -/
@[reassoc]
theorem grassmannianClassifyingHom_grassmannianPullbackHom {g : T ⟶ X}
    {Q : FiniteLocallyFreeSheaf T} (q : (Modules.pullback g).obj F ⟶ Q.obj) [Epi q]
    (hk : ∀ x, Q.rank x = k) :
    q.grassmannianClassifyingHom hk ≫ p.grassmannianPullbackHom k =
      ((Modules.pullbackComp g f).inv.app E ≫
        (Modules.pullback g).map p ≫ q).grassmannianClassifyingHom hk := by
  rw [grassmannianPullbackHom_def, grassmannianClassifyingHom_grassmannianComap_assoc,
    grassmannianClassifyingHom_pullbackGrassmannianHom]

section Classified

variable {k} {g : T ⟶ X} (j : T ⟶ grassmannian F k) (hj : j ≫ grassmannianToBase F k = g)

/-- For `j : T ⟶ G(k, F)` over `g : T ⟶ X`, the quotient of `(g ≫ f)^* E` classified by
`T ⟶ G(k, F) ⟶ G(k, E)` is the quotient of `g^* F` classified by `j`. The projection from
`(g ≫ f)^* E` is the composite `(g ≫ f)^* E ≅ g^* f^* E ⟶ g^* F` followed by the projection from
`g^* F` (`grassmannianClassifiedQuotientπ_grassmannianPullbackHomClassifiedQuotientIso_hom`). -/
def grassmannianPullbackHomClassifiedQuotientIso :
    ((g ≫ f).grassmannianClassifiedQuotient (j ≫ p.grassmannianPullbackHom k)
      (by rw [Category.assoc, grassmannianPullbackHom_toBase, reassoc_of% hj])).obj ≅
      (g.grassmannianClassifiedQuotient j hj).obj :=
  grassmannianClassifiedQuotientIsoOfEq
    ((Modules.pullbackComp g f).inv.app E ≫ (Modules.pullback g).map p ≫
      g.grassmannianClassifiedQuotientπ j hj) (g.rank_grassmannianClassifiedQuotient j hj) _ _
    (by rw [← grassmannianClassifyingHom_grassmannianPullbackHom,
      grassmannianClassifyingHom_grassmannianClassifiedQuotientπ])

@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_grassmannianPullbackHomClassifiedQuotientIso_hom :
    (g ≫ f).grassmannianClassifiedQuotientπ (j ≫ p.grassmannianPullbackHom k)
        (by rw [Category.assoc, grassmannianPullbackHom_toBase, reassoc_of% hj]) ≫
      (p.grassmannianPullbackHomClassifiedQuotientIso j hj).hom =
      (Modules.pullbackComp g f).inv.app E ≫ (Modules.pullback g).map p ≫
        g.grassmannianClassifiedQuotientπ j hj :=
  grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom _ _ _ _ _

end Classified

/-- **The Grassmannian of a quotient of a pulled back sheaf.** For an epimorphism `p : f^* E ⟶ F`
with `f : X ⟶ S`, the closed immersion `G(k, F) ⟶ X ×_S G(k, E)` over `X`. -/
def grassmannianToPullback :
    grassmannian F k ⟶ Limits.pullback f (grassmannianToBase E k) :=
  Limits.pullback.lift (grassmannianToBase F k) (p.grassmannianPullbackHom k)
    (p.grassmannianPullbackHom_toBase k).symm

@[reassoc (attr := simp)]
theorem grassmannianToPullback_fst :
    p.grassmannianToPullback k ≫ Limits.pullback.fst _ _ = grassmannianToBase F k :=
  Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem grassmannianToPullback_snd :
    p.grassmannianToPullback k ≫ Limits.pullback.snd _ _ = p.grassmannianPullbackHom k :=
  Limits.pullback.lift_snd _ _ _

/-- The closed immersion `G(k, F) ⟶ X ×_S G(k, E)` is the closed immersion `G(k, F) ⟶ G(k, f^* E)`
induced by `p` followed by the isomorphism `G(k, f^* E) ≅ X ×_S G(k, E)`. -/
theorem grassmannianToPullback_eq_grassmannianComap_comp :
    p.grassmannianToPullback k =
      p.grassmannianComap k ≫ (f.isPullback_pullbackGrassmannianHom E k).isoPullback.hom := by
  apply Limits.pullback.hom_ext
  · simp
  · simp [grassmannianPullbackHom_def]

/-- For an epimorphism `p : f^* E ⟶ F`, the morphism `G(k, F) ⟶ X ×_S G(k, E)` is a closed
immersion. No finiteness of `E` or `F` is needed. -/
instance isClosedImmersion_grassmannianToPullback :
    IsClosedImmersion (p.grassmannianToPullback k) := by
  rw [grassmannianToPullback_eq_grassmannianComap_comp]
  infer_instance

end AlgebraicGeometry.Scheme.Modules.Hom

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {E : S.Modules} [E.IsQuasicoherent] {F : X.Modules}
  [F.IsQuasicoherent] (p : (Modules.pullback f).obj E ⟶ F) [IsIso p] (k : ℕ)

/-- **Base change of the relative Grassmannian along an isomorphism.** For an isomorphism
`p : f^* E ⟶ F` with `f : X ⟶ S`, the Grassmannian `G(k, F)` is the fibre product
`X ×_S G(k, E)`, through `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianPullbackHom`. -/
theorem isPullback_grassmannianPullbackHom :
    IsPullback (grassmannianToBase F k) (p.grassmannianPullbackHom k) f
      (grassmannianToBase E k) := by
  have h₁ : IsPullback (p.grassmannianComap k) (grassmannianToBase F k)
      (grassmannianToBase _ k) (𝟙 X) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, grassmannianComap_toBase]⟩
  rw [grassmannianPullbackHom_def]
  simpa only [Category.id_comp] using
    (h₁.paste_horiz (f.isPullback_pullbackGrassmannianHom E k).flip).flip

end AlgebraicGeometry.Scheme.Modules.Hom
