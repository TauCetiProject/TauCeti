/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
import TauCeti.AlgebraicGeometry.Grassmannian.ComapBaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.RightExact

/-!
# The functor of points of the relative Grassmannian along a surjection

Let `p : E' ⟶ E` be an epimorphism of quasi-coherent `𝒪_X`-modules on a scheme `X` and `k` a
natural number. It induces a closed immersion `G(k, E) ⟶ G(k, E')` over `X`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap`). This file describes it on points with
values in an arbitrary scheme `g : T ⟶ X`:

* it sends the point classifying a quotient `g^* E ⟶ Q` to the point classifying the composite
  `g^* E' ⟶ g^* E ⟶ Q`;
* a morphism `T ⟶ G(k, E')` over `g` factors through `G(k, E)`, in exactly one way, if and only if
  the quotient `g^* E' ⟶ Q` it classifies kills the image of `g^* (ker p)`.

Applied to the identity of `G(k, E)`, the first statement says that the closed immersion classifies
the composite of `p` with the universal quotient on `G(k, E)`. We also prove that the construction
commutes with base change along any `f : Y ⟶ X`. No finiteness of `E` or `E'` and no hypothesis on
`X` is used.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianComap`: the closed
  immersion on classified quotients.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap_eq_grassmannianClassifyingHom`: the
  closed immersion classifies the composite of `p` with the universal quotient.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComapClassifiedQuotientIso`: the quotient
  classified by `T ⟶ G(k, E) ⟶ G(k, E')` is the quotient classified by `T ⟶ G(k, E)`.
* `AlgebraicGeometry.Scheme.Modules.Hom.exists_comp_grassmannianComap_eq_iff` and
  `AlgebraicGeometry.Scheme.Modules.Hom.existsUnique_comp_grassmannianComap_eq`: the image of the
  closed immersion represents the quotients killing the kernel of `p`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_grassmannianComap_pullbackGrassmannianHom`: the closed
  immersion commutes with base change.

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

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {E E' : X.Modules} [E.IsQuasicoherent]
  [E'.IsQuasicoherent] (p : E' ⟶ E) [Epi p] (k : ℕ)

/-- **The closed immersion of relative Grassmannians along a surjection commutes with base
change.** For `f : Y ⟶ X`, the comparisons `G(k, f^* E) ⟶ G(k, E)` and `G(k, f^* E') ⟶ G(k, E')`
intertwine the closed immersions induced by `f^* p` and `p`. -/
@[reassoc]
theorem pullbackGrassmannianHom_grassmannianComap :
    f.pullbackGrassmannianHom E k ≫ p.grassmannianComap k =
      ((Modules.pullback f).map p).grassmannianComap k ≫ f.pullbackGrassmannianHom E' k := by
  refine f.grassmannian_hom_ext_of_affinePairs fun V U h ↦ ?_
  rw [f.grassmannianι_pullbackGrassmannianHom_assoc E k h,
    Modules.Hom.grassmannianι_grassmannianComap, Modules.Hom.grassmannianι_grassmannianComap_assoc,
    f.grassmannianι_pullbackGrassmannianHom E' k h]
  let _ := (f.appLE U.val V.val h).hom.toAlgebra
  let _ := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  let _ := Module.compHom Γ((Modules.pullback f).obj E', V.val) (f.appLE U.val V.val h).hom
  have _ := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  have _ := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E', V.val)
  refine (IsBaseChange.grassmannianComap_comp_grassmannianSchemeHom_assoc _ _ _ _ _ _
    (fun m ↦ ?_) k _).symm
  rw [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toLinearMapOfCompHom,
    Modules.Hom.appₗ_apply, Modules.Hom.appₗ_apply]
  exact pullbackSectionsLE_naturality f E' U.val V.val h p m

/-- The closed immersion `G(k, f^* E) ⟶ G(k, f^* E')` induced by `f^* p` is the base change along
`f : Y ⟶ X` of the closed immersion `G(k, E) ⟶ G(k, E')` induced by `p`. -/
theorem isPullback_grassmannianComap_pullbackGrassmannianHom :
    IsPullback (f.pullbackGrassmannianHom E k) (((Modules.pullback f).map p).grassmannianComap k)
      (p.grassmannianComap k) (f.pullbackGrassmannianHom E' k) := by
  refine IsPullback.of_bot (h₃₁ := f) (v₂₁ := grassmannianToBase _ k) ?_
    (f.pullbackGrassmannianHom_grassmannianComap p k)
    (f.isPullback_pullbackGrassmannianHom E' k).flip
  rw [Modules.Hom.grassmannianComap_toBase, Modules.Hom.grassmannianComap_toBase]
  exact (f.isPullback_pullbackGrassmannianHom E k).flip

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X T : Scheme.{u}} {E E' : X.Modules} [E.IsQuasicoherent] [E'.IsQuasicoherent]
  (p : E' ⟶ E) [Epi p] {k : ℕ} {g : T ⟶ X}

section Quotient

variable {Q : FiniteLocallyFreeSheaf T} (q : (Modules.pullback g).obj E ⟶ Q.obj) [Epi q]
  (hk : ∀ x, Q.rank x = k)

/-- The morphism classifying `q` is the section of `G(k, g^* E) ⟶ T` defined by `q`, followed by the
comparison `G(k, g^* E) ⟶ G(k, E)`. -/
private theorem grassmannianSection_comp_pullbackGrassmannianHom :
    q.grassmannianSection hk ≫ g.pullbackGrassmannianHom E k = q.grassmannianClassifyingHom hk := by
  rw [← q.grassmannianPullbackSection_grassmannianClassifyingHom hk,
    g.grassmannianPullbackSection_pullbackGrassmannianHom]

/-- **The closed immersion along a surjection on points.** For `g : T ⟶ X`, the closed immersion
`G(k, E) ⟶ G(k, E')` induced by `p : E' ⟶ E` sends the point classifying `q : g^* E ⟶ Q` to the
point classifying the composite `g^* E' ⟶ g^* E ⟶ Q`. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifyingHom_grassmannianComap :
    q.grassmannianClassifyingHom hk ≫ p.grassmannianComap k =
      ((Modules.pullback g).map p ≫ q).grassmannianClassifyingHom hk := by
  rw [← grassmannianSection_comp_pullbackGrassmannianHom,
    ← grassmannianSection_comp_pullbackGrassmannianHom, Category.assoc,
    g.pullbackGrassmannianHom_grassmannianComap, grassmannianSection_comp_assoc]

end Quotient

variable (k) in
/-- **The universal quotient along a surjection.** The closed immersion `G(k, E) ⟶ G(k, E')`
induced by `p : E' ⟶ E` classifies the composite of `p`, pulled back to `G(k, E)`, with the
universal quotient of `G(k, E)`. -/
theorem grassmannianComap_eq_grassmannianClassifyingHom :
    p.grassmannianComap k =
      ((Modules.pullback (grassmannianToBase E k)).map p ≫
        grassmannianUniversalQuotientπ E k).grassmannianClassifyingHom
          (rank_grassmannianUniversalQuotient E k) := by
  rw [← grassmannianClassifyingHom_grassmannianComap,
    grassmannianClassifyingHom_grassmannianUniversalQuotientπ, Category.id_comp]

section Classified

variable (f : T ⟶ grassmannian E k) (hf : f ≫ grassmannianToBase E k = g)

/-- The composite of a morphism `f : T ⟶ G(k, E)` over `g` with the closed immersion induced by `p`
classifies the composite of `g^* p` with the quotient classified by `f`. -/
theorem comp_grassmannianComap_eq_grassmannianClassifyingHom :
    f ≫ p.grassmannianComap k =
      ((Modules.pullback g).map p ≫
        g.grassmannianClassifiedQuotientπ f hf).grassmannianClassifyingHom
          (g.rank_grassmannianClassifiedQuotient f hf) := by
  rw [← grassmannianClassifyingHom_grassmannianComap,
    grassmannianClassifyingHom_grassmannianClassifiedQuotientπ]

/-- If `f'` classifies `q`, then the quotient classified by `f'` is the target of `q`, compatibly
with the projections. -/
private theorem exists_iso_of_eq_grassmannianClassifyingHom {Q : FiniteLocallyFreeSheaf T}
    (q : (Modules.pullback g).obj E ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = k)
    (h : f = q.grassmannianClassifyingHom hk) :
    ∃ e : (g.grassmannianClassifiedQuotient f hf).obj ≅ Q.obj,
      g.grassmannianClassifiedQuotientπ f hf ≫ e.hom = q := by
  subst h
  exact ⟨q.grassmannianClassifiedQuotientIso hk,
    q.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom hk⟩

/-- **The classified quotient along a surjection.** For `f : T ⟶ G(k, E)` over `g : T ⟶ X`, the
quotient of `g^* E'` classified by the composite of `f` with the closed immersion induced by
`p : E' ⟶ E` is the quotient of `g^* E` classified by `f`. The projection from `g^* E'` is the
composite of `g^* p` with the projection from `g^* E`
(`grassmannianClassifiedQuotientπ_grassmannianComapClassifiedQuotientIso_hom`). -/
def grassmannianComapClassifiedQuotientIso :
    (g.grassmannianClassifiedQuotient (f ≫ p.grassmannianComap k)
      (by rw [Category.assoc, grassmannianComap_toBase, hf])).obj ≅
      (g.grassmannianClassifiedQuotient f hf).obj :=
  (exists_iso_of_eq_grassmannianClassifyingHom _ _ _ _
    (p.comp_grassmannianComap_eq_grassmannianClassifyingHom f hf)).choose

@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_grassmannianComapClassifiedQuotientIso_hom :
    g.grassmannianClassifiedQuotientπ (f ≫ p.grassmannianComap k)
        (by rw [Category.assoc, grassmannianComap_toBase, hf]) ≫
      (p.grassmannianComapClassifiedQuotientIso f hf).hom =
      (Modules.pullback g).map p ≫ g.grassmannianClassifiedQuotientπ f hf :=
  (exists_iso_of_eq_grassmannianClassifyingHom _ _ _ _
    (p.comp_grassmannianComap_eq_grassmannianClassifyingHom f hf)).choose_spec

end Classified

section Image

variable (f : T ⟶ grassmannian E' k) (hf : f ≫ grassmannianToBase E' k = g)

/-- **The image of the closed immersion along a surjection.** A morphism `f : T ⟶ G(k, E')` over
`g : T ⟶ X` factors through the closed immersion `G(k, E) ⟶ G(k, E')` induced by `p : E' ⟶ E` if
and only if the quotient of `g^* E'` classified by `f` kills the image of `g^* (ker p)`. -/
theorem exists_comp_grassmannianComap_eq_iff :
    (∃ f' : T ⟶ grassmannian E k, f' ≫ p.grassmannianComap k = f) ↔
      (Modules.pullback g).map (kernel.ι p) ≫ g.grassmannianClassifiedQuotientπ f hf = 0 := by
  constructor
  · rintro ⟨f', rfl⟩
    have hf' : f' ≫ grassmannianToBase E k = g := by
      rw [← hf, Category.assoc, grassmannianComap_toBase]
    rw [← cancel_mono (p.grassmannianComapClassifiedQuotientIso f' hf').hom, Category.assoc,
      grassmannianClassifiedQuotientπ_grassmannianComapClassifiedQuotientIso_hom,
      ← Functor.map_comp_assoc, kernel.condition, Functor.map_zero, zero_comp, zero_comp]
  · intro h
    -- `g^* E` is the cokernel of `g^* (ker p) ⟶ g^* E'`, so the quotient factors through `g^* p`.
    have hex := exact_map_pullback g (ShortComplex.exact_kernel p)
    have : Epi (((ShortComplex.mk _ _ (kernel.condition p)).map (Modules.pullback g)).g) :=
      inferInstanceAs (Epi ((Modules.pullback g).map p))
    let q : (Modules.pullback g).obj E ⟶ (g.grassmannianClassifiedQuotient f hf).obj :=
      hex.desc _ h
    have hq : (Modules.pullback g).map p ≫ q = g.grassmannianClassifiedQuotientπ f hf :=
      hex.g_desc _ h
    have : Epi ((Modules.pullback g).map p ≫ q) := by rw [hq]; infer_instance
    have : Epi q := epi_of_epi ((Modules.pullback g).map p) q
    refine ⟨q.grassmannianClassifyingHom (g.rank_grassmannianClassifiedQuotient f hf), ?_⟩
    rw [grassmannianClassifyingHom_grassmannianComap]
    simp only [hq, grassmannianClassifyingHom_grassmannianClassifiedQuotientπ]

/-- If the quotient of `g^* E'` classified by `f : T ⟶ G(k, E')` over `g : T ⟶ X` kills the image of
`g^* (ker p)`, then `f` factors uniquely through the closed immersion `G(k, E) ⟶ G(k, E')` induced
by `p : E' ⟶ E`, by a morphism over `g`. -/
theorem existsUnique_comp_grassmannianComap_eq
    (h : (Modules.pullback g).map (kernel.ι p) ≫ g.grassmannianClassifiedQuotientπ f hf = 0) :
    ∃! f' : T ⟶ grassmannian E k,
      f' ≫ grassmannianToBase E k = g ∧ f' ≫ p.grassmannianComap k = f := by
  obtain ⟨f', hf'⟩ := (p.exists_comp_grassmannianComap_eq_iff f hf).mpr h
  refine ⟨f', ⟨?_, hf'⟩, fun f'' hf'' ↦ ?_⟩
  · rw [← hf, ← hf', Category.assoc, grassmannianComap_toBase]
  · rw [← cancel_mono (p.grassmannianComap k), hf''.2, hf']

/-- A quotient `q : g^* E' ⟶ Q` is classified by a point of the closed subscheme `G(k, E)` of
`G(k, E')` if and only if it kills the image of `g^* (ker p)`. -/
theorem exists_comp_grassmannianComap_eq_grassmannianClassifyingHom_iff
    {Q : FiniteLocallyFreeSheaf T} (q : (Modules.pullback g).obj E' ⟶ Q.obj) [Epi q]
    (hk : ∀ x, Q.rank x = k) :
    (∃ f' : T ⟶ grassmannian E k, f' ≫ p.grassmannianComap k = q.grassmannianClassifyingHom hk) ↔
      (Modules.pullback g).map (kernel.ι p) ≫ q = 0 := by
  rw [p.exists_comp_grassmannianComap_eq_iff _ (q.grassmannianClassifyingHom_toBase hk),
    ← cancel_mono (q.grassmannianClassifiedQuotientIso hk).hom, Category.assoc, zero_comp,
    grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom]

end Image

end AlgebraicGeometry.Scheme.Modules.Hom
