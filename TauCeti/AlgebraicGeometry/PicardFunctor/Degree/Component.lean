/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PicZero
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Pullback
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.Subsheaf
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Degree components of the relative Picard fppf sheaf

Let `f : X ⟶ S` be a morphism of schemes and `Pic_{X/S}` its relative Picard fppf sheaf, the
fppf sheafification of `T ↦ Pic(X_T) / Pic(T)`. A section of `Pic_{X/S}` over a test scheme `T`
need not be the class of a line bundle on `X_T`; it is only one fppf-locally on `T`. This file
nevertheless reads off its degree on each geometric fibre, and cuts out the subsheaf `Picᵈ_{X/S}`
of sections of degree `d` on every geometric fibre. Here the degree of a line bundle `L` on a
fibre over `K` is its Euler-characteristic degree `χ(L) - χ(𝒪)`, computed from `H⁰` and `H¹`
(`LineBundleClass.eulerDegree`). It is the usual degree when the fibres are proper curves; for
other `f` it is still defined, but can take junk values.

The point is that fppf covers of the spectrum of an algebraically closed field `K` split
(`AlgebraicGeometry.Scheme.eq_top_of_mem_fppfTopology_over_of_isAlgClosed`). Hence over a
geometric point `Spec K ⟶ S` the sheafification map `Pic(X_K) / Pic(Spec K) → Pic_{X/S}(Spec K)`
is bijective (`relativePicardToFppfSheaf_app_bijective_of_isAlgClosed`), and the restriction of a
section `σ` over `T` to a geometric point `ξ : Spec K ⟶ T` is the class of an actual line bundle
on the fibre `X_ξ`. Its degree is the fibre degree `relativePicardFppfSheafFiberDegree f ξ σ`.
It is the fibre degree `relativePicardFiberDegree` on actual classes
(`relativePicardFppfSheafFiberDegree_toFppfSheaf`), natural in `T`
(`relativePicardFppfSheafFiberDegree_map`), and additive for a smooth proper geometrically
connected family of curves.

The degree component `relativePicardDegreeFppfSubfunctor f d` consists of the sections whose
fibre degree is `d` at every geometric point. It is a subsheaf: a geometric point of `T` factors
through every fppf cover of `T`, since the cover splits over it
(`isSheaf_relativePicardDegreeFppfSubfunctor`). The class of a line bundle on `X_T` lies in
`Picᵈ_{X/S}(T)` exactly when it has degree `d` on every geometric fibre of `X_T ⟶ T`, and the
zero section lies in `Pic⁰`. Over a nonempty test scheme the components are disjoint. The
components commute with arbitrary base change `S' ⟶ S` through
`relativePicardDegreeFppfSubfunctorBaseChangeIso`. At a field-valued point `Spec L ⟶ S` with
quasi-compact and quasi-separated fibre, the class of a line bundle on the fibre lies in
`Picᵈ_{X/S}` exactly when its Euler-characteristic degree `LineBundleClass.eulerDegree` over `L`
is `d`, since extending the ground field does not change it.

An isomorphism over the base preserves fibre degrees, without finiteness hypotheses, and
identifies the corresponding degree components. Uniqueness of sections over the pullback of a
test scheme along an fppf covering morphism implies uniqueness over the original test scheme.

For a smooth proper geometrically connected family of curves:

* addition sends `Picᵈ × Picᵉ` to `Picᵈ⁺ᵉ`, negation sends `Picᵈ` to `Pic⁻ᵈ`, and
  multiplication by `n` sends `Picᵈ` to `Picⁿᵈ`;
* `abelMapOfDegreeToPicardDegreeFppf` sends a relative effective Cartier divisor of degree `d`
  to its class in `Picᵈ`. Every `Picᵈ` has a section over `X` itself, `d` times the class of
  the graph of the diagonal
  (`relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty`);
* `Pic⁰` is the image of the degree-zero Picard sheaf `relativePicardDegreeZeroFppfSheaf f`
  (`range_relativePicardDegreeZeroFppfSheafι`), which it identifies with `Pic⁰`
  (`relativePicardDegreeZeroFppfSheafIso`).

Over a disconnected test scheme a section can have different degrees on different components,
and then lies in no `Picᵈ`: the components cover `Pic_{X/S}` only once the degree is known to be
locally constant.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafFiberDegree`: the degree of a section of the
  relative Picard fppf sheaf on the fibre over a geometric point;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeFppfSubfunctor`: the degree-`d` component
  `Picᵈ_{X/S}`, as a subfunctor of the relative Picard fppf sheaf;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeFppfSheaf`: the same component as an fppf sheaf
  of sets;
* `TauCeti.AlgebraicGeometry.abelMapOfDegreeToPicardDegreeFppf`: the degree-`d` Abel map
  from relative effective Cartier divisors into `Picᵈ`;
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor`
  `_iff`: membership of an actual line-bundle class;
* `TauCeti.AlgebraicGeometry.add_mem_relativePicardDegreeFppfSubfunctor_obj`: degrees add;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeTranslateEquiv`,
  `TauCeti.AlgebraicGeometry.relativePicardDegreeTranslateIso`: translation by a local class
  on a test scheme and natural translation by a section over the base;
* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafFiberDegree_pullback_of_isIso`,
  `TauCeti.AlgebraicGeometry.relativePicardDegreeFppfSubfunctorPullbackIso`: invariance of fibre
  degree and degree components under an isomorphism over the base;
* `TauCeti.AlgebraicGeometry.subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_fppf_cover`:
  descent of uniqueness along an fppf covering morphism;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty`: `Picᵈ` has
  a section over `X`;
* `TauCeti.AlgebraicGeometry.range_relativePicardDegreeZeroFppfSheafι`,
  `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFppfSheafIso`: `Pic⁰` is the degree-zero
  Picard sheaf;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroToFppfSheaf_app_bijective_of_bijective`:
  bijectivity of the full sheafification comparison at a test scheme implies degree-zero
  bijectivity there;
* `TauCeti.AlgebraicGeometry.isIso_relativePicardDegreeZeroToFppfSheaf`: the degree-zero
  presheaf is an fppf sheaf whenever the full Picard presheaf is an fppf sheaf;
* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafBaseChangeIso_hom_app_mem_relativePicardDegree`
  `FppfSubfunctor_iff`: base change of the components.
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor`
  `_iff_eulerDegree_eq`, `TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_mem_`
  `relativePicardDegreeFppfSubfunctor_iff`: at a field-valued point, and for the section attached
  to a line bundle on a scheme over a field, the degree component is read off from the degree.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, proof of Theorem 9.4.8.
* V. Dimitrov, Z. Gao, P. Habegger, *Uniformity in Mordell–Lang for curves*, Ann. of Math. 194
  (2021), Section 6.1.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

section GeometricPoint

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **The fibre degree of a section of the relative Picard fppf sheaf** at a geometric point
`ξ : Spec K ⟶ T` of a test scheme `T`: the restriction of the section to `ξ` is the class of a
line bundle on the fibre `Spec K ×_S X` (`exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed`),
and this is the Euler-characteristic degree `χ(L) - χ(𝒪)` from `H⁰` and `H¹`
(`LineBundleClass.eulerDegree`) of that line bundle, the usual degree when the fibre is a proper
curve. On the class of a line bundle on `X_T` it is the fibre degree
`relativePicardFiberDegree` (`relativePicardFppfSheafFiberDegree_toFppfSheaf`). -/
def relativePicardFppfSheafFiberDegree {T : (Over S)ᵒᵖ} (ξ : Spec (.of K) ⟶ T.unop.left)
    (σ : (relativePicardFppfSheaf f).obj.obj T) : ℤ :=
  relativePicardFiberDegree f (T := op (Over.mk (ξ ≫ T.unop.hom))) (𝟙 _)
    (QuotientGroup.mk (exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f (ξ ≫ T.unop.hom)
      ((relativePicardFppfSheaf f).obj.map
        (Over.homMk ξ : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop).op σ)).choose)

/-- **Computing the fibre degree from a local representative.** Let `σ` be a section of the
relative Picard fppf sheaf over `T` and `ξ : Spec K ⟶ T` a geometric point. If `ξ` factors as
`ζ` followed by `ψ : T' ⟶ T`, and the restriction of `σ` along `ψ` is the class of a line bundle
`a` on `X_{T'}`, then the fibre degree of `σ` at `ξ` is the fibre degree of `a` at `ζ`. -/
theorem relativePicardFppfSheafFiberDegree_eq_of_map_eq {T : (Over S)ᵒᵖ}
    (ξ : Spec (.of K) ⟶ T.unop.left) (σ : (relativePicardFppfSheaf f).obj.obj T) {T' : Over S}
    (ψ : T' ⟶ T.unop)
    (ζ : Spec (.of K) ⟶ T'.left) (hζ : ζ ≫ ψ.left = ξ) (a : LineBundleClass (pullback T'.hom f))
    (ha : (relativePicardToFppfSheaf f).app (op T') (relativePicardAddPresheafMk f (op T') a) =
      (relativePicardFppfSheaf f).obj.map ψ.op σ) :
    relativePicardFppfSheafFiberDegree f ξ σ =
      relativePicardFiberDegree f (T := op T') ζ (QuotientGroup.mk a) := by
  have hb := (exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f (ξ ≫ T.unop.hom)
    ((relativePicardFppfSheaf f).obj.map
      (Over.homMk ξ : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop).op σ)).choose_spec
  -- The geometric point, as a scheme over `S`, maps to `T'` through `ζ`.
  let χ : Over.mk (ξ ≫ T.unop.hom) ⟶ T' := Over.homMk ζ (by simp [← hζ])
  have hχ : χ ≫ ψ = Over.homMk ξ := by
    ext
    simp [χ, hζ]
  -- The chosen representative at the geometric point is the pullback of `a`.
  have key : relativePicardAddPresheafMk f _
      (exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f (ξ ≫ T.unop.hom)
        ((relativePicardFppfSheaf f).obj.map
          (Over.homMk ξ : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop).op σ)).choose =
      relativePicardAddPresheafMk f (op (Over.mk (ξ ≫ T.unop.hom)))
        (LineBundleClass.pullback ((Over.pullback f).map χ).left a) := by
    have hmap : relativePicardAddPresheafMk f (op (Over.mk (ξ ≫ T.unop.hom)))
        (LineBundleClass.pullback ((Over.pullback f).map χ).left a) =
        (relativePicardAddPresheaf f).map χ.op (relativePicardAddPresheafMk f (op T') a) :=
      (relativePicardAddPresheaf_map_mk f χ.op a).symm
    apply (relativePicardToFppfSheaf_app_bijective_of_isAlgClosed f _).1
    rw [hb, hmap, NatTrans.naturality_apply, ha, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp, hχ]
  have hmap : (QuotientGroup.mk (LineBundleClass.pullback ((Over.pullback f).map χ).left a) :
      (relativePicardPresheaf f).obj (op (Over.mk (ξ ≫ T.unop.hom)))) =
      (relativePicardPresheaf f).map χ.op (QuotientGroup.mk a) :=
    (relativePicardPresheaf_map_mk f χ.op a).symm
  have hζ' : 𝟙 _ ≫ χ.op.unop.left = ζ := by simp [χ]
  rw [relativePicardFppfSheafFiberDegree, (relativePicardAddPresheafMk_eq_iff f _ _ _).1 key, hmap]
  -- `exact` compares the carrier of `Pic(X_{T'}) / Pic(T')` with the quotient group at default
  -- transparency, which the motive of `rw` does not.
  exact (relativePicardFiberDegree_map f χ.op (𝟙 _) (QuotientGroup.mk a)).trans
    (congrArg (relativePicardFiberDegree f · (QuotientGroup.mk a)) hζ')

/-- **Computing the fibre degree at the geometric point itself.** If the restriction of a section
`σ` over `T` to the geometric point `ξ : Spec K ⟶ T` is the class of a line bundle `a` on the
fibre, then the fibre degree of `σ` at `ξ` is the fibre degree of `a`. -/
theorem relativePicardFppfSheafFiberDegree_eq_of_restrict_eq {T : (Over S)ᵒᵖ}
    (ξ : Spec (.of K) ⟶ T.unop.left) (σ : (relativePicardFppfSheaf f).obj.obj T)
    (a : LineBundleClass (pullback (ξ ≫ T.unop.hom) f))
    (ha : (relativePicardToFppfSheaf f).app (op (Over.mk (ξ ≫ T.unop.hom)))
        (relativePicardAddPresheafMk f (op (Over.mk (ξ ≫ T.unop.hom))) a) =
      (relativePicardFppfSheaf f).obj.map
        (Over.homMk ξ : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop).op σ) :
    relativePicardFppfSheafFiberDegree f ξ σ =
      relativePicardFiberDegree f (T := op (Over.mk (ξ ≫ T.unop.hom))) (𝟙 _)
        (QuotientGroup.mk a) :=
  relativePicardFppfSheafFiberDegree_eq_of_map_eq f ξ σ
    (Over.homMk ξ : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop) (𝟙 _) (by simp) a ha

/-- The fibre degree of the class of a line bundle on `X_T` is its fibre degree
`relativePicardFiberDegree`. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_toFppfSheaf {T : (Over S)ᵒᵖ}
    (ξ : Spec (.of K) ⟶ T.unop.left) (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardFppfSheafFiberDegree f ξ
        ((relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a)) =
      relativePicardFiberDegree f ξ (QuotientGroup.mk a) :=
  relativePicardFppfSheafFiberDegree_eq_of_map_eq f ξ _ (𝟙 T.unop) ξ (by simp) a (by simp)

/-- **Naturality of the fibre degree.** For a morphism `T' ⟶ T` of test schemes and a geometric
point `ξ : Spec K ⟶ T'`, the fibre degree at `ξ` of the restriction of a section to `T'` is its
fibre degree at the composite point `Spec K ⟶ T' ⟶ T`. -/
theorem relativePicardFppfSheafFiberDegree_map {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (ξ : Spec (.of K) ⟶ T'.unop.left) (σ : (relativePicardFppfSheaf f).obj.obj T) :
    relativePicardFppfSheafFiberDegree f ξ ((relativePicardFppfSheaf f).obj.map φ σ) =
      relativePicardFppfSheafFiberDegree f (ξ ≫ φ.unop.left) σ := by
  let ι : Over.mk (ξ ≫ T'.unop.hom) ⟶ T'.unop := Over.homMk ξ
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f (ξ ≫ T'.unop.hom)
    ((relativePicardFppfSheaf f).obj.map ι.op ((relativePicardFppfSheaf f).obj.map φ σ))
  rw [relativePicardFppfSheafFiberDegree_eq_of_restrict_eq f ξ _ a ha,
    relativePicardFppfSheafFiberDegree_eq_of_map_eq f (ξ ≫ φ.unop.left) σ (ι ≫ φ.unop) (𝟙 _)
      (by simp [ι]) a (by rw [ha, op_comp, Quiver.Hom.op_unop, Functor.map_comp,
        ConcreteCategory.comp_apply])]

/-- The zero section has degree zero on every geometric fibre. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_zero {T : (Over S)ᵒᵖ}
    (ξ : Spec (.of K) ⟶ T.unop.left) :
    relativePicardFppfSheafFiberDegree f ξ (0 : (relativePicardFppfSheaf f).obj.obj T) = 0 := by
  rw [← map_zero ((relativePicardToFppfSheaf f).app T).hom, ← relativePicardAddPresheafMk_one,
    relativePicardFppfSheafFiberDegree_toFppfSheaf, relativePicardFiberDegree_mk,
    LineBundleClass.pullback_one, LineBundleClass.eulerDegree_one]

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- **The fibre degree is additive** for a smooth proper geometrically connected family of
curves. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_add {T : (Over S)ᵒᵖ} (ξ : Spec (.of K) ⟶ T.unop.left)
    (σ τ : (relativePicardFppfSheaf f).obj.obj T) :
    relativePicardFppfSheafFiberDegree f ξ (σ + τ) =
      relativePicardFppfSheafFiberDegree f ξ σ + relativePicardFppfSheafFiberDegree f ξ τ := by
  let ι : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop := Over.homMk ξ
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f (ξ ≫ T.unop.hom)
    ((relativePicardFppfSheaf f).obj.map ι.op σ)
  obtain ⟨b, hb⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f (ξ ≫ T.unop.hom)
    ((relativePicardFppfSheaf f).obj.map ι.op τ)
  rw [relativePicardFppfSheafFiberDegree_eq_of_restrict_eq f ξ σ a ha,
    relativePicardFppfSheafFiberDegree_eq_of_restrict_eq f ξ τ b hb,
    relativePicardFppfSheafFiberDegree_eq_of_restrict_eq f ξ (σ + τ) (a * b)
      (by rw [relativePicardAddPresheafMk_mul, map_add, map_add, ha, hb])]
  -- The product in `Pic(X_T) / Pic(T)` is the product of the quotient group; `exact` sees this
  -- through the carrier at default transparency.
  exact relativePicardFiberDegree_mul_of_smooth f (T := op (Over.mk (ξ ≫ T.unop.hom))) (𝟙 _)
    (QuotientGroup.mk a) (QuotientGroup.mk b)

/-- The fibre degree of the negative of a section is the negative of its fibre degree. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_neg {T : (Over S)ᵒᵖ} (ξ : Spec (.of K) ⟶ T.unop.left)
    (σ : (relativePicardFppfSheaf f).obj.obj T) :
    relativePicardFppfSheafFiberDegree f ξ (-σ) = -relativePicardFppfSheafFiberDegree f ξ σ := by
  rw [eq_neg_iff_add_eq_zero, ← relativePicardFppfSheafFiberDegree_add, neg_add_cancel,
    relativePicardFppfSheafFiberDegree_zero]

/-- The fibre degree of a difference of sections is the difference of their fibre degrees. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_sub {T : (Over S)ᵒᵖ} (ξ : Spec (.of K) ⟶ T.unop.left)
    (σ τ : (relativePicardFppfSheaf f).obj.obj T) :
    relativePicardFppfSheafFiberDegree f ξ (σ - τ) =
      relativePicardFppfSheafFiberDegree f ξ σ - relativePicardFppfSheafFiberDegree f ξ τ := by
  rw [sub_eq_add_neg, relativePicardFppfSheafFiberDegree_add,
    relativePicardFppfSheafFiberDegree_neg, ← sub_eq_add_neg]

end GeometricPoint

section Component

/-- **The degree-`d` component `Picᵈ_{X/S}`** of the relative Picard fppf sheaf of `f : X ⟶ S`:
at a test scheme `T`, the sections whose fibre degree is `d` at every geometric point
`Spec K ⟶ T`. It is a subsheaf (`isSheaf_relativePicardDegreeFppfSubfunctor`).

The fibre degree is the Euler-characteristic degree `χ(L) - χ(𝒪)` from `H⁰` and `H¹`
(`LineBundleClass.eulerDegree`) of a line bundle on a geometric fibre. It is the usual degree
when the fibres are proper curves, so for a family of curves this is the sheaf of classes of
degree `d`. A section of degree `0` on one component of a
disconnected `T` and of degree `1` on another lies in no component. -/
def relativePicardDegreeFppfSubfunctor (d : ℤ) :
    Subfunctor ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat) where
  obj T := {σ | ∀ (K : Type u) [Field K] [IsAlgClosed K] (ξ : Spec (.of K) ⟶ T.unop.left),
    relativePicardFppfSheafFiberDegree f ξ σ = d}
  map {_ _} φ σ hσ K _ _ ξ :=
    -- A section of the composite functor is a section of the fppf sheaf, restricted along `φ`.
    (relativePicardFppfSheafFiberDegree_map f φ ξ σ).trans (hσ K _)

/-- A section of the relative Picard fppf sheaf lies in `Picᵈ_{X/S}` exactly when its fibre
degree is `d` at every geometric point. -/
@[simp]
theorem mem_relativePicardDegreeFppfSubfunctor_obj_iff {d : ℤ} {T : (Over S)ᵒᵖ}
    (σ : (relativePicardFppfSheaf f).obj.obj T) :
    σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj T ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (ξ : Spec (.of K) ⟶ T.unop.left),
        relativePicardFppfSheafFiberDegree f ξ σ = d :=
  Iff.rfl

/-- **Membership of an actual class.** The class of a line bundle on `X_T` lies in
`Picᵈ_{X/S}(T)` exactly when it has degree `d` on the fibre of `X_T ⟶ T` over every geometric
point of `T`. -/
theorem relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff {d : ℤ}
    {T : (Over S)ᵒᵖ} (a : LineBundleClass (pullback T.unop.hom f)) :
    (relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a) ∈
        (relativePicardDegreeFppfSubfunctor f d).obj T ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (ξ : Spec (.of K) ⟶ T.unop.left),
        relativePicardFiberDegree f ξ (QuotientGroup.mk a) = d := by
  simp only [mem_relativePicardDegreeFppfSubfunctor_obj_iff,
    relativePicardFppfSheafFiberDegree_toFppfSheaf]

/-- **`Picᵈ_{X/S}` is an fppf subsheaf.** A section that lies in `Picᵈ_{X/S}` fppf-locally lies
in it: a geometric point of the test scheme factors through every fppf cover, since the cover
splits over it. -/
theorem isSheaf_relativePicardDegreeFppfSubfunctor (d : ℤ) :
    Presieve.IsSheaf (Scheme.fppfTopology.over S)
      (relativePicardDegreeFppfSubfunctor f d).toFunctor := by
  rw [Subfunctor.isSheaf_iff _
    ((relativePicardFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat))]
  intro T σ hσ K _ _ ξ
  let ι : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop := Over.homMk ξ
  -- The covering sieve pulled back to the geometric point is maximal, so it contains `ι`.
  have hι : (relativePicardDegreeFppfSubfunctor f d).sieveOfSection σ ι := by
    have htop := Scheme.eq_top_of_mem_fppfTopology_over_of_isAlgClosed K (ξ ≫ T.unop.hom) _
      ((Scheme.fppfTopology.over S).pullback_stable ι hσ)
    simpa using (Sieve.id_mem_iff_eq_top.2 htop : Sieve.pullback ι _ (𝟙 _))
  calc relativePicardFppfSheafFiberDegree f ξ σ =
        relativePicardFppfSheafFiberDegree f (𝟙 _ ≫ ι.op.unop.left) σ := by simp [ι]
    _ = relativePicardFppfSheafFiberDegree f (𝟙 _) ((relativePicardFppfSheaf f).obj.map ι.op σ) :=
        (relativePicardFppfSheafFiberDegree_map f ι.op (𝟙 _) σ).symm
    _ = d := hι K (𝟙 _)

/-- A Picard section has degree `d` if and only if its restriction along a covering singleton
has degree `d`. -/
theorem mem_relativePicardDegreeFppfSubfunctor_obj_iff_of_cover {U V : Over S} (j : U ⟶ V)
    (hcover : Sieve.generate (Presieve.singleton j) ∈ (Scheme.fppfTopology.over S) V)
    {d : ℤ} (s : (relativePicardFppfSheaf f).obj.obj (op V)) :
    s ∈ (relativePicardDegreeFppfSubfunctor f d).obj (op V) ↔
      (relativePicardFppfSheaf f).obj.map j.op s ∈
        (relativePicardDegreeFppfSubfunctor f d).obj (op U) :=
  (relativePicardDegreeFppfSubfunctor f d).mem_obj_iff_of_covering_singleton
    ((relativePicardFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat))
    (isSheaf_relativePicardDegreeFppfSubfunctor f d) j hcover s

/-- **The degree-`d` component `Picᵈ_{X/S}`** of the relative Picard fppf sheaf, as an fppf sheaf
of sets on schemes over `S`. -/
def relativePicardDegreeFppfSheaf (d : ℤ) : Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  ⟨(relativePicardDegreeFppfSubfunctor f d).toFunctor,
    (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_relativePicardDegreeFppfSubfunctor f d)⟩

/-- The underlying presheaf of `relativePicardDegreeFppfSheaf f d` is the subfunctor
`relativePicardDegreeFppfSubfunctor f d`. -/
@[simp]
theorem relativePicardDegreeFppfSheaf_obj (d : ℤ) :
    (relativePicardDegreeFppfSheaf f d).obj = (relativePicardDegreeFppfSubfunctor f d).toFunctor :=
  (rfl)

/-- The zero section lies in `Pic⁰_{X/S}`. -/
theorem zero_mem_relativePicardDegreeFppfSubfunctor_obj (T : (Over S)ᵒᵖ) :
    (0 : (relativePicardFppfSheaf f).obj.obj T) ∈ (relativePicardDegreeFppfSubfunctor f 0).obj T :=
  fun _ _ _ ξ ↦ relativePicardFppfSheafFiberDegree_zero f ξ

/-- **The components are disjoint** over a nonempty test scheme. -/
theorem eq_of_mem_relativePicardDegreeFppfSubfunctor_obj {d e : ℤ} {T : (Over S)ᵒᵖ}
    [Nonempty T.unop.left] {σ : (relativePicardFppfSheaf f).obj.obj T}
    (hd : σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj T)
    (he : σ ∈ (relativePicardDegreeFppfSubfunctor f e).obj T) : d = e := by
  obtain ⟨x⟩ := ‹Nonempty T.unop.left›
  exact (hd _ (T.unop.left.fromSpecAlgebraicClosure x)).symm.trans (he _ _)

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- **Degrees add**: for a smooth proper geometrically connected family of curves, the sum of a
section of `Picᵈ_{X/S}` and a section of `Picᵉ_{X/S}` lies in `Picᵈ⁺ᵉ_{X/S}`. -/
theorem add_mem_relativePicardDegreeFppfSubfunctor_obj {d e : ℤ} {T : (Over S)ᵒᵖ}
    {σ τ : (relativePicardFppfSheaf f).obj.obj T}
    (hσ : σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj T)
    (hτ : τ ∈ (relativePicardDegreeFppfSubfunctor f e).obj T) :
    σ + τ ∈ (relativePicardDegreeFppfSubfunctor f (d + e)).obj T := fun K _ _ ξ ↦ by
  rw [relativePicardFppfSheafFiberDegree_add, hσ K ξ, hτ K ξ]

/-- Negation sends `Picᵈ_{X/S}` to `Pic⁻ᵈ_{X/S}`. -/
theorem neg_mem_relativePicardDegreeFppfSubfunctor_obj {d : ℤ} {T : (Over S)ᵒᵖ}
    {σ : (relativePicardFppfSheaf f).obj.obj T}
    (hσ : σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj T) :
    -σ ∈ (relativePicardDegreeFppfSubfunctor f (-d)).obj T := fun K _ _ ξ ↦ by
  rw [relativePicardFppfSheafFiberDegree_neg, hσ K ξ]

/-- The difference of a section of `Picᵈ_{X/S}` and a section of `Picᵉ_{X/S}` lies in
`Picᵈ⁻ᵉ_{X/S}`. -/
theorem sub_mem_relativePicardDegreeFppfSubfunctor_obj {d e : ℤ} {T : (Over S)ᵒᵖ}
    {σ τ : (relativePicardFppfSheaf f).obj.obj T}
    (hσ : σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj T)
    (hτ : τ ∈ (relativePicardDegreeFppfSubfunctor f e).obj T) :
    σ - τ ∈ (relativePicardDegreeFppfSubfunctor f (d - e)).obj T := fun K _ _ ξ ↦ by
  rw [relativePicardFppfSheafFiberDegree_sub, hσ K ξ, hτ K ξ]

section Translation

variable (d : ℤ) {e : ℤ} (d' : ℤ) (h : d + e = d')

/-- Translation by a degree-`e` class on a test scheme, with inverse given by subtraction. -/
def relativePicardDegreeTranslateEquiv {T : (Over S)ᵒᵖ}
    (t : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj T) :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj T ≃
      (relativePicardDegreeFppfSubfunctor f d').toFunctor.obj T := by
  refine (Equiv.subRight t.val).symm.subtypeEquiv fun x ↦ ?_
  rw [Equiv.subRight_symm_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← h]
    exact add_mem_relativePicardDegreeFppfSubfunctor_obj f hx t.property
  · have hsub : d' - e = d := sub_eq_of_eq_add h.symm
    have hcancel : x + t.val - t.val = x :=
      add_sub_cancel_right (x : (relativePicardFppfSheaf f).obj.obj T) t.val
    have hmem := sub_mem_relativePicardDegreeFppfSubfunctor_obj f hx t.property
    rw [hsub] at hmem
    -- The element of the forgotten group has the same carrier as the additive cancellation.
    erw [hcancel] at hmem
    exact hmem

/-- The pointwise translation adds the chosen degree class. -/
@[simp↓]
theorem relativePicardDegreeTranslateEquiv_apply_val {T : (Over S)ᵒᵖ}
    (t : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj T)
    (x : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj T) :
    (relativePicardDegreeTranslateEquiv f d d' h t x).val = x.val + t.val :=
  (rfl)

/-- The inverse pointwise translation subtracts the chosen degree class. -/
@[simp↓]
theorem relativePicardDegreeTranslateEquiv_symm_apply_val {T : (Over S)ᵒᵖ}
    (t : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj T)
    (x : (relativePicardDegreeFppfSubfunctor f d').toFunctor.obj T) :
    ((relativePicardDegreeTranslateEquiv f d d' h t).symm x).val = x.val - t.val :=
  (rfl)

/-- Translation by a degree-`e` section `t` over `T`, along a functor `G` to schemes over `S` with
compatible maps `r U : G.obj U ⟶ T`. Both translation isomorphisms below are instances. -/
private def relativePicardDegreeTranslateIsoOfMaps {D : Type*} [Category D] (G : D ⥤ Over S)
    {T : Over S} (r : ∀ U, G.obj U ⟶ T) (hr : ∀ ⦃U V : D⦄ (φ : U ⟶ V), G.map φ ≫ r V = r U)
    (t : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj (op T)) :
    G.op ⋙ (relativePicardDegreeFppfSubfunctor f d).toFunctor ≅
      G.op ⋙ (relativePicardDegreeFppfSubfunctor f d').toFunctor :=
  NatIso.ofComponents (fun U ↦ Equiv.toIso (relativePicardDegreeTranslateEquiv f d d' h
    ((relativePicardDegreeFppfSubfunctor f e).toFunctor.map (r U.unop).op t))) (by
    intro U V φ
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    simp only [types_comp_apply, Equiv.toIso_hom_hom_apply, Subfunctor.toFunctor_map,
      TypeCat.ofHom_apply, Functor.comp_map]
    rw [relativePicardDegreeTranslateEquiv_apply_val, relativePicardDegreeTranslateEquiv_apply_val]
    dsimp only
    rw [← hr φ.unop, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (((relativePicardFppfSheaf f).obj.map (G.map φ.unop).op).hom.map_add x.val _).symm)

/-- Translation by a degree-`e` section `t` over a test scheme `T` identifies the components of
degree `d` and `d + e` over schemes over `T`. The section `t` need not come from the base `S`; over
a finite extension of the base field where a curve has a rational point, it can be the class of a
line bundle. -/
def relativePicardDegreeTranslateOverMapIso {T : Over S}
    (t : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj (op T)) :
    (Over.map T.hom).op ⋙ (relativePicardDegreeFppfSubfunctor f d).toFunctor ≅
      (Over.map T.hom).op ⋙ (relativePicardDegreeFppfSubfunctor f d').toFunctor :=
  relativePicardDegreeTranslateIsoOfMaps f d d' h (Over.map T.hom) (fun U ↦ Over.homMk U.hom)
    (fun _ _ φ ↦ Over.OverMorphism.ext (Over.w φ)) t

/-- Over a scheme `U` over `T`, the forward map adds the restriction to `U` of the translating
section over `T`. -/
@[simp↓]
theorem relativePicardDegreeTranslateOverMapIso_hom_app_val {T : Over S}
    (t : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj (op T)) {U : Over T.left}
    (x : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op ((Over.map T.hom).obj U))) :
    ((relativePicardDegreeTranslateOverMapIso f d d' h t).hom.app (op U) x).val =
      x.val + ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map
        (Over.homMk U.hom : (Over.map T.hom).obj U ⟶ T).op t.val :=
  (rfl)

/-- Over a scheme `U` over `T`, the inverse map subtracts the restriction to `U` of the translating
section over `T`. -/
@[simp↓]
theorem relativePicardDegreeTranslateOverMapIso_inv_app_val {T : Over S}
    (t : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj (op T)) {U : Over T.left}
    (x : (relativePicardDegreeFppfSubfunctor f d').toFunctor.obj (op ((Over.map T.hom).obj U))) :
    ((relativePicardDegreeTranslateOverMapIso f d d' h t).inv.app (op U) x).val =
      x.val - ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map
        (Over.homMk U.hom : (Over.map T.hom).obj U ⟶ T).op t.val :=
  (rfl)

variable (c : (relativePicardDegreeFppfSubfunctor f e).toFunctor.obj (op (Over.mk (𝟙 S))))

/-- Translation by a degree-`e` section identifies the components of degree `d` and `d + e`. -/
def relativePicardDegreeTranslateIso :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor ≅
      (relativePicardDegreeFppfSubfunctor f d').toFunctor :=
  relativePicardDegreeTranslateIsoOfMaps f d d' h (𝟭 _) Over.mkIdTerminal.from
    (fun _ _ _ ↦ Over.mkIdTerminal.hom_ext _ _) c

/-- The forward map adds the restriction of the translating class. -/
@[simp↓]
theorem relativePicardDegreeTranslateIso_hom_app_val {T : (Over S)ᵒᵖ}
    (x : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj T) :
    ((relativePicardDegreeTranslateIso f d d' h c).hom.app T x).val =
      x.val + ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map
        (Over.mkIdTerminal.from T.unop).op c.val :=
  (rfl)

/-- The inverse map subtracts the restriction of the translating class. -/
@[simp↓]
theorem relativePicardDegreeTranslateIso_inv_app_val {T : (Over S)ᵒᵖ}
    (x : (relativePicardDegreeFppfSubfunctor f d').toFunctor.obj T) :
    ((relativePicardDegreeTranslateIso f d d' h c).inv.app T x).val =
      x.val - ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map
        (Over.mkIdTerminal.from T.unop).op c.val :=
  (rfl)

/-- Translation by a line bundle is tensor product with its pullback to the test family. -/
theorem relativePicardDegreeTranslateIso_hom_app_val_ofLineBundleClass
    (a : LineBundleClass X)
    (ha : picardSheafPoints.ofLineBundleClass f (Additive.ofMul a) ∈
      (relativePicardDegreeFppfSubfunctor f e).obj (op (Over.mk (𝟙 S))))
    {T : (Over S)ᵒᵖ} (x : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj T) :
    ((relativePicardDegreeTranslateIso f d d' h ⟨_, ha⟩).hom.app T x).val =
      x.val + (Functor.whiskerRight (relativePicardToFppfSheaf f) (forget AddCommGrpCat)).app T
        (relativePicardAddPresheafMk f T
          (LineBundleClass.pullback (pullback.snd T.unop.hom f) a)) := by
  rw [relativePicardDegreeTranslateIso_hom_app_val]
  congr 1
  exact picardSheafPoints.map_ofLineBundleClass f _ (Additive.ofMul a)

/-- Inverse translation by a line bundle subtracts the class of its pullback to the test family. -/
theorem relativePicardDegreeTranslateIso_inv_app_val_ofLineBundleClass
    (a : LineBundleClass X)
    (ha : picardSheafPoints.ofLineBundleClass f (Additive.ofMul a) ∈
      (relativePicardDegreeFppfSubfunctor f e).obj (op (Over.mk (𝟙 S))))
    {T : (Over S)ᵒᵖ} (x : (relativePicardDegreeFppfSubfunctor f d').toFunctor.obj T) :
    ((relativePicardDegreeTranslateIso f d d' h ⟨_, ha⟩).inv.app T x).val =
      x.val - (Functor.whiskerRight (relativePicardToFppfSheaf f) (forget AddCommGrpCat)).app T
        (relativePicardAddPresheafMk f T
          (LineBundleClass.pullback (pullback.snd T.unop.hom f) a)) := by
  rw [relativePicardDegreeTranslateIso_inv_app_val]
  congr 1
  exact picardSheafPoints.map_ofLineBundleClass f _ (Additive.ofMul a)

end Translation

/-- Integer multiples: `n` times a section of `Picᵈ_{X/S}` lies in `Picⁿᵈ_{X/S}`. -/
theorem zsmul_mem_relativePicardDegreeFppfSubfunctor_obj {d : ℤ} {T : (Over S)ᵒᵖ}
    {σ : (relativePicardFppfSheaf f).obj.obj T}
    (hσ : σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj T) (n : ℤ) :
    n • σ ∈ (relativePicardDegreeFppfSubfunctor f (n * d)).obj T := by
  induction n using Int.induction_on with
  | zero => simpa using zero_mem_relativePicardDegreeFppfSubfunctor_obj f T
  | succ n ih =>
    simpa [add_smul, add_mul] using add_mem_relativePicardDegreeFppfSubfunctor_obj f ih hσ
  | pred n ih =>
    simpa [sub_smul, sub_mul] using sub_mem_relativePicardDegreeFppfSubfunctor_obj f ih hσ

/-- **Divisors of degree `d` give sections of `Picᵈ_{X/S}`.** For a relative effective Cartier
divisor `D` of degree `d` on `X_T`, the class of `𝒪(D)`, the dual of its ideal sheaf, lies in
`Picᵈ_{X/S}(T)`. -/
theorem relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_of_mem {d : ℕ}
    {T : (Over S)ᵒᵖ} {D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T}
    (hD : D ∈ (relativeEffectiveCartierDegreeSubfunctor f d).obj T) :
    (relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T
        (LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
          D.property).isEffectiveCartier.toInvertibleSheaf)⁻¹) ∈
      (relativePicardDegreeFppfSubfunctor f d).obj T :=
  (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff f _).2
    fun _ _ _ ξ ↦ by simpa using relativePicardFiberDegree_abelMap_app_of_mem f ξ hD

/-- The Abel map takes a relative effective divisor of degree `d` to its line-bundle class in
the degree-`d` component of the relative Picard sheaf. -/
def abelMapOfDegreeToPicardDegreeFppf (d : ℕ) :
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor ⋙ uliftFunctor.{u + 1} ⟶
      (relativePicardDegreeFppfSubfunctor f d).toFunctor :=
  Subfunctor.lift
    (Functor.whiskerRight (relativeEffectiveCartierDegreeSubfunctor f d).ι uliftFunctor.{u + 1} ≫
      abelMap f ≫ relativePicardToFppfSheafOfMul f) (by
    rintro T _ ⟨⟨D⟩, rfl⟩
    -- Evaluate the lifted inclusion before applying the fibre degree calculation.
    change (relativePicardToFppfSheafOfMul f).app T
      ((abelMap f).app T (ULift.up D.val)) ∈ _
    rw [abelMap_app_apply, relativePicardToFppfSheafOfMul_app_mk]
    exact relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_of_mem f D.property)

/-- In the full Picard sheaf, the degree-`d` Abel map gives the class of the divisor. -/
-- Evaluate the lifted divisor before simplifying its subtype and functor application.
@[simp↓]
lemma abelMapOfDegreeToPicardDegreeFppf_app_val {d : ℕ} {T : (Over S)ᵒᵖ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
    ((abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up D)).val =
      (relativePicardToFppfSheafOfMul f).app T ((abelMap f).app T (ULift.up D.val)) :=
  (rfl)

/-- **`Picᵈ_{X/S}` has a section over `X`.** Over the test scheme `X ⟶ S`, the diagonal is a
section of `X ×_S X ⟶ X`, and `d` times the class of its graph, a relative effective Cartier
divisor of degree one, lies in `Picᵈ_{X/S}(X)`. -/
theorem relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty (d : ℤ) :
    ((relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk f))).Nonempty := by
  have h := zsmul_mem_relativePicardDegreeFppfSubfunctor_obj f
    (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_of_mem f
      ((graphDivisorDegreeOne f).app (op (Over.mk f)) (𝟙 _)).property) d
  rw [Nat.cast_one, mul_one] at h
  exact ⟨_, h⟩

end Component

section DegreeZero

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- The image in the relative Picard fppf sheaf of a section of the degree-zero Picard presheaf
lies in `Pic⁰_{X/S}`. -/
private lemma relativePicardToFppfSheaf_app_relativePicardDegreeZeroAddPresheafι_app_mem
    {T : (Over S)ᵒᵖ} (c : (relativePicardDegreeZeroAddPresheaf f).obj T) :
    (relativePicardToFppfSheaf f).app T ((relativePicardDegreeZeroAddPresheafι f).app T c) ∈
      (relativePicardDegreeFppfSubfunctor f 0).obj T := by
  obtain ⟨c, rfl⟩ := (relativePicardDegreeZeroAddPresheafAddEquiv f T).surjective c
  obtain ⟨a, ha⟩ :=
    QuotientGroup.mk_surjective ((relativePicardDegreeZeroFunctorι f).app T c.toMul)
  rw [← ofMul_toMul c,
    relativePicardDegreeZeroAddPresheafι_app_addEquiv_ofMul f c.toMul a ha.symm,
    relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff]
  have hc := relativePicardDegreeZeroFunctorι_app_mem f c.toMul
  rw [← ha] at hc
  exact (mem_relativePicardDegreeZeroSubfunctor_obj_iff f).1 hc

/-- The image of the inclusion `relativePicardDegreeZeroFppfSheafι` is a subsheaf: it is
isomorphic to the degree-zero Picard sheaf, as the inclusion is a monomorphism. -/
private lemma isSheaf_range_relativePicardDegreeZeroFppfSheafι :
    Presieve.IsSheaf (Scheme.fppfTopology.over S)
      (Subfunctor.range (Functor.whiskerRight (relativePicardDegreeZeroFppfSheafι f).hom
        (forget AddCommGrpCat))).toFunctor := by
  have : Mono (Functor.whiskerRight (relativePicardDegreeZeroFppfSheafι f).hom
      (forget AddCommGrpCat)) := by
    have : Mono (relativePicardDegreeZeroFppfSheafι f).hom :=
      (sheafToPresheaf _ _).map_mono (relativePicardDegreeZeroFppfSheafι f)
    have := (NatTrans.mono_iff_mono_app _).1 this
    exact NatTrans.mono_of_mono_app _
  exact Presieve.isSheaf_iso _ (asIso (Subfunctor.toRange _))
    ((relativePicardDegreeZeroFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat))

/-- A line bundle whose fppf class belongs to `Pic⁰_{X/S}` gives a section of the degree-zero
Picard presheaf. -/
private lemma exists_relativePicardDegreeZeroAddPresheafι_app_eq
    {T : (Over S)ᵒᵖ} (a : LineBundleClass (pullback T.unop.hom f))
    (ha : (relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a) ∈
      (relativePicardDegreeFppfSubfunctor f 0).obj T) :
    ∃ c, (relativePicardDegreeZeroAddPresheafι f).app T c =
      relativePicardAddPresheafMk f T a := by
  rw [relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff] at ha
  have ha' : (QuotientGroup.mk a : (relativePicardPresheaf f).obj T) ∈
      (relativePicardDegreeZeroSubfunctor f).obj T :=
    (mem_relativePicardDegreeZeroSubfunctor_obj_iff f).2 ha
  exact ⟨relativePicardDegreeZeroAddPresheafAddEquiv f _
    (Additive.ofMul (relativePicardDegreeZeroFunctor.mk f _ ha')),
    relativePicardDegreeZeroAddPresheafι_app_addEquiv_ofMul f _ a
      (relativePicardDegreeZeroFunctorι_app_mk f _ ha')⟩

/-- **The degree-zero Picard sheaf is the component `Pic⁰_{X/S}`.** For a smooth proper
geometrically connected family of curves, the inclusion `relativePicardDegreeZeroFppfSheafι` of
the fppf sheafification of the degree-zero Picard presheaf into the relative Picard fppf sheaf has
image the degree-zero component `relativePicardDegreeFppfSubfunctor f 0`. -/
theorem range_relativePicardDegreeZeroFppfSheafι :
    Subfunctor.range (Functor.whiskerRight (relativePicardDegreeZeroFppfSheafι f).hom
      (forget AddCommGrpCat)) = relativePicardDegreeFppfSubfunctor f 0 := by
  have hF := (relativePicardFppfSheaf f).isSheaf_obj_comp (forget AddCommGrpCat)
  apply le_antisymm
  · -- A section of the image is fppf-locally the image of a degree-zero presheaf section.
    rintro T _ ⟨ρ, rfl⟩
    refine (Subfunctor.isSheaf_iff _ hF).1 (isSheaf_relativePicardDegreeFppfSubfunctor f 0) T _
      ((Scheme.fppfTopology.over S).superset_covering ?_
        (Presheaf.imageSieve_mem _ (relativePicardDegreeZeroToFppfSheaf f) ρ))
    rintro V h ⟨c, hc⟩
    have := relativePicardToFppfSheaf_app_relativePicardDegreeZeroAddPresheafι_app_mem f c
    rw [← relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf, hc,
      NatTrans.naturality_apply] at this
    exact this
  · -- A section of `Pic⁰_{X/S}` is fppf-locally the class of a line bundle of degree zero.
    intro T σ hσ
    refine (Subfunctor.isSheaf_iff _ hF).1 (isSheaf_range_relativePicardDegreeZeroFppfSheafι f) T σ
      ((Scheme.fppfTopology.over S).superset_covering ?_
        (Presheaf.imageSieve_mem _ (relativePicardToFppfSheaf f) σ))
    rintro V h ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ x
    obtain ⟨c, hc⟩ := exists_relativePicardDegreeZeroAddPresheafι_app_eq f a
      (by rw [hx]; exact (relativePicardDegreeFppfSubfunctor f 0).map h.op hσ)
    exact ⟨(relativePicardDegreeZeroToFppfSheaf f).app _ c,
      (relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf f c).trans
        ((congrArg _ hc).trans hx)⟩

/-- The degree-zero Picard sheaf maps bijectively onto `Pic⁰_{X/S}`: the corestriction of the
inclusion `relativePicardDegreeZeroFppfSheafι`, a monomorphism with image `Pic⁰_{X/S}`, is an
isomorphism. -/
instance isIso_lift_relativePicardDegreeZeroFppfSheafι :
    IsIso (Subfunctor.lift (Functor.whiskerRight (relativePicardDegreeZeroFppfSheafι f).hom
      (forget AddCommGrpCat)) (range_relativePicardDegreeZeroFppfSheafι f).le) := by
  have : Mono (relativePicardDegreeZeroFppfSheafι f).hom :=
    (sheafToPresheaf _ _).map_mono (relativePicardDegreeZeroFppfSheafι f)
  -- Up to the equality of subfunctors `range_relativePicardDegreeZeroFppfSheafι`, this is
  -- Mathlib's `Subfunctor.toRange` of a monomorphism.
  have key : ∀ G (h : Subfunctor.range (Functor.whiskerRight
      (relativePicardDegreeZeroFppfSheafι f).hom (forget AddCommGrpCat)) = G),
      IsIso (Subfunctor.lift _ h.le) := by
    rintro _ rfl
    exact inferInstanceAs (IsIso (Subfunctor.toRange _))
  exact key _ (range_relativePicardDegreeZeroFppfSheafι f)

/-- The sections of the degree-zero Picard sheaf `relativePicardDegreeZeroFppfSheaf f` are the
sections of the component `Pic⁰_{X/S}`, through the inclusion
`relativePicardDegreeZeroFppfSheafι`. -/
def relativePicardDegreeZeroFppfSheafIso :
    (relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat ≅
      (relativePicardDegreeFppfSubfunctor f 0).toFunctor :=
  asIso (Subfunctor.lift _ (range_relativePicardDegreeZeroFppfSheafι f).le)

-- The two lemmas below are not `@[simp]`: `simp` rewrites the type of the sections of `Pic⁰_{X/S}`
-- by `Subfunctor.toFunctor_obj` and `Functor.comp_obj`, after which their left-hand sides no
-- longer match.
/-- The isomorphism `relativePicardDegreeZeroFppfSheafIso f` is the inclusion
`relativePicardDegreeZeroFppfSheafι`. -/
lemma relativePicardDegreeZeroFppfSheafIso_hom_app_val {T : (Over S)ᵒᵖ}
    (a : (relativePicardDegreeZeroFppfSheaf f).obj.obj T) :
    ((relativePicardDegreeZeroFppfSheafIso f).hom.app T a).val =
      (relativePicardDegreeZeroFppfSheafι f).hom.app T a :=
  (rfl)

/-- The inclusion `relativePicardDegreeZeroFppfSheafι` sends the section corresponding to `σ`
under `relativePicardDegreeZeroFppfSheafIso f` to `σ`. -/
lemma relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafIso_inv_app
    {T : (Over S)ᵒᵖ} (σ : (relativePicardDegreeFppfSubfunctor f 0).toFunctor.obj T) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app T
        ((relativePicardDegreeZeroFppfSheafIso f).inv.app T σ) = σ.val := by
  rw [← relativePicardDegreeZeroFppfSheafIso_hom_app_val, Iso.inv_hom_id_app_apply]

/-- If the full fppf Picard comparison is bijective at a test scheme, its degree-zero
comparison is bijective at that same test scheme. -/
theorem relativePicardDegreeZeroToFppfSheaf_app_bijective_of_bijective {T : (Over S)ᵒᵖ}
    (hPic : Function.Bijective ((relativePicardToFppfSheaf f).app T)) :
    Function.Bijective ((relativePicardDegreeZeroToFppfSheaf f).app T) := by
  refine ⟨relativePicardDegreeZeroToFppfSheaf_app_injective_of_injective f hPic.1, fun c ↦ ?_⟩
  obtain ⟨b, hb⟩ := hPic.2 ((relativePicardDegreeZeroFppfSheafι f).hom.app T c)
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f T b
  have hm := ((relativePicardDegreeZeroFppfSheafIso f).hom.app T c).property
  rw [relativePicardDegreeZeroFppfSheafIso_hom_app_val, ← hb] at hm
  obtain ⟨a₀, ha₀⟩ := exists_relativePicardDegreeZeroAddPresheafι_app_eq f a hm
  refine ⟨a₀, Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) T ?_⟩
  rw [relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf, ha₀, hb]

/-- If the full relative Picard presheaf is already an fppf sheaf, so is its degree-zero
presheaf. -/
instance isIso_relativePicardDegreeZeroToFppfSheaf [IsIso (relativePicardToFppfSheaf f)] :
    IsIso (relativePicardDegreeZeroToFppfSheaf f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  rw [ConcreteCategory.isIso_iff_bijective]
  exact relativePicardDegreeZeroToFppfSheaf_app_bijective_of_bijective f
    (ConcreteCategory.bijective_of_isIso ((relativePicardToFppfSheaf f).app T))

end DegreeZero

section Isomorphism

variable {A B : Over S}

/-- There is a line-bundle class on the target fibre whose Euler degree and pullback Euler
degree equal the fibre degrees of the given Picard class and its pullback, respectively. -/
theorem exists_relativePicardFppfSheafFiberDegree_pullback_eq_eulerDegree (h : A ⟶ B)
    {T : (Over S)ᵒᵖ} {K : Type u} [Field K] [IsAlgClosed K]
    (ξ : Spec (.of K) ⟶ T.unop.left) (σ : (relativePicardFppfSheaf B.hom).obj.obj T) :
    let g := ξ ≫ T.unop.hom
    letI : (pullback g A.hom).Over (Spec (.of K)) := ⟨pullback.fst g A.hom⟩
    letI : (pullback g B.hom).Over (Spec (.of K)) := ⟨pullback.fst g B.hom⟩
    ∃ a : LineBundleClass (pullback g B.hom),
      relativePicardFppfSheafFiberDegree B.hom ξ σ = LineBundleClass.eulerDegree K a ∧
      relativePicardFppfSheafFiberDegree A.hom ξ
        ((relativePicardFppfSheafPullback h).hom.app T σ) =
        LineBundleClass.eulerDegree K (LineBundleClass.pullback (Over.pullbackLeftMap g h) a) := by
  let g := ξ ≫ T.unop.hom
  let i : Over.mk g ⟶ T.unop := Over.homMk ξ rfl
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed B.hom g
    ((relativePicardFppfSheaf B.hom).obj.map i.op σ)
  have hp : (relativePicardToFppfSheaf A.hom).app (op (Over.mk g))
      (relativePicardAddPresheafMk A.hom _
        (LineBundleClass.pullback (Over.pullbackLeftMap g h) a)) =
      (relativePicardFppfSheaf A.hom).obj.map i.op
        ((relativePicardFppfSheafPullback h).hom.app T σ) := by
    have hcomp := relativePicardFppfSheafPullback_app_mk h (op (Over.mk g)) a
    have hnat := NatTrans.naturality_apply (relativePicardFppfSheafPullback h).hom i.op σ
    rw [ha] at hcomp
    simpa only [unop_op, Over.mk_hom] using hcomp.symm.trans hnat
  refine ⟨a, ?_, ?_⟩
  · rw [relativePicardFppfSheafFiberDegree_eq_of_restrict_eq B.hom ξ _ a ha,
      relativePicardFiberDegree_mk_id_eq_eulerDegree B.hom g]
  · rw [relativePicardFppfSheafFiberDegree_eq_of_restrict_eq A.hom ξ _ _ hp,
      relativePicardFiberDegree_mk_id_eq_eulerDegree A.hom g]

/-- Pullback along an isomorphism over the base preserves the fibre degree of Picard classes. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_pullback_of_isIso (h : A ⟶ B) [IsIso h]
    {T : (Over S)ᵒᵖ} {K : Type u} [Field K] [IsAlgClosed K]
    (ξ : Spec (.of K) ⟶ T.unop.left) (σ : (relativePicardFppfSheaf B.hom).obj.obj T) :
    relativePicardFppfSheafFiberDegree A.hom ξ
      ((relativePicardFppfSheafPullback h).hom.app T σ) =
      relativePicardFppfSheafFiberDegree B.hom ξ σ := by
  let g := ξ ≫ T.unop.hom
  let γ := Over.pullbackLeftMap g h
  have : IsIso h.left := (Over.forget S).map_isIso h
  have : IsIso γ := by
    dsimp only [γ]
    rw [Over.pullbackLeftMap_def]
    infer_instance
  let : (pullback g A.hom).Over (Spec (.of K)) := ⟨pullback.fst g A.hom⟩
  let : (pullback g B.hom).Over (Spec (.of K)) := ⟨pullback.fst g B.hom⟩
  obtain ⟨a, ha, hp⟩ := exists_relativePicardFppfSheafFiberDegree_pullback_eq_eulerDegree h ξ σ
  rw [ha, hp]
  exact LineBundleClass.eulerDegree_pullback_of_isIso (k := K) γ (Over.pullbackLeftMap_fst g h) a

/-- Pullback along an isomorphism over the base preserves membership in a degree component. -/
@[simp↓]
theorem relativePicardFppfSheafPullback_hom_app_mem_relativePicardDegreeFppfSubfunctor_iff
    (h : A ⟶ B) [IsIso h] {d : ℤ} {T : (Over S)ᵒᵖ}
    (σ : (relativePicardFppfSheaf B.hom).obj.obj T) :
    (relativePicardFppfSheafPullback h).hom.app T σ ∈
        (relativePicardDegreeFppfSubfunctor A.hom d).obj T ↔
      σ ∈ (relativePicardDegreeFppfSubfunctor B.hom d).obj T :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun ξ ↦
    iff_of_eq (congrArg (· = d) (relativePicardFppfSheafFiberDegree_pullback_of_isIso h ξ σ))

private theorem isIso_whiskerRight_relativePicardFppfSheafPullback_hom (e : A ≅ B) :
    IsIso (Functor.whiskerRight (relativePicardFppfSheafPullback e.hom).hom
      (forget AddCommGrpCat)) := by
  rw [← relativePicardFppfSheafPullbackIso_hom]
  infer_instance

/-- The isomorphism of relative Picard fppf sheaves induced by a base-preserving isomorphism
restricts to each degree subfunctor. -/
def relativePicardDegreeFppfSubfunctorPullbackIso (e : A ≅ B) (d : ℤ) :
    (relativePicardDegreeFppfSubfunctor B.hom d).toFunctor ≅
      (relativePicardDegreeFppfSubfunctor A.hom d).toFunctor :=
  let p := Functor.whiskerRight (relativePicardFppfSheafPullback e.hom).hom
    (forget AddCommGrpCat)
  letI : IsIso p := isIso_whiskerRight_relativePicardFppfSheafPullback_hom e
  Subfunctor.isoOfRangeEq ((relativePicardDegreeFppfSubfunctor B.hom d).ι ≫ p) (by
    have hp : relativePicardDegreeFppfSubfunctor B.hom d =
        (relativePicardDegreeFppfSubfunctor A.hom d).preimage p := by
      ext T σ
      simp only [Subfunctor.preimage_obj, Set.mem_preimage, p, Functor.whiskerRight_app]
      exact (relativePicardFppfSheafPullback_hom_app_mem_relativePicardDegreeFppfSubfunctor_iff
        e.hom (d := d) σ).symm
    rw [Subfunctor.range_comp, Subfunctor.range_ι, hp, Subfunctor.preimage_image_of_epi])

/-- The forward degree-component isomorphism intertwines the inclusions with Picard pullback. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeFppfSubfunctorPullbackIso_hom_ι (e : A ≅ B) (d : ℤ) :
    (relativePicardDegreeFppfSubfunctorPullbackIso e d).hom ≫
        (relativePicardDegreeFppfSubfunctor A.hom d).ι =
      (relativePicardDegreeFppfSubfunctor B.hom d).ι ≫
        Functor.whiskerRight (relativePicardFppfSheafPullback e.hom).hom
          (forget AddCommGrpCat) := by
  have := isIso_whiskerRight_relativePicardFppfSheafPullback_hom e
  exact Subfunctor.isoOfRangeEq_hom_ι _ _

/-- The inverse degree-component isomorphism intertwines the inclusions with inverse pullback. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeFppfSubfunctorPullbackIso_inv_ι (e : A ≅ B) (d : ℤ) :
    (relativePicardDegreeFppfSubfunctorPullbackIso e d).inv ≫
        (relativePicardDegreeFppfSubfunctor B.hom d).ι =
      (relativePicardDegreeFppfSubfunctor A.hom d).ι ≫
        Functor.whiskerRight (relativePicardFppfSheafPullback e.inv).hom
          (forget AddCommGrpCat) := by
  rw [Iso.inv_comp_eq, relativePicardDegreeFppfSubfunctorPullbackIso_hom_ι_assoc]
  simp [← relativePicardFppfSheafPullbackIso_hom,
    ← relativePicardFppfSheafPullbackIso_inv, ← Functor.whiskerRight_comp]

/-- The forward map on a degree component pulls back its underlying Picard class. -/
@[simp↓]
theorem relativePicardDegreeFppfSubfunctorPullbackIso_hom_app_val (e : A ≅ B) (d : ℤ)
    {T : (Over S)ᵒᵖ} (σ : (relativePicardDegreeFppfSubfunctor B.hom d).toFunctor.obj T) :
    ((relativePicardDegreeFppfSubfunctorPullbackIso e d).hom.app T σ).val =
      (relativePicardFppfSheafPullback e.hom).hom.app T σ.val := by
  have h := congr_app (relativePicardDegreeFppfSubfunctorPullbackIso_hom_ι e d) T
  exact ConcreteCategory.congr_hom h σ

/-- The inverse map on a degree component pulls back along the inverse isomorphism. -/
@[simp↓]
theorem relativePicardDegreeFppfSubfunctorPullbackIso_inv_app_val (e : A ≅ B) (d : ℤ)
    {T : (Over S)ᵒᵖ} (σ : (relativePicardDegreeFppfSubfunctor A.hom d).toFunctor.obj T) :
    ((relativePicardDegreeFppfSubfunctorPullbackIso e d).inv.app T σ).val =
      (relativePicardFppfSheafPullback e.inv).hom.app T σ.val := by
  have h := congr_app (relativePicardDegreeFppfSubfunctorPullbackIso_inv_ι e d) T
  exact ConcreteCategory.congr_hom h σ

end Isomorphism

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

/-- **Base change preserves the fibre degree.** The fibre degree at a geometric point of a
section of the relative Picard fppf sheaf of `X' = S' ×_S X ⟶ S'` is the fibre degree of its
image under `relativePicardFppfSheafBaseChangeIso` for any `g : S' ⟶ S`. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_baseChangeIso_hom_app {K : Type u} [Field K]
    [IsAlgClosed K] {T : (Over S')ᵒᵖ} (ξ : Spec (.of K) ⟶ T.unop.left)
    (σ : (relativePicardFppfSheaf (pullback.fst g f)).obj.obj T) :
    relativePicardFppfSheafFiberDegree f (T := (Over.map g).op.obj T) ξ
        ((relativePicardFppfSheafBaseChangeIso f g).hom.hom.app T σ) =
      relativePicardFppfSheafFiberDegree (pullback.fst g f) ξ σ := by
  let ι : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop := Over.homMk ξ
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed (pullback.fst g f)
    (ξ ≫ T.unop.hom) ((relativePicardFppfSheaf (pullback.fst g f)).obj.map ι.op σ)
  rw [relativePicardFppfSheafFiberDegree_eq_of_restrict_eq (pullback.fst g f) ξ σ a ha]
  -- The comparison commutes with restriction to the geometric point, where it pulls back `a`.
  refine (relativePicardFppfSheafFiberDegree_eq_of_map_eq f (T := (Over.map g).op.obj T) ξ
    ((relativePicardFppfSheafBaseChangeIso f g).hom.hom.app T σ) ((Over.map g).map ι) (𝟙 _)
    (by simp [ι])
    (LineBundleClass.pullback (pullbackRightPullbackFstIso g f (ξ ≫ T.unop.hom)).inv a)
    ?_).trans ?_
  · exact (relativePicardFppfSheafBaseChangeIso_hom_app_toFppfSheaf_mk f g
      (T := op (Over.mk (ξ ≫ T.unop.hom))) a).symm.trans ((congrArg _ ha).trans
        (NatTrans.naturality_apply (relativePicardFppfSheafBaseChangeIso f g).hom.hom ι.op σ))
  exact (congrArg (relativePicardFiberDegree f (T := (Over.map g).op.obj (op (Over.mk _))) (𝟙 _))
    (relativePicardPresheafBaseChangeIso_hom_app_mk f g _ a)).symm.trans
      (relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app f g
        (T := op (Over.mk (ξ ≫ T.unop.hom))) (𝟙 _) (QuotientGroup.mk a))

/-- **Base change of the degree components.** Under the base-change comparison
`relativePicardFppfSheafBaseChangeIso`, a section of the relative Picard fppf sheaf of
`X' = S' ×_S X ⟶ S'` lies in `Picᵈ_{X'/S'}` exactly when its image lies in `Picᵈ_{X/S}`: the
component `Picᵈ_{X/S}` restricted to schemes over `S'` is `Picᵈ_{X'/S'}`. -/
theorem relativePicardFppfSheafBaseChangeIso_hom_app_mem_relativePicardDegreeFppfSubfunctor_iff
    {d : ℤ} {T : (Over S')ᵒᵖ} (σ : (relativePicardFppfSheaf (pullback.fst g f)).obj.obj T) :
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app T σ ∈
        (relativePicardDegreeFppfSubfunctor f d).obj ((Over.map g).op.obj T) ↔
      σ ∈ (relativePicardDegreeFppfSubfunctor (pullback.fst g f) d).obj T :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun ξ ↦
    iff_of_eq (congrArg (· = d)
      (relativePicardFppfSheafFiberDegree_baseChangeIso_hom_app f g (T := T) ξ σ))

/-- The base change comparison restricts to degree `d` on all test schemes. -/
def relativePicardDegreeFppfSubfunctorBaseChangeIso (d : ℤ) :
    (relativePicardDegreeFppfSubfunctor (pullback.fst g f) d).toFunctor ≅
      (Over.map g).op ⋙ (relativePicardDegreeFppfSubfunctor f d).toFunctor :=
  NatIso.ofComponents (fun T ↦ Equiv.toIso
    (((relativePicardFppfSheafTypeBaseChangeIso f g).app T).toEquiv.subtypeEquiv fun σ ↦ by
      rw [Iso.toEquiv_fun, Iso.app_hom, relativePicardFppfSheafTypeBaseChangeIso_hom_app]
      exact (relativePicardFppfSheafBaseChangeIso_hom_app_mem_relativePicardDegreeFppfSubfunctor_iff
        f g (d := d) σ).symm)) (by
    intro T T' φ
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact NatTrans.naturality_apply (relativePicardFppfSheafTypeBaseChangeIso f g).hom φ σ.val)

/-- The forward comparison takes the underlying class to its ambient base change image. -/
@[simp↓]
theorem relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_app_val
    (d : ℤ)
    {T : (Over S')ᵒᵖ}
    (σ : (relativePicardDegreeFppfSubfunctor (pullback.fst g f) d).toFunctor.obj T) :
    ((relativePicardDegreeFppfSubfunctorBaseChangeIso f g d).hom.app T σ).val =
      (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app T σ.val :=
  relativePicardFppfSheafTypeBaseChangeIso_hom_app f g σ.val

/-- The inverse comparison takes the underlying class to its ambient inverse image. -/
@[simp↓]
theorem relativePicardDegreeFppfSubfunctorBaseChangeIso_inv_app_val
    (d : ℤ)
    {T : (Over S')ᵒᵖ}
    (σ : (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj ((Over.map g).op.obj T)) :
    ((relativePicardDegreeFppfSubfunctorBaseChangeIso f g d).inv.app T σ).val =
      (relativePicardFppfSheafBaseChangeIso f g).inv.hom.app T σ.val :=
  relativePicardFppfSheafTypeBaseChangeIso_inv_app f g σ.val

/-- The forward degree comparison intertwines inclusion into the full Picard sheaf. -/
@[reassoc]
theorem relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_comp_ι (d : ℤ) :
    (relativePicardDegreeFppfSubfunctorBaseChangeIso f g d).hom ≫
        Functor.whiskerLeft (Over.map g).op (relativePicardDegreeFppfSubfunctor f d).ι =
      (relativePicardDegreeFppfSubfunctor (pullback.fst g f) d).ι ≫
        (relativePicardFppfSheafTypeBaseChangeIso f g).hom := by
  ext T σ
  rfl

/-- The inverse degree comparison intertwines inclusion into the full Picard sheaf. -/
@[reassoc]
theorem relativePicardDegreeFppfSubfunctorBaseChangeIso_inv_comp_ι (d : ℤ) :
    (relativePicardDegreeFppfSubfunctorBaseChangeIso f g d).inv ≫
        (relativePicardDegreeFppfSubfunctor (pullback.fst g f) d).ι =
      Functor.whiskerLeft (Over.map g).op (relativePicardDegreeFppfSubfunctor f d).ι ≫
        (relativePicardFppfSheafTypeBaseChangeIso f g).inv := by
  rw [Iso.inv_comp_eq, relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_comp_ι_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- For a fixed test scheme `T`, uniqueness in a degree component on its pullback along an
fppf covering morphism implies uniqueness on `T`. -/
theorem subsingleton_relativePicardDegreeFppfSubfunctor_obj_of_fppf_cover
    [Flat g] [Surjective g] [LocallyOfFinitePresentation g] (d : ℤ)
    (T : Over S)
    (H : Subsingleton ((relativePicardDegreeFppfSubfunctor (pullback.fst g f) d).toFunctor.obj
      (op ((Over.pullback g).obj T)))) :
    Subsingleton ((relativePicardDegreeFppfSubfunctor f d).toFunctor.obj (op T)) := by
  let F := relativePicardDegreeFppfSheaf f d
  let U := (Over.pullback g).obj T
  let Q := ((relativePicardDegreeFppfSubfunctorBaseChangeIso f g d).app (op U)).toEquiv
  have hU := Q.subsingleton_congr.mp H
  have hsep := Presieve.isSeparatedFor_singleton.mp
    (g.isSheafFor_singleton_counit F T).isSeparatedFor
  rw [relativePicardDegreeFppfSheaf_obj f d] at hsep
  exact ⟨fun a b ↦ hsep (hU.elim _ _)⟩

end BaseChange

section FieldPoint

variable {L : Type u} [Field L] (g : Spec (.of L) ⟶ S) [CompactSpace ↥(pullback g f)]
  [QuasiSeparatedSpace ↥(pullback g f)]

/-- **`Picᵈ_{X/S}` at a field-valued point.** For a point `g : Spec L ⟶ S` whose fibre
`X_L = Spec L ×_S X` is quasi-compact and quasi-separated, the class of a line bundle on `X_L`
lies in `Picᵈ_{X/S}` at `g` exactly when its Euler-characteristic degree
`LineBundleClass.eulerDegree` over `L` is `d`; on a proper curve this is its usual degree.
Extending the ground field to a geometric point does not change this degree, and the field `L`
need not be perfect or algebraically closed. -/
theorem relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
    {d : ℤ} (a : LineBundleClass (pullback g f)) :
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f _ a) ∈
        (relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk g)) ↔
      letI : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
      LineBundleClass.eulerDegree L a = d := by
  rw [relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff]
  exact forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq f g a

open scoped PullbackFirstProjection FieldValuedPullback in
/-- **The degree of the section attached to a line bundle.** For a quasi-compact quasi-separated
scheme `X` over a field `k`, the section `ofLineBundleClass` of `Pic_{X/k}` attached to a
line-bundle class `a` on `X` lies in `Picᵈ_{X/k}(k)` exactly when the Euler-characteristic degree
`a.eulerDegree k` is `d`; on a proper curve over `k` this is the usual degree of `a`. -/
theorem picardSheafPoints.ofLineBundleClass_mem_relativePicardDegreeFppfSubfunctor_iff
    {k : Type u} [Field k] [X.Over (Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [QuasiSeparated (X ↘ Spec (.of k))] {d : ℤ} (a : LineBundleClass X) :
    picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k)) (Additive.ofMul a) ∈
        (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) d).obj (op (Over.mk (𝟙 _))) ↔
      a.eulerDegree k = d := by
  -- The fibre `Spec k ×_k X` is quasi-compact, as a base change of `X`.
  have : CompactSpace ↥(pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))) :=
    (quasiCompact_iff_compactSpace (pullback.fst _ _)).mp inferInstance
  rw [picardSheafPoints.ofLineBundleClass_apply, toMul_ofMul]
  -- `ofLineBundleClass` lands in `picardSheafPoints`, which is the sheaf's value at `𝟙 Spec k`.
  exact (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
    _ _ _).trans (by rw [LineBundleClass.eulerDegree_pullback_of_isIso _
      (pullback.condition.symm.trans (Category.comp_id _))])

/-- At any geometric point over a field, the fibre degree of an ordinary line-bundle
class equals its Euler degree over the ground field. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_ofLineBundleClass
    {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω] [X.Over (Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [QuasiSeparated (X ↘ Spec (.of k))]
    (ξ : Spec (.of Ω) ⟶ Spec (.of k)) (a : LineBundleClass X) :
    relativePicardFppfSheafFiberDegree (X ↘ Spec (.of k)) (T := op (Over.mk (𝟙 _))) ξ
        (picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k)) (Additive.ofMul a)) =
      a.eulerDegree k :=
  (mem_relativePicardDegreeFppfSubfunctor_obj_iff _ _).1
    ((picardSheafPoints.ofLineBundleClass_mem_relativePicardDegreeFppfSubfunctor_iff a).2 rfl)
    Ω ξ

end FieldPoint

end

end TauCeti.AlgebraicGeometry
