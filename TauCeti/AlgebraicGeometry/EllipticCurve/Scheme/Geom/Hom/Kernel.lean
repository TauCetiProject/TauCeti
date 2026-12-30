/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# The kernel of a homomorphism of elliptic curves as a closed subscheme

Let `f : E ⟶ E'` be a homomorphism of elliptic curves over a scheme `S`. Its kernel is the fibre of
`f` over the zero section of `E'`, which is a closed subscheme of `E`. This file records its ideal
sheaf `EllipticCurveGeom.kernelIdeal f`, so that kernels can be compared with the closed subgroup
schemes of `E` used for level structures and quotients, which are given by ideal sheaves.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.kernelIdeal f`: the ideal sheaf on `E` of the kernel
  of `f`, the inverse image along `f` of the ideal sheaf of the zero section.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_subschemeι_kernelIdeal`: the closed
  subscheme of `kernelIdeal f` is the fibre of `f` over the zero section, and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.kernelIdeal_eq_of_isPullback`: it is the only one.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.ker_kernel_ι_left`: it is the ideal sheaf of the
  kernel of `f` in the category of group schemes over `S`. For multiplication by `n` it is the ideal
  sheaf of `E[n]` (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.kernelIdeal_intCast`).
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_grpObj_isMonHom_kernelIdeal`: the kernel is a
  subgroup scheme.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.kernelIdeal_le_ker_left_iff`: a section of `E` lies
  on the kernel exactly when `f` sends it to zero.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.kernelIdeal_comp`: the kernel of `f ≫ g` is the
  inverse image along `f` of the kernel of `g`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.comap_kernelIdeal`: the kernel commutes with base
  change.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.finrank_subschemeι_kernelIdeal`: when `f` is
  finite and flat, for instance an isogeny, the kernel has rank over `S` equal to the degree of
  `f`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E E' E'' : EllipticCurveGeom S}

/-- **The ideal sheaf of the kernel** of a homomorphism `f : E ⟶ E'` of elliptic curves: the inverse
image along `f` of the ideal sheaf of the zero section of `E'`. Its closed subscheme is the fibre of
`f` over the zero section (`isPullback_subschemeι_kernelIdeal`). -/
noncomputable def kernelIdeal (f : E.toCommGrp ⟶ E'.toCommGrp) : E.carrier.IdealSheafData :=
  E'.zero.ker.comap f.hom.hom.hom.left

/-- The kernel is the inverse image of the zero section of the target. -/
theorem kernelIdeal_def (f : E.toCommGrp ⟶ E'.toCommGrp) :
    kernelIdeal f = E'.zero.ker.comap f.hom.hom.hom.left :=
  (rfl)

/-- The ideal sheaf of a closed subscheme which is the fibre of `f` over the zero section is
`kernelIdeal f`. -/
theorem kernelIdeal_eq_of_isPullback (f : E.toCommGrp ⟶ E'.toCommGrp)
    {I : E.carrier.IdealSheafData} {p : I.subscheme ⟶ S}
    (h : IsPullback I.subschemeι p f.hom.hom.hom.left E'.zero) : kernelIdeal f = I := by
  rw [kernelIdeal_def, ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ h,
    Scheme.IdealSheafData.ker_subschemeι]

/-- A morphism `x : T ⟶ E` factors through the kernel of `f` exactly when `f` carries it to the
zero section. -/
theorem kernelIdeal_le_ker_iff (f : E.toCommGrp ⟶ E'.toCommGrp) {T : Scheme.{u}}
    (x : T ⟶ E.carrier) :
    kernelIdeal f ≤ x.ker ↔ x ≫ f.hom.hom.hom.left = x ≫ E.structureMap ≫ E'.zero := by
  rw [kernelIdeal_def, Scheme.IdealSheafData.le_ker_iff_comap_eq_bot,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.le_ker_iff_comap_eq_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := IsClosedImmersion.lift_fac E'.zero _ h
    have hs := congrArg (· ≫ E'.structureMap) hx
    simp only [Category.assoc, E'.zero_comp, hom_hom_hom_left_comp_structureMap,
      Category.comp_id] at hs
    rw [← hx, hs, Category.assoc]
  · rw [h, ← Category.assoc]
    exact Scheme.Hom.le_ker_comp _ _

/-- **The closed subscheme of `kernelIdeal f` is the kernel of `f`**: with its structure morphism to
the base, it is the fibre of `f` over the zero section of the target. -/
theorem isPullback_subschemeι_kernelIdeal (f : E.toCommGrp ⟶ E'.toCommGrp) :
    IsPullback (kernelIdeal f).subschemeι ((kernelIdeal f).subschemeι ≫ E.structureMap)
      f.hom.hom.hom.left E'.zero :=
  isPullback_of_isClosedImmersion _ _ _ _
    (by rw [Category.assoc, ← kernelIdeal_le_ker_iff, Scheme.IdealSheafData.ker_subschemeι])
    (by rw [Scheme.IdealSheafData.ker_subschemeι, kernelIdeal_def])

/-- **`kernelIdeal f` is the ideal sheaf of the group scheme kernel** of `f`, as a closed subscheme
of `E`. -/
@[simp]
theorem ker_kernel_ι_left (f : E.toCommGrp ⟶ E'.toCommGrp) :
    (kernel.ι ((CommGrp.forget₂Grp (Over S)).map f)).hom.hom.left.ker = kernelIdeal f := by
  have h : IsPullback (kernel.ι ((CommGrp.forget₂Grp (Over S)).map f)).hom.hom.left
      (kernel ((CommGrp.forget₂Grp (Over S)).map f)).X.hom f.hom.hom.hom.left E'.zero := by
    rw [← one_left]
    -- `CommGrp.forget₂Grp` keeps the underlying morphism of schemes, by definition
    exact GroupScheme.isPullback_kernel_left _
  exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ h

/-- The kernel of multiplication by `n` is the `n`-torsion `E[n]`, as a closed subscheme of `E`. -/
@[simp]
theorem kernelIdeal_intCast (n : ℤ) :
    kernelIdeal (n : End E.toCommGrp).asHom = (E.torsionι n).left.ker := by
  rw [kernelIdeal_def, intCast_hom_hom_hom, ker_torsionι_left]

/-- A point of `E` with values in `Z` lies on the kernel of `f` exactly when it is killed by the
homomorphism of groups of points with values in `Z` induced by `f`. -/
theorem kernelIdeal_le_ker_left_iff (f : E.toCommGrp ⟶ E'.toCommGrp) {Z : Over S}
    (x : Z ⟶ Over.mk E.structureMap) :
    kernelIdeal f ≤ x.left.ker ↔ x ≫ f.hom.hom.hom = 1 := by
  have hx : x.left ≫ E.structureMap = Z.hom := Over.w x
  rw [kernelIdeal_le_ker_iff, Over.OverMorphism.ext_iff, Over.comp_left, hom_one_left,
    reassoc_of% hx]

/-- The kernel of a homomorphism of elliptic curves is a subgroup scheme. -/
theorem exists_grpObj_isMonHom_kernelIdeal (f : E.toCommGrp ⟶ E'.toCommGrp) :
    ∃ _ : GrpObj (Over.mk ((kernelIdeal f).subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk (kernelIdeal f).subschemeι :
        Over.mk ((kernelIdeal f).subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap) := by
  -- the zero section of `E'` is a subgroup scheme, and the kernel is its inverse image under `f`
  have h0 := (isOfExactOrder_iff_of_multiplesDivisor_eq (D := E'.zero.ker) (by simp)).mp
    (isOfExactOrder_one_iff.mpr rfl)
  exact GroupScheme.exists_grpObj_isMonHom_comap (f := 𝟙 S) (G := Over.mk E'.structureMap)
    (G' := Over.mk E.structureMap) (g := f.hom.hom.hom.left)
    (by rw [Category.comp_id, Over.w f.hom.hom.hom])
    (by simpa only [Over.comp_left, Over.tensorHom_left] using
      congrArg Over.Hom.left (IsMonHom.mul_hom f.hom.hom.hom)) E'.zero.ker h0

/-- The kernel of the identity is the zero section. -/
@[simp]
theorem kernelIdeal_id : kernelIdeal (𝟙 E.toCommGrp) = E.zero.ker := by
  simp [kernelIdeal_def]

/-- The kernel of a composite `f ≫ g` is the inverse image along `f` of the kernel of `g`. -/
theorem kernelIdeal_comp (f : E.toCommGrp ⟶ E'.toCommGrp) (g : E'.toCommGrp ⟶ E''.toCommGrp) :
    kernelIdeal (f ≫ g) = (kernelIdeal g).comap f.hom.hom.hom.left := by
  simp [kernelIdeal_def]

/-- Composing with a homomorphism whose underlying morphism is a monomorphism, for instance with an
isomorphism, does not change the kernel. -/
@[simp]
theorem kernelIdeal_comp_of_mono (f : E.toCommGrp ⟶ E'.toCommGrp) (g : E'.toCommGrp ⟶ E''.toCommGrp)
    [Mono g.hom.hom.hom.left] : kernelIdeal (f ≫ g) = kernelIdeal f := by
  have h : IsPullback E'.zero (𝟙 S) g.hom.hom.hom.left E''.zero := by
    simpa using IsPullback.of_id_snd_comp_mono E'.zero g.hom.hom.hom.left
  rw [kernelIdeal_comp, kernelIdeal_def g, ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ h,
    kernelIdeal_def]

/-- **The kernel commutes with base change.** Let `E₁` and `E₁'` be base changes of `E` and `E'`
along `t : T ⟶ S`, through `g` and `g'`, and let `f₁ : E₁ ⟶ E₁'` be compatible with `f : E ⟶ E'`.
Then the kernel of `f₁` is the inverse image of the kernel of `f`. -/
theorem comap_kernelIdeal {T : Scheme.{u}} {t : T ⟶ S} {E₁ E₁' : EllipticCurveGeom T}
    {g : E₁.carrier ⟶ E.carrier} {g' : E₁'.carrier ⟶ E'.carrier}
    (hg' : IsPullback g' E₁'.structureMap E'.structureMap t) (h0' : E₁'.zero ≫ g' = t ≫ E'.zero)
    (f : E.toCommGrp ⟶ E'.toCommGrp) (f₁ : E₁.toCommGrp ⟶ E₁'.toCommGrp)
    (w : f₁.hom.hom.hom.left ≫ g' = g ≫ f.hom.hom.hom.left) :
    (kernelIdeal f).comap g = kernelIdeal f₁ := by
  rw [kernelIdeal_def, kernelIdeal_def, ← Scheme.IdealSheafData.comap_comp, ← w,
    Scheme.IdealSheafData.comap_comp,
    ← hg'.ker_eq_comap_of_comp_eq_id E'.zero_comp E₁'.zero_comp h0']

variable (f : E.toCommGrp ⟶ E'.toCommGrp)

/-- The kernel of a finite homomorphism, for instance of an isogeny, is finite over the base. -/
instance isFinite_subschemeι_kernelIdeal [IsFinite f.hom.hom.hom.left] :
    IsFinite ((kernelIdeal f).subschemeι ≫ E.structureMap) :=
  MorphismProperty.of_isPullback (isPullback_subschemeι_kernelIdeal f) inferInstance

/-- The kernel of a flat homomorphism, for instance of an isogeny, is flat over the base. -/
instance flat_subschemeι_kernelIdeal [Flat f.hom.hom.hom.left] :
    Flat ((kernelIdeal f).subschemeι ≫ E.structureMap) :=
  MorphismProperty.of_isPullback (isPullback_subschemeι_kernelIdeal f) inferInstance

/-- The kernel of a homomorphism of elliptic curves is locally of finite presentation over the
base. -/
instance locallyOfFinitePresentation_subschemeι_kernelIdeal :
    LocallyOfFinitePresentation ((kernelIdeal f).subschemeι ≫ E.structureMap) :=
  MorphismProperty.of_isPullback (isPullback_subschemeι_kernelIdeal f) inferInstance

/-- **The rank of the kernel of a finite flat homomorphism, for instance of an isogeny, is its
degree.** -/
@[simp]
theorem finrank_subschemeι_kernelIdeal [IsFinite f.hom.hom.hom.left] [Flat f.hom.hom.hom.left]
    (s : S) :
    ((kernelIdeal f).subschemeι ≫ E.structureMap).finrank s = GroupScheme.degree f.hom s := by
  rw [GroupScheme.degree_eq_finrank]
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_subschemeι_kernelIdeal f) s

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
