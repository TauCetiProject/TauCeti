/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.WittVector
public import TauCeti.RingTheory.Filtration.Demazure.Functor
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.WittVector.Units

/-!
# The Demazure functor of a Witt vector module

Let `p` be a prime, `R` a commutative ring and `Q` a module over the Witt vectors `W(R)`, for
instance the cokernel of an isogeny of finite projective `W(R)`-modules. For a perfect `R`-algebra
`S` of characteristic `p`, the element `p` is a nonzerodivisor of `W(S)`, so
`W(S) ⊗ (p) → W(S)` is injective although `W(S)` need not be flat over `W(R)`. Demazure filtrations
of type `μ` therefore base change along maps of perfect `R`-algebras, and
`S ↦ {Demazure filtrations of type μ on W(S) ⊗ Q for the ideal (p)}` is a functor `Dem_μ(Q)`
(`TauCeti.AffineGrassmannian.wittDemazureFunctor`). Its points over `S` are the chains
`W(S) ⊗ Q = N 0 ⊇ N 1 ⊇ ⋯ ⊇ 0` with `p N i ⊆ N (i + 1)` whose graded pieces are finite locally free
over `W(S) ⧸ p = S` of ranks the column lengths of `μ`. For `Q` the cokernel of an isogeny of type
at most `μ`, these are the points of the Demazure resolution of Bhatt and Scholze over `Q`.

The quotient `(W(S) ⊗ Q) ⧸ N 1` is a quotient of `S ⊗ Q`, finite locally free over `S` of rank the
first column length `c = #{j | 0 < μ j}`. Here `W(R)` acts on `S` through `W(R) → R`, so `S ⊗ Q` is
the base change to `S` of `Q ⧸ p Q`. Sending `N` to this quotient is a natural map from `Dem_μ(Q)`
to the Grassmannian functor `S ↦ G(c, S ⊗ Q; S)` on perfect `R`-algebras
(`TauCeti.AffineGrassmannian.wittDemazureToGrassmannian`). Its fibre over a point `x` of the
Grassmannian of `Q ⧸ p Q` is the functor `Dem_{μ - 1}(Q')` of the kernel `Q'` of `Q → (Q ⧸ p Q) ⧸ x`
(`TauCeti.AffineGrassmannian.wittDemazureFiberIso`), where `μ - 1` is `μ` with its first column
removed.

## Main definitions

* `TauCeti.AffineGrassmannian.perfectWittVector p R`: the functor `S ↦ W(S)` from perfect
  `R`-algebras to the `W(R)`-algebras along which Demazure filtrations base change.
* `TauCeti.AffineGrassmannian.wittDemazureFunctor p μ Q`: the functor `Dem_μ(Q)` on perfect
  `R`-algebras of characteristic `p`.
* `TauCeti.AffineGrassmannian.wittDemazureToGrassmannian p μ Q`: the first step, as a natural map to
  the Grassmannian functor of `Q`.
* `TauCeti.AffineGrassmannian.wittDemazureFiberIso x`: the fibre over `x`.

## Main results

* `CommAlgCat.injectiveLTensorSubtype_wittVector`: `W(S) ⊗ (p) → W(S)` is injective for `S` reduced
  with `p = 0`.
* `TauCeti.AffineGrassmannian.toSubmodule_wittDemazureToGrassmannian_app`: the kernel of the first
  step is the `S`-span of the image of `N 1` under `W(S) ⊗ Q → S ⊗ Q`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open CategoryTheory Finset Module TensorProduct
open scoped Module.Grassmannian

universe w v u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

local notation "𝕎" => WittVector p

/-- For a reduced `R`-algebra `S` in which `p = 0`, the map `W(S) ⊗ (p) → W(S) ⊗ W(R)` over `W(R)`
is injective, since `p` is a nonzerodivisor of `W(S)`. -/
theorem CommAlgCat.injectiveLTensorSubtype_wittVector {S : CommAlgCat.{w} R} [IsReduced S]
    (hS : (p : S) = 0) :
    (Ideal.span {(p : 𝕎 R)}).injectiveLTensorSubtype ((CommAlgCat.wittVector p R).obj S) := by
  rw [Ideal.injectiveLTensorSubtype_iff, LinearMap.lTensor_inj_iff_rTensor_inj]
  refine IsSMulRegular.span_singleton_subtype_rTensor_injective ?_
  have hp := WittVector.p_mem_nonZeroDivisors_of_isReduced hS
  refine .of_right_eq_zero_of_smul fun x hx ↦ ?_
  rw [Algebra.smul_def, map_natCast] at hx
  exact (mem_nonZeroDivisors_iff.1 hp).1 x hx

namespace TauCeti.AffineGrassmannian

variable (p R) in
/-- The functor `S ↦ W(S)` from perfect `R`-algebras of characteristic `p` to the `W(R)`-algebras
along which Demazure filtrations for the ideal `(p)` base change. -/
noncomputable abbrev perfectWittVector :
    (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory ⥤
      (Ideal.injectiveLTensorSubtype.{w} (Ideal.span {(p : 𝕎 R)})).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.wittVector p R)
    fun S ↦
      have : IsReduced S.obj := S.property.isReduced
      CommAlgCat.injectiveLTensorSubtype_wittVector (S := S.obj)
        (CommAlgCat.isPerfectFpAlgebra_iff.1 S.property).2

variable {ι : Type*} [Fintype ι]

variable (p) in
/-- **The Demazure functor of a Witt vector module** `Dem_μ(Q)`: a perfect `R`-algebra `S` of
characteristic `p` goes to the Demazure filtrations of type `μ` on `W(S) ⊗[W(R)] Q` for the ideal
`(p)`, and a map of `R`-algebras to base change of filtrations. -/
noncomputable abbrev wittDemazureFunctor (μ : ι → ℕ) (Q : Type v) [AddCommGroup Q]
    [Module (𝕎 R) Q] :
    (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory ⥤ Type (max v w) :=
  perfectWittVector p R ⋙ Ideal.DemazureFiltration.functor (Ideal.span {(p : 𝕎 R)}) μ Q

variable (p) in
/-- **The first step of a Demazure filtration of a Witt vector module**, as a natural map from
`Dem_μ(Q)` to the functor `S ↦ G(#{j | 0 < μ j}, S ⊗[W(R)] Q; S)`, where `W(R)` acts on `S` through
`W(R) → R`. -/
noncomputable def wittDemazureToGrassmannian (μ : ι → ℕ) (Q : Type v) [AddCommGroup Q]
    [Module (𝕎 R) Q] :
    wittDemazureFunctor.{w} p μ Q ⟶ (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).ι ⋙
      CommAlgCat.restrictScalars WittVector.constantCoeff ⋙
        Grassmannian.functor (R := 𝕎 R) (M := Q) #{j | 0 < μ j} :=
  Functor.whiskerLeft (perfectWittVector p R)
      (Ideal.DemazureFiltration.functorToGrassmannian (Ideal.span {(p : 𝕎 R)}) μ Q) ≫
    Functor.whiskerRight (CommAlgCat.wittVectorReductionIso p R).hom
      (Grassmannian.functor (R := 𝕎 R) (M := Q) #{j | 0 < μ j})

variable {μ : ι → ℕ} {Q : Type v} [AddCommGroup Q] [Module (WittVector p R) Q]

/-- The first step of `N`, read over `S` through `W(S) ⧸ p W(S) ≅ S`. -/
theorem wittDemazureToGrassmannian_app_apply
    (S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory)
    (N : (wittDemazureFunctor p μ Q).obj S) :
    (wittDemazureToGrassmannian p μ Q).app S N =
      Grassmannian.map ((CommAlgCat.wittVectorReductionIso p R).hom.app S).hom
        (Grassmannian.reductionEquiv _ (Ideal.DemazureFiltration.toGrassmannian N)) :=
  congrArg (Grassmannian.map _) (Ideal.DemazureFiltration.functorToGrassmannian_app_apply _ N)

/-- The kernel of the first step of `N` is the `S`-span of the image of `N 1` under
`W(S) ⊗ Q → S ⊗ Q`. -/
theorem toSubmodule_wittDemazureToGrassmannian_app
    (S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := R) p).FullSubcategory)
    (N : ((Ideal.span {(p : 𝕎 R)}).map (algebraMap (𝕎 R)
      ((CommAlgCat.wittVector p R).obj S.obj))).DemazureFiltration μ
        ((CommAlgCat.wittVector p R).obj S.obj ⊗[𝕎 R] Q)) :
    ((wittDemazureToGrassmannian p μ Q).app S N).toSubmodule = Submodule.span S.obj
      (((CommAlgCat.wittVectorConstantCoeff p R).app S.obj).hom.toLinearMap.rTensor Q ''
        N.N 1) := by
  refine (congrArg _ (wittDemazureToGrassmannian_app_apply S N)).trans
    ((Grassmannian.toSubmodule_map_reductionEquiv _ _).trans ?_)
  rw [Ideal.DemazureFiltration.comapMkQ_toGrassmannian]
  -- The quotient map followed by `W(S) ⧸ p W(S) ≅ S` is the zeroth Witt coordinate.
  exact congrArg (fun f : (CommAlgCat.wittVector p R).obj S.obj →ₐ[𝕎 R]
      (CommAlgCat.restrictScalars (WittVector.constantCoeff : 𝕎 R →+* R)).obj S.obj ↦
      Submodule.span S.obj (f.toLinearMap.rTensor Q '' N.N 1))
    (CommAlgCat.wittVectorReductionIso_hom_app_hom_comp_mkₐ S)

variable (x : G(#{j | 0 < μ j}, Q ⧸ Ideal.span {(p : 𝕎 R)} • (⊤ : Submodule (𝕎 R) Q);
  𝕎 R ⧸ Ideal.span {(p : 𝕎 R)}))

/-- **The fibres of the Demazure functor over the Grassmannian.** For a point `x` of the
Grassmannian of `Q ⧸ p Q`, the filtrations in `Dem_μ(Q)` whose first step is the base change of `x`
form the functor `Dem_{μ - 1}(x.comapMkQ)` of the kernel of `Q → (Q ⧸ p Q) ⧸ x`. -/
noncomputable abbrev wittDemazureFiberIso :
    perfectWittVector.{w} p R ⋙ (Ideal.DemazureFiltration.fiberSubfunctor x).toFunctor ≅
      wittDemazureFunctor p (μ - 1) x.comapMkQ :=
  Functor.isoWhiskerLeft _ (Ideal.DemazureFiltration.fiberIso x)

end TauCeti.AffineGrassmannian
