/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.LoweringHom
public import TauCeti.AlgebraicTopology.CyclicObject.InteriorProduct.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Tensor.CyclicHomology
import TauCeti.Algebra.Homology.MixedComplex.SBI
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Left
import TauCeti.LinearAlgebra.TensorProduct.Cyclic

/-!
# Interior products on tensor products of cyclic objects

Let `e` be an interior product on a cyclic object `X`, for example the one given by a derivation `D`
of an algebra. Then `x ⊗ y ↦ e(x) ⊗ d₀ y` is an interior product on the degreewise tensor product
`X ⊗ Y` with any cyclic object `Y`. It corresponds to the derivation `D ⊗ 1`. Its Lie derivative is
that of `e`, and the Alexander–Whitney map carries it to the map `e ⊗ 1` on the tensor product of
the Hochschild complexes.

We use this to compute the cyclic homology of `X ⊗ Y` for cyclic modules over a commutative
`ℚ`-algebra `R`, when `X` has flat terms, the Hochschild homology of `X` is concentrated in two
consecutive degrees `r` and `r + 1` and flat in degree `r`, and the Lie derivative of `e` is the
multiplication by a unit. Then `e : HH_{r+1}(X) ⟶ HH_r(X)` is an isomorphism, and the Künneth
theorem identifies `HHₙ(X ⊗ Y)` with the sum of `HH_r(X) ⊗ HH_{n-r}(Y)` and
`HH_{r+1}(X) ⊗ HH_{n-r-1}(Y)`. The map `e ⊗ 1` carries the second summand onto the first summand in
the degree below. Hence the cyclic homology of `X ⊗ Y` in degree `n ≥ r` is
`HH_r(X) ⊗ HH_{n-r}(Y)`. If `HH_r(X)` is free of rank one, this is `HH_{n-r}(Y)`, which is the
algebraic form of the statement that the homotopy orbits of an induced circle action are the
underlying object.

In Speirs' computation for the coordinate axes over a field of characteristic zero, the relevant `X`
is the reduced chains on the part of the cyclic bar construction spanned by a cyclic word, with the
derivation which multiplies a monomial by its degree, and `Y` is the cyclic bar construction of the
field.

## Main definitions

* `TauCeti.CyclicObject.InteriorProduct.tensorRight`: the interior product on `X ⊗ Y`.

## Main results

* `TauCeti.CyclicObject.InteriorProduct.lieDerivative_tensorRight`: the Lie derivative on `X ⊗ Y`.
* `TauCeti.CyclicObject.InteriorProduct.alexanderWhitney_comp_tensorRight_f`: the compatibility with
  the Alexander–Whitney map.
* `TauCeti.CyclicObject.bijective_lift_cyclicHomologyCross`: the computation of the cyclic homology
  of `X ⊗ Y` in the degrees at least `r` described above, for `X` with flat terms.
* `TauCeti.CyclicObject.bijective_cyclicHomologyCross`: the case that `HH_r(X)` is free of rank
  one.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), for the application to coordinate
  axes.
* T. Goodwillie, *Cyclic homology, derivations, and the free loopspace*, Topology 24 (1985),
  187–215, §II.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §4.1.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Simplicial AlgebraicTopology Opposite
open scoped TensorProduct

namespace TauCeti

namespace CyclicObject

universe v u

namespace InteriorProduct

section Tensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {X : CyclicObject C} (D : X.InteriorProduct) (Y : CyclicObject C)

/-- The interior product `x ⊗ y ↦ e(x) ⊗ d₀ y` on the degreewise tensor product `X ⊗ Y` given by an
interior product `e` on `X`. On the cyclic bar constructions of algebras it is the interior product
with the derivation `D ⊗ 1`. -/
protected def tensorRight : (X.tensorObj Y).InteriorProduct where
  app n := D.app n ⊗ₘ Y.toSimplicial.δ 0
  δ_one_comp_app n := by
    have h : Y.toSimplicial.δ 1 ≫ Y.toSimplicial.δ (n := n) 0 =
        Y.toSimplicial.δ 0 ≫ Y.toSimplicial.δ 0 :=
      (SimplicialObject.δ_comp_δ_self Y.toSimplicial (i := 0)).symm
    simp only [tensorObj_δ, tensorHom_comp_tensorHom, D.δ_one_comp_app, h,
      MonoidalPreadditive.add_tensor]
  δ_succ_succ_comp_app {n} i := by
    have h : Y.toSimplicial.δ i.succ.succ ≫ Y.toSimplicial.δ 0 =
        Y.toSimplicial.δ 0 ≫ Y.toSimplicial.δ i.succ :=
      SimplicialObject.δ_comp_δ Y.toSimplicial (Fin.zero_le i.succ)
    rw [tensorObj_δ, tensorObj_δ, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      D.δ_succ_succ_comp_app, h]
  σ_zero_comp_app n := by
    rw [tensorObj_σ, tensorHom_comp_tensorHom, D.σ_zero_comp_app, MonoidalPreadditive.zero_tensor]

/-- The component of the interior product on `X ⊗ Y` is `x ⊗ y ↦ e(x) ⊗ d₀ y`. -/
@[simp]
lemma tensorRight_app (n : ℕ) :
    (D.tensorRight Y).app n = D.app n ⊗ₘ Y.toSimplicial.δ 0 :=
  (rfl)

/-- The Lie derivative on `X ⊗ Y` is that on `X`, tensored with the identity. -/
@[simp]
theorem lieDerivative_tensorRight (n : ℕ) :
    (D.tensorRight Y).lieDerivative n = D.lieDerivative n ▷ Y.toSimplicial _⦋n⦌ := by
  rw [lieDerivative_def, lieDerivative_def, sum_whiskerRight]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have ht : (Y.t n ^ j).asHom ≫ Y.extraDegeneracy n ≫ Y.toSimplicial.δ 0 ≫
      (Y.t n ^ (n + 1 - j)).asHom = 𝟙 _ := by
    have h : (Y.t n ^ j).asHom ≫ (Y.t n ^ (n + 1 - j)).asHom = 𝟙 _ := by
      rw [← End.mul_asHom, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hj).le, Y.t_pow,
        End.one_asHom]
    rw [Y.extraDegeneracy_comp_δ_zero_assoc]
    -- The identity is that of `Y.toPrecyclic.obj n`, which is `Y _⦋n⦌` by definition only.
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans h
  rw [tensorObj_t_pow_asHom, tensorObj_t_pow_asHom, tensorObj_extraDegeneracy, tensorRight_app,
    ← tensorHom_id, ← ht]
  simp only [← tensorHom_comp_tensorHom]

variable [HasFiniteCoproducts C]

private lemma app_tensorHom_comp_map_subinterval {p q q' n : ℕ} (h : p + q = n)
    (h' : p + 1 + q' = n + 1) :
    (D.app n ⊗ₘ Y.toSimplicial.δ 0) ≫
        (X.toSimplicial.map (SimplexCategory.subinterval 0 p (by omega) : ⦋p⦌ ⟶ ⦋n⦌).op ⊗ₘ
          Y.toSimplicial.map (SimplexCategory.subinterval p q (by omega) : ⦋q⦌ ⟶ ⦋n⦌).op) ≫
        ιTensorObj ((alternatingFaceMapComplex C).obj X.toSimplicial)
          ((alternatingFaceMapComplex C).obj Y.toSimplicial) p q n h =
      (X.toSimplicial.map
          (SimplexCategory.subinterval 0 (p + 1) (by omega) : ⦋p + 1⦌ ⟶ ⦋n + 1⦌).op ⊗ₘ
          Y.toSimplicial.map
            (SimplexCategory.subinterval (p + 1) q' (by omega) : ⦋q'⦌ ⟶ ⦋n + 1⦌).op) ≫
        ιTensorObj ((alternatingFaceMapComplex C).obj X.toSimplicial)
          ((alternatingFaceMapComplex C).obj Y.toSimplicial) (p + 1) q' (n + 1) h' ≫
            (D.loweringHom.tensorRight _).f n := by
  obtain rfl : q = q' := by omega
  rw [ChainComplex.LoweringHom.ι_tensorRight_f_succ, loweringHom_f]
  have hX := D.map_subinterval_comp_app (p := p) (n := n) (by omega)
  have hY : Y.toSimplicial.δ 0 ≫
      Y.toSimplicial.map (SimplexCategory.subinterval p q (by omega) : ⦋q⦌ ⟶ ⦋n⦌).op =
        Y.toSimplicial.map
          (SimplexCategory.subinterval (p + 1) q (by omega) : ⦋q⦌ ⟶ ⦋n + 1⦌).op := by
    rw [SimplicialObject.δ_def, ← Functor.map_comp, ← op_comp,
      SimplexCategory.subinterval_comp_δ_of_le (j := p) 0 (by simp) (by omega)]
  rw [tensorHom_comp_tensorHom_assoc, ← hX, hY]
  -- The terms of the alternating face map complexes are those of the simplicial objects by
  -- definition only.
  exact (tensorHom_comp_whiskerRight_assoc _ _ _ _).symm

/-- The Alexander–Whitney map carries the interior product `x ⊗ y ↦ e(x) ⊗ d₀ y` on `X ⊗ Y` to the
map `e ⊗ 1` on the tensor product of the Hochschild complexes. -/
theorem alexanderWhitney_comp_tensorRight_f (n : ℕ) :
    (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial).f (n + 1) ≫
        (D.loweringHom.tensorRight ((alternatingFaceMapComplex C).obj Y.toSimplicial)).f n =
      (D.tensorRight Y).loweringHom.f n ≫
        (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial).f n := by
  rw [loweringHom_f, SimplicialObject.alexanderWhitney_f, SimplicialObject.alexanderWhitney_f,
    tensorRight_app, Fin.sum_univ_succ]
  -- The terms of the alternating face map complexes are those of the simplicial objects only up to
  -- unfolding, so the compositions are rearranged by terms instead of rewriting.
  refine (Preadditive.add_comp _ _ _ _ _ _).trans ((congrArg₂ (· + ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (D.loweringHom.ι_tensorRight_f_zero _ _))) (Preadditive.sum_comp _ _ _)).trans
      (.trans ?_ (Preadditive.comp_sum _ _ _).symm))
  refine (congrArg (· + _) comp_zero).trans ((zero_add _).trans ?_)
  exact Finset.sum_congr rfl fun p _ ↦ (Category.assoc _ _ _).trans
    (D.app_tensorHom_comp_map_subinterval Y _ _).symm

/-- On Hochschild homology, the Alexander–Whitney map carries the interior product on `X ⊗ Y` to the
map `e ⊗ 1`. -/
@[reassoc, elementwise]
lemma homologyMap_alexanderWhitney_comp_homologyMap_tensorRight [CategoryWithHomology C] (n : ℕ) :
    homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) (n + 1) ≫
        (D.loweringHom.tensorRight
          ((alternatingFaceMapComplex C).obj Y.toSimplicial)).homologyMap n =
      (D.tensorRight Y).loweringHom.homologyMap n ≫
        homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) n :=
  ChainComplex.LoweringHom.homologyMap_naturality _ n (D.alexanderWhitney_comp_tensorRight_f Y n)

end Tensor

end InteriorProduct

/-! ### Cyclic homology of a tensor product -/

section ModuleCat

variable {R : Type u} [CommRing R] {X : CyclicObject (ModuleCat.{u} R)}
  (Y : CyclicObject (ModuleCat.{u} R)) {r q n : ℕ}

section InteriorProduct

variable (D : X.InteriorProduct) {c : R} (hc : IsUnit c)
  (hD : ∀ n, D.lieDerivative n = c • 𝟙 _)
  (hX : ∀ p, p ≠ r → p ≠ r + 1 →
    IsZero (((alternatingFaceMapComplex _).obj X.toSimplicial).homology p))

include hX in
/-- The interior product `e ⊗ 1` vanishes on the cross products `b × y` with `b` of degree different
from `r + 1`. -/
private lemma homologyCross_comp_homologyMap_tensorRight {p q' : ℕ} (hp : p ≠ r + 1)
    (h : p + q' = n + 1) (L : ChainComplex (ModuleCat.{u} R) ℕ) :
    homologyCross ((alternatingFaceMapComplex _).obj X.toSimplicial) L p q' (n + 1) h ≫
      (D.loweringHom.tensorRight L).homologyMap n = 0 := by
  rcases p with _ | p
  · exact D.loweringHom.homologyCross_zero_comp_homologyMap_tensorRight L h
  have hb : D.loweringHom.homologyMap p = 0 := by
    by_cases hp₁ : p = r + 1
    · exact (hX (p + 1) (by omega) (by omega)).eq_of_src _ _
    · exact (hX p (by omega) hp₁).eq_of_tgt _ _
  rw [D.loweringHom.homologyCross_succ_comp_homologyMap_tensorRight L h, hb,
    MonoidalPreadditive.zero_whiskerRight, zero_comp]

include hD in
private lemma lieDerivative_tensorRight_eq_smul (m : ℕ) :
    (D.tensorRight Y).lieDerivative m = c • 𝟙 _ := by
  rw [D.lieDerivative_tensorRight, hD, MonoidalLinear.smul_whiskerRight]
  -- The identity on the right is that of `X _⦋m⦌ ⊗ Y _⦋m⦌`, see `tensorObj_toSimplicial`.
  exact congrArg (c • ·) (id_whiskerRight _ _)

variable [Algebra ℚ R]
  [Module.Flat R (((alternatingFaceMapComplex _).obj X.toSimplicial).homology r)]

include hc hD hX in
/-- The homology of the Hochschild complex of `X` is flat in every degree: it is isomorphic to
`HH_r(X)` in the degrees `r` and `r + 1` and zero in the others. -/
private lemma flat_homology (p : ℕ) :
    Module.Flat R (((alternatingFaceMapComplex _).obj X.toSimplicial).homology p) := by
  by_cases h₀ : p = r
  · subst h₀
    infer_instance
  by_cases h₁ : p = r + 1
  · subst h₁
    have := D.isIso_homologyMap_of_isZero r X.isUnit_natCast_succ_end hD hc
      (fun p hp ↦ hX p (by omega) (by omega)) (hX (r + 2) (by omega) (by omega))
    exact .of_linearEquiv (asIso (D.loweringHom.homologyMap r)).toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero (hX p h₀ h₁)
    infer_instance

variable [∀ n, Module.Flat R (X.toSimplicial _⦋n⦌)]

include hc hD hX in
private lemma injective_lift_cyclicHomologyCross (h : r + q = n) :
    Function.Injective (TensorProduct.lift (cyclicHomologyCross X Y h)) := by
  let K := (alternatingFaceMapComplex _).obj X.toSimplicial
  let L := (alternatingFaceMapComplex _).obj Y.toSimplicial
  let a (m : ℕ) := homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) m
  have (p : ℕ) : Module.Flat R (K.X p) := by
    rw [alternatingFaceMapComplex_obj_X]
    infer_instance
  have (p : ℕ) : Module.Flat R (K.homology p) := flat_homology D hc hD hX p
  have ha (m : ℕ) : Function.Bijective (a m) := ConcreteCategory.bijective_of_isIso (a m)
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨z, hz⟩ := (ha n).2 (homologyCross K L r q n h w)
  rw [lift_cyclicHomologyCross_apply_of_homologyMap_alexanderWhitney_eq X Y h hz] at hw
  suffices hz₀ : z = 0 by
    have := ChainComplex.isIso_homologyKunneth_of_flat_homology_left K L n
    have := mono_homologyCross K L n r q h
    refine (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 this)).1 ?_
    rw [← hz, hz₀, map_zero]
  rcases n with _ | n
  · have := (X.tensorObj Y).mixedComplex.isIso_homologyMap_toCyclic_of_isZero (n := (0 : ℕ))
      (fun _ ↦ (X.tensorObj Y).isZero_mixedComplex_X_of_neg)
      fun i hi ↦ isZero_mixedComplex_homology fun j hj ↦ by omega
    have hI : Function.Injective (((X.tensorObj Y).mixedComplexHomologyIso 0).inv ≫
        homologyMap (X.tensorObj Y).mixedComplex.toCyclic (0 : ℕ)) :=
      (ConcreteCategory.bijective_of_isIso _).1
    exact (map_eq_zero_iff _ hI).1 ((ModuleCat.comp_apply _ _ _).trans hw)
  have he : (D.tensorRight Y).loweringHom.homologyMap n z = 0 := by
    rw [← map_eq_zero_iff _ (ha n).1,
      ← D.homologyMap_alexanderWhitney_comp_homologyMap_tensorRight_apply Y n z, hz,
      ← ModuleCat.comp_apply, homologyCross_comp_homologyMap_tensorRight D hX (by omega) h L]
    simp
  exact (D.tensorRight Y).eq_zero_of_homologyMap_eq_zero_of_toCyclic_eq_zero n
    (X.tensorObj Y).isUnit_natCast_succ_end (lieDerivative_tensorRight_eq_smul Y D hD) hc he hw

include hc hD hX in
private lemma surjective_lift_cyclicHomologyCross (h : r + q = n) :
    Function.Surjective (TensorProduct.lift (cyclicHomologyCross X Y h)) := by
  let K := (alternatingFaceMapComplex _).obj X.toSimplicial
  let L := (alternatingFaceMapComplex _).obj Y.toSimplicial
  have (p : ℕ) : Module.Flat R (K.X p) := by
    rw [alternatingFaceMapComplex_obj_X]
    infer_instance
  have (p : ℕ) : Module.Flat R (K.homology p) := flat_homology D hc hD hX p
  intro v
  have := (D.tensorRight Y).epi_homologyMap_comp_homologyMap_toCyclic n
    (X.tensorObj Y).isUnit_natCast_succ_end (lieDerivative_tensorRight_eq_smul Y D hD) hc
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 this v
  -- By the Künneth theorem, `e ⊗ 1` maps `HHₙ₊₁(X ⊗ Y)` into the image of `HH_r(X) ⊗ HH_q(Y)`.
  let S := (LinearMap.range (homologyCross K L r q n h).hom).comap
    ((D.loweringHom.tensorRight L).homologyMap n).hom
  have hS : S = ⊤ := by
    have := ChainComplex.isIso_homologyKunneth_of_flat_homology_left K L (n + 1)
    refine eq_top_of_forall_homologyCross_mem (K := K) (L := L) fun p p' hp b y ↦ ?_
    rw [Submodule.mem_comap, LinearMap.mem_range]
    by_cases hpr : p = r + 1
    · subst hpr
      obtain rfl : p' = q := by omega
      exact ⟨D.loweringHom.homologyMap r b ⊗ₜ y,
        (D.loweringHom.homologyMap_tensorRight_homologyCross_succ L hp b y).symm⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, ← ModuleCat.comp_apply,
        homologyCross_comp_homologyMap_tensorRight D hX hpr hp L]
      simp
  have hx : homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial)
    (n + 1) x ∈ S := hS ▸ Submodule.mem_top
  rw [Submodule.mem_comap, LinearMap.mem_range] at hx
  obtain ⟨w, hw⟩ := hx
  refine ⟨w, ?_⟩
  rw [lift_cyclicHomologyCross_apply_of_homologyMap_alexanderWhitney_eq X Y h
    (z := (D.tensorRight Y).loweringHom.homologyMap n x)]
  · simp only [ModuleCat.comp_apply]
  · rw [← D.homologyMap_alexanderWhitney_comp_homologyMap_tensorRight_apply Y n x]
    exact hw.symm

include hc hD hX in
/-- **The cyclic homology of a tensor product with a two-degree factor.** Let `R` be a `ℚ`-algebra,
and let `X` be a cyclic `R`-module with flat terms. Suppose that the Hochschild homology of `X` is
concentrated in the degrees `r` and `r + 1`, that it is flat in degree `r`, and that `X` has an
interior product whose Lie derivative is the multiplication by a unit of `R`. Then
`x ⊗ y ↦ I(x × y)` is an isomorphism `HH_r(X) ⊗ HH_q(Y) ≅ HC_{r + q}(X ⊗ Y)` for every cyclic
`R`-module `Y`. -/
theorem bijective_lift_cyclicHomologyCross (h : r + q = n) :
    Function.Bijective (TensorProduct.lift (cyclicHomologyCross X Y h)) :=
  ⟨injective_lift_cyclicHomologyCross Y D hc hD hX h,
    surjective_lift_cyclicHomologyCross Y D hc hD hX h⟩

omit [Module.Flat R (((alternatingFaceMapComplex _).obj X.toSimplicial).homology r)] in
include hc hD hX in
/-- **The cyclic homology of a tensor product with a two-degree factor of rank one.** In the
situation of `bijective_lift_cyclicHomologyCross`, suppose that `HH_r(X)` is free of rank one on
`o`. Then `y ↦ I(o × y)` is an isomorphism `HH_q(Y) ≅ HC_{r + q}(X ⊗ Y)`. -/
theorem bijective_cyclicHomologyCross
    {o : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology r}
    (ho : Function.Bijective (LinearMap.toSpanSingleton R _ o)) (h : r + q = n) :
    Function.Bijective (cyclicHomologyCross X Y h o) := by
  have : Module.Flat R (((alternatingFaceMapComplex _).obj X.toSimplicial).homology r) :=
    .of_linearEquiv (LinearEquiv.ofBijective _ ho).symm
  have hlift := (bijective_lift_cyclicHomologyCross Y D hc hD hX h).comp
    (TensorProduct.bijective_tmul_of_bijective_toSpanSingleton_left ho)
  simpa only [Function.comp_def, TensorProduct.lift.tmul] using hlift

end InteriorProduct

end ModuleCat

end CyclicObject

end TauCeti
