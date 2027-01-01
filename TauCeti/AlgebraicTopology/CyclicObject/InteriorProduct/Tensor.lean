/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Flat
public import TauCeti.AlgebraicTopology.CyclicObject.InteriorProduct.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Tensor
public import TauCeti.AlgebraicTopology.SimplicialObject.AlexanderWhitney
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Homology.MixedComplex.SBI
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Left
import TauCeti.AlgebraicTopology.SimplicialObject.EilenbergZilber

/-!
# Interior products on tensor products of cyclic objects

Let `e` be an interior product on a cyclic object `X`, for example the one given by a derivation `D`
of an algebra. Then `x ⊗ y ↦ e(x) ⊗ d₀ y` is an interior product on the degreewise tensor product
`X ⊗ Y` with any cyclic object `Y`. It corresponds to the derivation `D ⊗ 1`. Its Lie derivative is
that of `e`, and the Alexander–Whitney map carries it to the map `e ⊗ 1` on the tensor product of
the Hochschild complexes.

We use this to compute the cyclic homology of `X ⊗ Y` for cyclic modules over a commutative
`ℚ`-algebra `R`, when the Hochschild homology of `X` is free of rank one in two consecutive degrees
`r` and `r + 1` and zero in the others, and the Lie derivative of `e` is the multiplication by a
unit. Then `e : HH_{r+1}(X) ⟶ HH_r(X)` is an isomorphism, and the Künneth theorem identifies
`HHₙ(X ⊗ Y)` with the sum of two copies of the Hochschild homology of `Y`, in the degrees `n - r`
and `n - r - 1`. The map `e ⊗ 1` carries the second copy onto the first copy in the degree below.
Hence the cyclic homology of `X ⊗ Y` in degree `n ≥ r` is `HH_{n-r}(Y)`. This is the algebraic form
of the statement that the homotopy orbits of an induced circle action are the underlying object.

For coordinate axes over a field of characteristic zero, `X` is to be the reduced chains on the part
of the cyclic bar construction spanned by a cyclic word, with the derivation which multiplies a
monomial by its degree, and `Y` the cyclic bar construction of the field.

## Main definitions

* `TauCeti.CyclicObject.InteriorProduct.tensorRight`: the interior product on `X ⊗ Y`.
* `TauCeti.CyclicObject.cyclicHomologyCross`: the map `HH_q(Y) ⟶ HC_{r+q}(X ⊗ Y)` given by the cross
  product with a class of `HH_r(X)`.

## Main results

* `TauCeti.CyclicObject.InteriorProduct.lieDerivative_tensorRight`: the Lie derivative on `X ⊗ Y`.
* `TauCeti.CyclicObject.InteriorProduct.alexanderWhitney_comp_tensorRight_f`: the compatibility with
  the Alexander–Whitney map.
* `TauCeti.CyclicObject.bijective_cyclicHomologyCross`: the computation of the cyclic homology of
  `X ⊗ Y` in the degrees at least `r` described above.
* `TauCeti.CyclicObject.isZero_cyclic_homology_tensorObj_of_isZero`: the cyclic homology of `X ⊗ Y`
  vanishes if the Hochschild homology of `X` does.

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

section FrontFace

variable {C : Type u} [Category.{v} C] [Preadditive C] {X : CyclicObject C} (D : X.InteriorProduct)

/-- The interior product commutes with the passage to front faces. -/
@[reassoc]
lemma map_subinterval_comp_app {p n : ℕ} (h : p ≤ n) :
    X.toSimplicial.map (SimplexCategory.subinterval 0 (p + 1) (by omega) : ⦋p + 1⦌ ⟶ ⦋n + 1⦌).op ≫
        D.app p =
      D.app n ≫ X.toSimplicial.map (SimplexCategory.subinterval 0 p (by omega) : ⦋p⦌ ⟶ ⦋n⦌).op := by
  induction n, h using Nat.le_induction with
  | base => simp [SimplexCategory.subinterval_zero_eq_id]
  | succ n hn ih =>
    rw [← SimplexCategory.subinterval_comp_δ_of_lt (j := 0) (q := p + 1) (Fin.last (n + 2))
        (by simp; omega) (by omega),
      ← SimplexCategory.subinterval_comp_δ_of_lt (j := 0) (q := p) (Fin.last (n + 1))
        (by simp; omega) (by omega), op_comp, op_comp, Functor.map_comp, Functor.map_comp,
      Category.assoc, ih, ← SimplicialObject.δ_def, ← SimplicialObject.δ_def, ← Fin.succ_last,
      ← Fin.succ_last, D.δ_succ_succ_comp_app_assoc]

end FrontFace

section Tensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {X : CyclicObject C} (D : X.InteriorProduct) (Y : CyclicObject C)

/-- The interior product `x ⊗ y ↦ e(x) ⊗ d₀ y` on the degreewise tensor product `X ⊗ Y` given by an
interior product `e` on `X`. On the cyclic bar constructions of algebras it is the interior product
with the derivation `D ⊗ 1`. -/
def tensorRight : (X.tensorObj Y).InteriorProduct where
  app n := D.app n ⊗ₘ Y.toSimplicial.δ 0
  -- The faces and degeneracies of `X.tensorObj Y` are tensor products by definition.
  δ_one_comp_app n := by
    change (X.toSimplicial.δ 1 ⊗ₘ Y.toSimplicial.δ 1) ≫ (D.app n ⊗ₘ Y.toSimplicial.δ 0) =
      (D.app (n + 1) ⊗ₘ Y.toSimplicial.δ 0) ≫ (X.toSimplicial.δ 0 ⊗ₘ Y.toSimplicial.δ 0) +
        (X.toSimplicial.δ 0 ⊗ₘ Y.toSimplicial.δ 0) ≫ (D.app n ⊗ₘ Y.toSimplicial.δ 0)
    have h : Y.toSimplicial.δ 1 ≫ Y.toSimplicial.δ (n := n) 0 =
        Y.toSimplicial.δ 0 ≫ Y.toSimplicial.δ 0 :=
      (SimplicialObject.δ_comp_δ_self Y.toSimplicial (i := 0)).symm
    simp only [tensorHom_comp_tensorHom, D.δ_one_comp_app, h, MonoidalPreadditive.add_tensor]
    rfl
  δ_succ_succ_comp_app {n} i := by
    change (X.toSimplicial.δ i.succ.succ ⊗ₘ Y.toSimplicial.δ i.succ.succ) ≫
        (D.app n ⊗ₘ Y.toSimplicial.δ 0) =
      (D.app (n + 1) ⊗ₘ Y.toSimplicial.δ 0) ≫ (X.toSimplicial.δ i.succ ⊗ₘ Y.toSimplicial.δ i.succ)
    have h : Y.toSimplicial.δ i.succ.succ ≫ Y.toSimplicial.δ 0 =
        Y.toSimplicial.δ 0 ≫ Y.toSimplicial.δ i.succ :=
      SimplicialObject.δ_comp_δ Y.toSimplicial (Fin.zero_le i.succ)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, D.δ_succ_succ_comp_app, h]
  σ_zero_comp_app n := by
    change (X.toSimplicial.σ 0 ⊗ₘ Y.toSimplicial.σ 0) ≫ (D.app n ⊗ₘ Y.toSimplicial.δ 0) = 0
    rw [tensorHom_comp_tensorHom, D.σ_zero_comp_app, MonoidalPreadditive.zero_tensor]

/-- The component of the interior product on `X ⊗ Y` is `x ⊗ y ↦ e(x) ⊗ d₀ y`. -/
lemma tensorRight_app (n : ℕ) :
    (D.tensorRight Y).app n = D.app n ⊗ₘ Y.toSimplicial.δ 0 :=
  (rfl)

/-- The Lie derivative on `X ⊗ Y` is that on `X`, tensored with the identity. -/
theorem lieDerivative_tensorRight (n : ℕ) :
    (D.tensorRight Y).lieDerivative n = D.lieDerivative n ▷ Y.toSimplicial _⦋n⦌ := by
  rw [lieDerivative_def, lieDerivative_def, sum_whiskerRight]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have ht : (Y.t n ^ j).asHom ≫ Y.extraDegeneracy n ≫ Y.toSimplicial.δ 0 ≫
      (Y.t n ^ (n + 1 - j)).asHom = 𝟙 _ := by
    have h : (Y.t n ^ j).asHom ≫ (Y.t n ^ (n + 1 - j)).asHom = 𝟙 _ := by
      rw [← End.mul_asHom, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hj).le, Y.t_pow,
        End.one_asHom]
    exact (congrArg (_ ≫ ·)
      ((Y.extraDegeneracy_comp_δ_zero_assoc n _).trans (Category.id_comp _))).trans h
  rw [tensorObj_t_pow_asHom, tensorObj_t_pow_asHom, tensorObj_extraDegeneracy, tensorRight_app,
    ← tensorHom_id, ← ht]
  simp only [← tensorHom_comp_tensorHom]
  rfl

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
@[reassoc]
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

/-- The cross product with a class `o` of `HH_r(X)`, followed by the map `I` of Connes' `SBI`
sequence, as a map from `HH_q(Y)` to `HCₙ(X ⊗ Y)` for `r + q = n`. Here `HHₙ(X ⊗ Y)` is identified
with the homology of the tensor product of the Hochschild complexes by the Alexander–Whitney map. -/
def cyclicHomologyCross (h : r + q = n)
    (o : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology r) :
    ((alternatingFaceMapComplex _).obj Y.toSimplicial).homology q →ₗ[R]
      (X.tensorObj Y).mixedComplex.cyclic.homology n :=
  (((X.tensorObj Y).mixedComplexHomologyIso n).inv ≫
      homologyMap (X.tensorObj Y).mixedComplex.toCyclic n).hom ∘ₗ
    (inv (homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) n)).hom ∘ₗ
      (homologyCross ((alternatingFaceMapComplex _).obj X.toSimplicial)
        ((alternatingFaceMapComplex _).obj Y.toSimplicial) r q n h).hom ∘ₗ TensorProduct.mk R _ _ o

/-- If `z` is the class of `HHₙ(X ⊗ Y)` which the Alexander–Whitney map sends to the cross product
`o × y`, then `cyclicHomologyCross` sends `y` to the image of `z` under `I`. -/
lemma cyclicHomologyCross_apply_of_eq (h : r + q = n)
    {o : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology r}
    {y : ((alternatingFaceMapComplex _).obj Y.toSimplicial).homology q}
    {z : ((alternatingFaceMapComplex _).obj (X.tensorObj Y).toSimplicial).homology n}
    (hz : homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) n z =
      homologyCross ((alternatingFaceMapComplex _).obj X.toSimplicial)
        ((alternatingFaceMapComplex _).obj Y.toSimplicial) r q n h (o ⊗ₜ y)) :
    cyclicHomologyCross Y h o y = homologyMap (X.tensorObj Y).mixedComplex.toCyclic n
      (((X.tensorObj Y).mixedComplexHomologyIso n).inv z) := by
  have hz' : inv (homologyMap
      (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) n)
        (homologyCross ((alternatingFaceMapComplex _).obj X.toSimplicial)
          ((alternatingFaceMapComplex _).obj Y.toSimplicial) r q n h (o ⊗ₜ y)) = z := by
    rw [← hz]
    exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (homologyMap
      (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) n)) z
  exact congrArg (fun z ↦ homologyMap (X.tensorObj Y).mixedComplex.toCyclic n
    (((X.tensorObj Y).mixedComplexHomologyIso n).inv z)) hz'

/-- If the Hochschild complex of `X` is an acyclic complex of flat modules, then the cyclic homology
of `X ⊗ Y` vanishes. -/
theorem isZero_cyclic_homology_tensorObj_of_isZero [∀ n, Module.Flat R (X.toSimplicial _⦋n⦌)]
    (hX : ∀ p, IsZero (((alternatingFaceMapComplex _).obj X.toSimplicial).homology p)) (m : ℤ) :
    IsZero ((X.tensorObj Y).mixedComplex.cyclic.homology m) := by
  refine MixedComplex.isZero_cyclic_homology_of_le
    (fun _ ↦ (X.tensorObj Y).isZero_mixedComplex_X_of_neg)
    (fun _ _ ↦ isZero_mixedComplex_homology fun j _ ↦ ?_) le_rfl
  let K := (alternatingFaceMapComplex _).obj X.toSimplicial
  let L := (alternatingFaceMapComplex _).obj Y.toSimplicial
  have (p : ℕ) : Module.Flat R (K.X p) := inferInstanceAs (Module.Flat R (X.toSimplicial _⦋p⦌))
  have (p : ℕ) : Module.Flat R (K.homology p) :=
    have := ModuleCat.subsingleton_of_isZero (hX p)
    inferInstance
  have := ChainComplex.isIso_homologyKunneth_of_flat_homology_left K L j
  have h := GradedObject.Monoidal.isZero_tensorObj_of_isZero_left
    (fun p ↦ K.homology p) (fun p ↦ L.homology p) (n := j) fun p _ _ ↦ hX p
  let φ := asIso (homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) j)
  exact (h.of_iso (asIso (homologyKunneth K L j)).symm).of_iso φ

section InteriorProduct

variable (D : X.InteriorProduct) {c : R} (hc : IsUnit c)
  (hD : ∀ n, D.lieDerivative n = c • 𝟙 _)
  (hX : ∀ p, p ≠ r → p ≠ r + 1 →
    IsZero (((alternatingFaceMapComplex _).obj X.toSimplicial).homology p))
  {o : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology r}
  (ho : Function.Bijective (LinearMap.toSpanSingleton R _ o))

include hX in
/-- The interior product `e ⊗ 1` vanishes on the cross products `b × y` with `b` of degree different
from `r + 1`. -/
private lemma homologyMap_tensorRight_homologyCross {p q' : ℕ} (hp : p ≠ r + 1)
    (h : p + q' = n + 1) (L : ChainComplex (ModuleCat.{u} R) ℕ)
    (b : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology p) (y : L.homology q') :
    (D.loweringHom.tensorRight L).homologyMap n
      (homologyCross _ L p q' (n + 1) h (b ⊗ₜ y)) = 0 := by
  rcases p with _ | p
  · exact ConcreteCategory.congr_hom
      (D.loweringHom.homologyCross_zero_comp_homologyMap_tensorRight L h) (b ⊗ₜ y)
  have hb : D.loweringHom.homologyMap p b = 0 := by
    by_cases hp₁ : p = r + 1
    · have := ModuleCat.subsingleton_of_isZero (hX (p + 1) (by omega) (by omega))
      rw [Subsingleton.elim b 0, map_zero]
    · have := ModuleCat.subsingleton_of_isZero (hX p (by omega) hp₁)
      exact Subsingleton.elim _ _
  refine (ConcreteCategory.congr_hom
    (D.loweringHom.homologyCross_succ_comp_homologyMap_tensorRight L h) (b ⊗ₜ y)).trans ?_
  refine (congrArg (homologyCross _ L p q' n (by omega)) (congrArg (· ⊗ₜ[R] y) hb)).trans ?_
  rw [TensorProduct.zero_tmul, map_zero]

include hD in
private lemma lieDerivative_tensorRight_eq_smul (m : ℕ) :
    (D.tensorRight Y).lieDerivative m = c • 𝟙 _ := by
  rw [D.lieDerivative_tensorRight, hD, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  rfl

variable [Algebra ℚ R]

omit X Y in
private lemma isUnit_natCast_end (Z : CyclicObject (ModuleCat.{u} R)) (n : ℕ) :
    IsUnit ((n + 1 : ℕ) : End (Z.toPrecyclic.obj n)) := by
  simpa using (isUnit_natCast_of_ne_zero ℚ (A := R) n.succ_ne_zero).map
    (algebraMap R (End (Z.toPrecyclic.obj n)))

include hc hD hX ho in
/-- The homology of the Hochschild complex of `X` is free of rank one in the degrees `r` and `r + 1`
and zero in the other degrees. -/
private lemma flat_homology (p : ℕ) :
    Module.Flat R (((alternatingFaceMapComplex _).obj X.toSimplicial).homology p) := by
  have hr : Module.Flat R (((alternatingFaceMapComplex _).obj X.toSimplicial).homology r) :=
    .of_linearEquiv (LinearEquiv.ofBijective _ ho).symm
  by_cases h₀ : p = r
  · exact h₀ ▸ hr
  by_cases h₁ : p = r + 1
  · subst h₁
    have := D.isIso_homologyMap_of_isZero r (isUnit_natCast_end X) hD hc hX
    exact .of_linearEquiv (asIso (D.loweringHom.homologyMap r)).toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero (hX p h₀ h₁)
    infer_instance

variable [∀ n, Module.Flat R (X.toSimplicial _⦋n⦌)]

include hc hD hX ho in
private lemma injective_cyclicHomologyCross (h : r + q = n) :
    Function.Injective (cyclicHomologyCross Y h o) := by
  have (p : ℕ) : Module.Flat R (((alternatingFaceMapComplex _).obj X.toSimplicial).X p) :=
    inferInstanceAs (Module.Flat R (X.toSimplicial _⦋p⦌))
  have := flat_homology D hc hD hX ho
  have ha (m : ℕ) := (ConcreteCategory.isIso_iff_bijective (homologyMap
    (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial) m)).1 inferInstance
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨z, hz⟩ := (ha n).2 (homologyCross ((alternatingFaceMapComplex _).obj X.toSimplicial)
    ((alternatingFaceMapComplex _).obj Y.toSimplicial) r q n h (o ⊗ₜ y))
  rw [cyclicHomologyCross_apply_of_eq Y h hz] at hy
  suffices z = 0 by
    refine injective_homologyCross_tmul _ _ ho q n h ?_
    dsimp only
    rw [← hz, this, map_zero, TensorProduct.tmul_zero, map_zero]
  rcases n with _ | n
  · have := (X.tensorObj Y).mixedComplex.isIso_homologyMap_toCyclic_of_isZero (n := (0 : ℕ))
      (fun _ ↦ (X.tensorObj Y).isZero_mixedComplex_X_of_neg)
      fun i hi ↦ isZero_mixedComplex_homology fun j hj ↦ by omega
    exact (map_eq_zero_iff _ ((ConcreteCategory.isIso_iff_bijective
      (((X.tensorObj Y).mixedComplexHomologyIso 0).inv ≫
        homologyMap (X.tensorObj Y).mixedComplex.toCyclic (0 : ℕ))).1 inferInstance).1).1 hy
  have hez : (D.tensorRight Y).loweringHom.homologyMap n z = 0 :=
    (map_eq_zero_iff _ (ha n).1).1 <| (ConcreteCategory.congr_hom
      (D.homologyMap_alexanderWhitney_comp_homologyMap_tensorRight Y n) z).symm.trans <|
        (congrArg _ hz).trans (homologyMap_tensorRight_homologyCross D hX (by omega) h _ o y)
  have hf := (D.tensorRight Y).eq_zero_of_comp_homologyMap_eq_zero n (isUnit_natCast_end _)
    (lieDerivative_tensorRight_eq_smul Y D hD) hc
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z))
    (ModuleCat.hom_ext (LinearMap.ext_ring ((congrArg _ (one_smul R z)).trans hez)))
    (ModuleCat.hom_ext (LinearMap.ext_ring ((congrArg
      (((X.tensorObj Y).mixedComplexHomologyIso (n + 1)).inv ≫
        homologyMap (X.tensorObj Y).mixedComplex.toCyclic (n + 1 : ℕ)) (one_smul R z)).trans hy)))
  exact (one_smul R z).symm.trans (congrArg (fun f ↦ f.hom (1 : R)) hf)

include hc hD hX ho in
private lemma surjective_cyclicHomologyCross (h : r + q = n) :
    Function.Surjective (cyclicHomologyCross Y h o) := by
  have (p : ℕ) : Module.Flat R (((alternatingFaceMapComplex _).obj X.toSimplicial).X p) :=
    inferInstanceAs (Module.Flat R (X.toSimplicial _⦋p⦌))
  have := flat_homology D hc hD hX ho
  intro w
  have := (D.tensorRight Y).epi_homologyMap_comp_homologyMap_toCyclic n (isUnit_natCast_end _)
    (lieDerivative_tensorRight_eq_smul Y D hD) hc
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 this w
  let K := (alternatingFaceMapComplex _).obj X.toSimplicial
  let L := (alternatingFaceMapComplex _).obj Y.toSimplicial
  -- By the Künneth theorem, `e ⊗ 1` maps `HHₙ₊₁(X ⊗ Y)` into the cross products with `o`.
  let S := (LinearMap.range ((homologyCross K L r q n h).hom ∘ₗ TensorProduct.mk R _ _ o)).comap
    ((D.loweringHom.tensorRight L).homologyMap n).hom
  have hS : S = ⊤ := by
    have := ChainComplex.isIso_homologyKunneth_of_flat_homology_left K L (n + 1)
    refine eq_top_of_forall_homologyCross_tmul_mem K L S fun p p' hp b y ↦ ?_
    by_cases hpr : p = r + 1
    · subst hpr
      obtain rfl : p' = q := by omega
      obtain ⟨t, ht⟩ := ho.2 (D.loweringHom.homologyMap r b)
      refine ⟨t • y, .trans ?_ (ConcreteCategory.congr_hom
        (D.loweringHom.homologyCross_succ_comp_homologyMap_tensorRight L hp) (b ⊗ₜ y)).symm⟩
      exact congrArg (homologyCross K L r p' n h)
        ((TensorProduct.smul_tmul t o y).symm.trans (congrArg (· ⊗ₜ[R] y) ht))
    · exact ⟨0, (map_zero _).trans (homologyMap_tensorRight_homologyCross D hX hpr hp L b y).symm⟩
  obtain ⟨y, hy⟩ : homologyMap (SimplicialObject.alexanderWhitney X.toSimplicial Y.toSimplicial)
    (n + 1) x ∈ S := hS ▸ Submodule.mem_top
  exact ⟨y, cyclicHomologyCross_apply_of_eq Y h ((ConcreteCategory.congr_hom
    (D.homologyMap_alexanderWhitney_comp_homologyMap_tensorRight Y n) x).symm.trans hy.symm)⟩

include hc hD hX ho in
/-- **The cyclic homology of a tensor product with a two-degree factor.** Let `R` be a `ℚ`-algebra,
and let `X` be a cyclic `R`-module with flat terms. Suppose that the Hochschild homology of `X` is
concentrated in the degrees `r` and `r + 1`, that it is free of rank one on `o` in degree `r`, and
that `X` has an interior product whose Lie derivative is the multiplication by a unit of `R`. Then
`y ↦ I(o × y)` is an isomorphism `HH_q(Y) ≅ HC_{r + q}(X ⊗ Y)` for every cyclic `R`-module `Y`. -/
theorem bijective_cyclicHomologyCross (h : r + q = n) :
    Function.Bijective (cyclicHomologyCross Y h o) :=
  ⟨injective_cyclicHomologyCross Y D hc hD hX ho h,
    surjective_cyclicHomologyCross Y D hc hD hX ho h⟩

end InteriorProduct

end ModuleCat

end CyclicObject

end TauCeti
