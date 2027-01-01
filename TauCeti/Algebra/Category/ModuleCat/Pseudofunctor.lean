/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.CommAlgCat.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.RingTheory.TensorProduct.CoefficientBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Module categories over varying coefficient rings

Fix a commutative ring `k` and a `k`-algebra `Λ`, possibly noncommutative. To a commutative
`k`-algebra `R` attach the category `ModuleCat (R ⊗[k] Λ)` of modules over `Λ` with
coefficients in `R`. A morphism `f : R ⟶ S` of commutative `k`-algebras gives the base-change
functor

`CommAlgCat.moduleCatBaseChange Λ f : ModuleCat (R ⊗[k] Λ) ⥤ ModuleCat (S ⊗[k] Λ)`,
`N ↦ S ⊗[R] N`,

where `S` is an `R`-algebra through `f` and `s ⊗ l` acts by `s' ⊗ n ↦ (s * s') ⊗ ((1 ⊗ l) • n)`
(`TauCeti.CoefficientBaseChange.module`). It is additive, and semilinear along `f` on morphisms:
`(moduleCatBaseChange Λ f).map (r • φ) = f r • (moduleCatBaseChange Λ f).map φ`.
The algebra maps `f ⊗ id : R ⊗[k] Λ → S ⊗[k] Λ` compose along composites of coefficient maps
(`CommAlgCat.tensorProductMap_comp_apply`), and `R ⊗[k] Λ` acts on `S ⊗[R] N` through them:
`(f ⊗ id) z • (s ⊗ n) = s ⊗ (z • n)` (`CommAlgCat.tensorProductMap_smul_moduleCatBaseChangeTmul`).

The base change along `𝟙 R` is isomorphic to the identity by `r ⊗ n ↦ r • n`, and the base
change along a composite is isomorphic to the composite of the base changes by
`t ⊗ n ↦ t ⊗ (1 ⊗ n)`. These comparisons are associative and unital, so the module categories
form a pseudofunctor

`CommAlgCat.moduleCatBaseChangePseudofunctor k Λ : LocallyDiscrete (CommAlgCat k) ⥤ᵖ Cat`.

For `Λ = k`, up to `R ⊗[k] k ≃ R`, this is base change of modules along maps of commutative
`k`-algebras, the analogue of Mathlib's `CommRingCat.moduleCatExtendScalarsPseudofunctor`. In
general it is the family of representation categories of `Λ` over all commutative coefficient
algebras, with its base-change functors and their coherent comparisons. Restricting along a full
subcategory of coefficient algebras, such as the local Artinian `k`-algebras with residue field
`k`, gives the corresponding family over that subcategory.

## Main definitions

* `CommAlgCat.moduleCatBaseChange Λ f`: the base-change functor along `f : R ⟶ S`.
* `CommAlgCat.moduleCatBaseChangeTmul Λ f s n`: the tensor `s ⊗ n` as an element of
  `(moduleCatBaseChange Λ f).obj N`. The evaluation lemmas of the functor and of the comparisons
  below are stated on these elements, and a morphism out of a base change is determined by its
  values on them (`CommAlgCat.moduleCatBaseChange_hom_ext`).
* `CommAlgCat.forgetCoefficients Λ R`: the functor to `Λ`-modules, and
  `CommAlgCat.moduleCatBaseChangeUnit Λ f`: the `Λ`-linear maps `n ↦ 1 ⊗ n` from a module to its
  base change.
* `CommAlgCat.moduleCatBaseChangeId Λ R`: the isomorphism of the base change along `𝟙 R` with
  the identity functor, `r ⊗ n ↦ r • n`.
* `CommAlgCat.moduleCatBaseChangeComp Λ f g fg h`: for `h : f ≫ g = fg`, the isomorphism of the
  base change along `fg` with the composite of the base changes, `t ⊗ n ↦ t ⊗ (1 ⊗ n)`.
* `CommAlgCat.constantReductionIso Λ hs`: for `hs : s ≫ f = 𝟙 S`, the isomorphism with the identity
  of the base change along `s : S ⟶ R` followed by that along `f : R ⟶ S`.
* `CommAlgCat.moduleCatBaseChangePseudofunctor k Λ`: the pseudofunctor with these unit and
  composition comparisons.

## Implementation notes

Only `CommAlgCat.moduleCatBaseChange` and the pseudofunctor are exposed, so that their objects
compute to `S ⊗[R] N` and `ModuleCat (R ⊗[k] Λ)`. The elements
`moduleCatBaseChangeTmul Λ f s n` are used through their lemmas: additivity in each argument,
`moduleCatBaseChangeTmul_smul` for scalars of `R`, the eliminator
`moduleCatBaseChange_obj_inductionOn`, and the unfolding `moduleCatBaseChangeTmul_def`. The
comparisons are characterized by their component lemmas on these elements, from which the
coherence laws are proved. Stating these lemmas on elements typed in the base-change object,
rather than on raw tensors in `S ⊗[R] N`, lets them rewrite morphisms of `ModuleCat` applied to
those elements.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules over a varying commutative base and their base change.
* Mathlib's `CommRingCat.moduleCatExtendScalarsPseudofunctor`, the case `Λ = k` over all
  commutative rings, whose comparisons are built from adjunctions rather than tensor formulas.
-/

public section

open CategoryTheory Bicategory Limits TauCeti
open scoped TensorProduct ModuleCat.Algebra

universe w v u

namespace CommAlgCat

variable {k : Type w} [CommRing k] (Λ : Type v) [Ring Λ] [Algebra k Λ]

attribute [local instance low] CoefficientBaseChange.module

section Functor

variable {R S : CommAlgCat.{u} k}

/-- Base change along a morphism `f : R ⟶ S` of commutative `k`-algebras, from modules over
`R ⊗[k] Λ` to modules over `S ⊗[k] Λ`: `N ↦ S ⊗[R] N`, where `S` is an `R`-algebra through `f`. -/
@[expose] noncomputable def moduleCatBaseChange (f : R ⟶ S) :
    ModuleCat.{u} (R ⊗[k] Λ) ⥤ ModuleCat.{u} (S ⊗[k] Λ) :=
  letI := f.hom.toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom f.hom
  { obj N := ModuleCat.of _ (S ⊗[R] N)
    map φ := ModuleCat.ofHom (CoefficientBaseChange.map k Λ S φ.hom)
    map_id _ := ModuleCat.hom_ext CoefficientBaseChange.map_id
    map_comp _ _ := ModuleCat.hom_ext (CoefficientBaseChange.map_comp _ _) }

lemma moduleCatBaseChange_obj (f : R ⟶ S) (N : ModuleCat.{u} (R ⊗[k] Λ)) :
    letI := f.hom.toRingHom.toAlgebra
    haveI := IsScalarTower.of_algHom f.hom
    (moduleCatBaseChange Λ f).obj N = ModuleCat.of (S ⊗[k] Λ) (S ⊗[R] N) :=
  rfl

lemma moduleCatBaseChange_map_hom (f : R ⟶ S) {N N' : ModuleCat.{u} (R ⊗[k] Λ)} (φ : N ⟶ N') :
    letI := f.hom.toRingHom.toAlgebra
    haveI := IsScalarTower.of_algHom f.hom
    ((moduleCatBaseChange Λ f).map φ).hom = CoefficientBaseChange.map k Λ S φ.hom :=
  rfl

/-- The tensor `s ⊗ n` as an element of the base change `(moduleCatBaseChange Λ f).obj N`. Its
type is the carrier of the base-change object rather than `S ⊗[R] N`, so that the evaluation
lemmas of the base-change functor and of its comparisons rewrite morphisms applied to it. -/
noncomputable def moduleCatBaseChangeTmul (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)}
    (s : S) (n : N) : (moduleCatBaseChange Λ f).obj N :=
  letI := f.hom.toRingHom.toAlgebra
  s ⊗ₜ[R] n

lemma moduleCatBaseChangeTmul_def (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)} (s : S) (n : N) :
    letI := f.hom.toRingHom.toAlgebra
    moduleCatBaseChangeTmul Λ f s n = s ⊗ₜ[R] n :=
  (rfl)

@[simp]
lemma moduleCatBaseChangeTmul_add_left (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)} (s s' : S)
    (n : N) :
    moduleCatBaseChangeTmul Λ f (s + s') n =
      moduleCatBaseChangeTmul Λ f s n + moduleCatBaseChangeTmul Λ f s' n := by
  let _ := f.hom.toRingHom.toAlgebra
  exact TensorProduct.add_tmul s s' n

@[simp]
lemma moduleCatBaseChangeTmul_add_right (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)} (s : S)
    (n n' : N) :
    moduleCatBaseChangeTmul Λ f s (n + n') =
      moduleCatBaseChangeTmul Λ f s n + moduleCatBaseChangeTmul Λ f s n' := by
  let _ := f.hom.toRingHom.toAlgebra
  exact TensorProduct.tmul_add s n n'

@[simp]
lemma moduleCatBaseChangeTmul_zero_left (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)} (n : N) :
    moduleCatBaseChangeTmul Λ f 0 n = 0 := by
  let _ := f.hom.toRingHom.toAlgebra
  exact TensorProduct.zero_tmul S n

@[simp]
lemma moduleCatBaseChangeTmul_zero_right (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)} (s : S) :
    moduleCatBaseChangeTmul Λ f s (0 : N) = 0 := by
  let _ := f.hom.toRingHom.toAlgebra
  exact TensorProduct.tmul_zero N s

/-- A scalar of `R` moves across the tensor through `f`: `(f r * s) ⊗ n = s ⊗ (r • n)`. -/
lemma moduleCatBaseChangeTmul_smul (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)} (r : R) (s : S)
    (n : N) :
    moduleCatBaseChangeTmul Λ f (f.hom r * s) n = moduleCatBaseChangeTmul Λ f s (r • n) := by
  let _ := f.hom.toRingHom.toAlgebra
  -- For the algebra structure `f.hom.toRingHom.toAlgebra`, `r • s` is `f r * s`.
  exact TensorProduct.smul_tmul r s n

/-- Induction on elements of a base change: a property of the elements of
`(moduleCatBaseChange Λ f).obj N` holds if it holds for the tensors
`moduleCatBaseChangeTmul Λ f s n` and is closed under addition. -/
@[elab_as_elim]
lemma moduleCatBaseChange_obj_inductionOn (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)}
    {motive : (moduleCatBaseChange Λ f).obj N → Prop} (x : (moduleCatBaseChange Λ f).obj N)
    (tmul : ∀ (s : S) (n : N), motive (moduleCatBaseChangeTmul Λ f s n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  let _ := f.hom.toRingHom.toAlgebra
  exact TensorProduct.inductionOn x tmul add

/-- The action of `S ⊗[k] Λ` on the base change: `(s ⊗ l) • (s' ⊗ n) = (s * s') ⊗ ((1 ⊗ l) • n)`. -/
@[simp]
lemma tmul_smul_moduleCatBaseChangeTmul (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)} (s s' : S)
    (l : Λ) (n : N) :
    (s ⊗ₜ[k] l) • moduleCatBaseChangeTmul Λ f s' n =
      moduleCatBaseChangeTmul Λ f (s * s') (((1 : R) ⊗ₜ[k] l) • n) := by
  let _ := f.hom.toRingHom.toAlgebra
  have _ := IsScalarTower.of_algHom f.hom
  exact CoefficientBaseChange.tmul_smul_tmul s s' l n

@[simp]
lemma moduleCatBaseChange_map_hom_tmul (f : R ⟶ S) {N N' : ModuleCat.{u} (R ⊗[k] Λ)}
    (φ : N ⟶ N') (s : S) (n : N) :
    ((moduleCatBaseChange Λ f).map φ).hom (moduleCatBaseChangeTmul Λ f s n) =
      moduleCatBaseChangeTmul Λ f s (φ.hom n) := by
  let _ := f.hom.toRingHom.toAlgebra
  have _ := IsScalarTower.of_algHom f.hom
  exact CoefficientBaseChange.map_tmul _ _ _

/-- A morphism out of a base change is determined by its values on the tensors `1 ⊗ n`. -/
lemma moduleCatBaseChange_hom_ext (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)}
    {P : ModuleCat.{u} (S ⊗[k] Λ)} {φ ψ : (moduleCatBaseChange Λ f).obj N ⟶ P}
    (h : ∀ n : N,
      φ.hom (moduleCatBaseChangeTmul Λ f 1 n) = ψ.hom (moduleCatBaseChangeTmul Λ f 1 n)) :
    φ = ψ := by
  let _ := f.hom.toRingHom.toAlgebra
  have _ := IsScalarTower.of_algHom f.hom
  exact ModuleCat.hom_ext (CoefficientBaseChange.hom_ext h)

/-- The base-change functor is additive. -/
instance (f : R ⟶ S) : (moduleCatBaseChange Λ f).Additive where
  map_add {_ _ _ _} := by
    let _ := f.hom.toRingHom.toAlgebra
    have _ := IsScalarTower.of_algHom f.hom
    exact ModuleCat.hom_ext (CoefficientBaseChange.map_add _ _)

/-- Base change is semilinear along `f` on morphisms: it sends `r • φ` to `f r • ` its image of
`φ`, for the `R`-linear structure of `ModuleCat (R ⊗[k] Λ)` and the `S`-linear structure of
`ModuleCat (S ⊗[k] Λ)`. -/
@[simp]
lemma moduleCatBaseChange_map_smul (f : R ⟶ S) {N N' : ModuleCat.{u} (R ⊗[k] Λ)} (r : R)
    (φ : N ⟶ N') :
    (moduleCatBaseChange Λ f).map (r • φ) = f.hom r • (moduleCatBaseChange Λ f).map φ := by
  let _ := f.hom.toRingHom.toAlgebra
  have _ := IsScalarTower.of_algHom f.hom
  refine ModuleCat.hom_ext ?_
  rw [ModuleCat.hom_smul, moduleCatBaseChange_map_hom, moduleCatBaseChange_map_hom,
    ModuleCat.hom_smul, CoefficientBaseChange.map_smul]
  -- `CoefficientBaseChange.map_smul` scales by `algebraMap R S r = f r` through the `S`-module
  -- structure of `S ⊗[R] N'`, while the `S`-linear structure of `ModuleCat (S ⊗[k] Λ)` scales
  -- through `algebraMap S (S ⊗[k] Λ)`; the two actions agree by `algebraMap_smul`.
  exact LinearMap.ext fun x ↦
    (algebraMap_smul (S ⊗[k] Λ) (f.hom r) (CoefficientBaseChange.map k Λ S φ.hom x)).symm

/-- An element of `R ⊗[k] Λ` acts on a base change through its image in `S ⊗[k] Λ`:
`(f ⊗ id) z • (s ⊗ n) = s ⊗ (z • n)`. -/
lemma tensorProductMap_smul_moduleCatBaseChangeTmul (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)}
    (z : R ⊗[k] Λ) (s : S) (n : N) :
    Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) z • moduleCatBaseChangeTmul Λ f s n =
      moduleCatBaseChangeTmul Λ f s (z • n) := by
  induction z using TensorProduct.inductionOn with
  | tmul r l =>
    -- `f r ⊗ l` acts by `s ⊗ ((1 ⊗ l) • n) ↦ s ⊗ (r • (1 ⊗ l) • n)`, and `r • (1 ⊗ l) = r ⊗ l`.
    simp [moduleCatBaseChangeTmul_smul, ← smul_assoc, TensorProduct.smul_tmul']
  | add z z' hz hz' => rw [map_add, add_smul, add_smul, hz, hz', moduleCatBaseChangeTmul_add_right]

/-- The algebra map `R ⊗[k] Λ → T ⊗[k] Λ` induced by a composite `f ≫ g` is the composite of
the algebra maps induced by `f` and `g`. -/
lemma tensorProductMap_comp_apply {T : CommAlgCat.{u} k} {f : R ⟶ S} {g : S ⟶ T} {fg : R ⟶ T}
    (hfg : f ≫ g = fg) (x : R ⊗[k] Λ) :
    Algebra.TensorProduct.map fg.hom (AlgHom.id k Λ) x =
      Algebra.TensorProduct.map g.hom (AlgHom.id k Λ)
        (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x) := by
  subst hfg
  rw [hom_comp]
  exact DFunLike.congr_fun
    (Algebra.TensorProduct.map_comp g.hom f.hom (AlgHom.id k Λ) (AlgHom.id k Λ)) x

/-- The scalars of `S` act on a base change by multiplication in the first factor. -/
lemma algebraMap_smul_moduleCatBaseChangeTmul (f : R ⟶ S) {N : ModuleCat.{u} (R ⊗[k] Λ)}
    (s s' : S) (n : N) :
    algebraMap S (S ⊗[k] Λ) s • moduleCatBaseChangeTmul Λ f s' n =
      moduleCatBaseChangeTmul Λ f (s * s') n := by
  simp [Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.one_def]

/-- The `Λ`-module underlying a module over `R ⊗[k] Λ`: restriction of scalars along `l ↦ 1 ⊗ l`,
which forgets the action of the coefficients `R`. -/
noncomputable abbrev forgetCoefficients (R : CommAlgCat.{u} k) :
    ModuleCat.{u} (R ⊗[k] Λ) ⥤ ModuleCat.{u} Λ :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom

/-- An element `l` of `Λ` acts on the underlying `Λ`-module of `N` as `1 ⊗ l` acts on `N`. -/
lemma forgetCoefficients_smul_def (N : ModuleCat.{u} (R ⊗[k] Λ)) (l : Λ) (n : N) :
    l • (show (forgetCoefficients Λ R).obj N from n) = ((1 : R) ⊗ₜ[k] l) • n :=
  ModuleCat.restrictScalars.smul_def' _ l n

/-- A constant `t` of `k` acts on the underlying `Λ`-module as it acts through `R`. -/
lemma forgetCoefficients_algebraMap_smul (N : ModuleCat.{u} (R ⊗[k] Λ)) (t : k) (n : N) :
    algebraMap k Λ t • (show (forgetCoefficients Λ R).obj N from n) = algebraMap k R t • n := by
  rw [forgetCoefficients_smul_def, ← algebraMap_smul (R ⊗[k] Λ) (algebraMap k R t) n,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    Algebra.TensorProduct.tmul_one_eq_one_tmul]

/-- Multiplication by `r` in `R`, as a map of the underlying `Λ`-modules, sends `n` to `r • n`. -/
lemma forgetCoefficients_map_smul_id_hom_apply (N : ModuleCat.{u} (R ⊗[k] Λ)) (r : R) (n : N) :
    ((forgetCoefficients Λ R).map (r • 𝟙 N)).hom n = r • n :=
  have hn : (r • 𝟙 N).hom n = r • n := by simp
  (ModuleCat.restrictScalars.map_apply
    (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom (r • 𝟙 N) n).trans hn

/-- A `Λ`-linear map between the underlying `Λ`-modules of modules over `R ⊗[k] Λ` and `S ⊗[k] Λ`
commutes with the actions of the elements `1 ⊗ l`. -/
lemma forgetCoefficients_hom_one_tmul_smul {N : ModuleCat.{u} (R ⊗[k] Λ)}
    {P : ModuleCat.{u} (S ⊗[k] Λ)}
    (g : (forgetCoefficients Λ R).obj N ⟶ (forgetCoefficients Λ S).obj P) (l : Λ) (n : N) :
    g.hom (((1 : R) ⊗ₜ[k] l) • n) = ((1 : S) ⊗ₜ[k] l) • (show P from g.hom n) :=
  (congrArg g.hom (forgetCoefficients_smul_def Λ N l n).symm).trans
    ((g.hom.map_smul l n).trans (forgetCoefficients_smul_def Λ P l (g.hom n)))

/-- The component of `moduleCatBaseChangeUnit` at `N`. -/
private noncomputable def moduleCatBaseChangeUnitApp (f : R ⟶ S) (N : ModuleCat.{u} (R ⊗[k] Λ)) :
    (forgetCoefficients Λ R).obj N ⟶
      (forgetCoefficients Λ S).obj ((moduleCatBaseChange Λ f).obj N) :=
  ModuleCat.ofHom
    (X := (forgetCoefficients Λ R).obj N)
    (Y := (forgetCoefficients Λ S).obj ((moduleCatBaseChange Λ f).obj N))
    { toFun n := moduleCatBaseChangeTmul Λ f 1 (N := N) n
      map_add' := moduleCatBaseChangeTmul_add_right Λ f 1
      map_smul' l n :=
        (congrArg (moduleCatBaseChangeTmul Λ f 1) (forgetCoefficients_smul_def Λ N l n)).trans
          (((tmul_smul_moduleCatBaseChangeTmul Λ f 1 1 l (N := N) n).trans
            (congrArg (moduleCatBaseChangeTmul Λ f · _) (one_mul 1))).symm.trans
              (forgetCoefficients_smul_def Λ ((moduleCatBaseChange Λ f).obj N) l _).symm) }

private lemma moduleCatBaseChangeUnitApp_hom_apply (f : R ⟶ S) (N : ModuleCat.{u} (R ⊗[k] Λ))
    (n : N) : (moduleCatBaseChangeUnitApp Λ f N).hom n = moduleCatBaseChangeTmul Λ f 1 n :=
  rfl

/-- The `Λ`-linear maps `n ↦ 1 ⊗ n` from `N` to its base change along `f : R ⟶ S`, natural in the
module `N` over `R ⊗[k] Λ`. -/
noncomputable def moduleCatBaseChangeUnit (f : R ⟶ S) :
    forgetCoefficients Λ R ⟶ moduleCatBaseChange Λ f ⋙ forgetCoefficients Λ S where
  app := moduleCatBaseChangeUnitApp Λ f
  naturality N N' φ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
    have h₁ : (moduleCatBaseChangeUnitApp Λ f N').hom
        (((forgetCoefficients Λ R).map φ).hom n) = moduleCatBaseChangeTmul Λ f 1 (φ.hom n) :=
      (moduleCatBaseChangeUnitApp_hom_apply Λ f N' _).trans
        (congrArg (moduleCatBaseChangeTmul Λ f 1) (ModuleCat.restrictScalars.map_apply _ φ n))
    have h₂ : ((forgetCoefficients Λ S).map ((moduleCatBaseChange Λ f).map φ)).hom
        ((moduleCatBaseChangeUnitApp Λ f N).hom n) = moduleCatBaseChangeTmul Λ f 1 (φ.hom n) :=
      (ModuleCat.restrictScalars.map_apply _ ((moduleCatBaseChange Λ f).map φ) _).trans
        ((congrArg ((moduleCatBaseChange Λ f).map φ).hom
          (moduleCatBaseChangeUnitApp_hom_apply Λ f N n)).trans
            (moduleCatBaseChange_map_hom_tmul Λ f φ 1 n))
    exact h₁.trans h₂.symm

/-- The unit of base change sends `n` to `1 ⊗ n`.

Not a simp lemma: `simp` first rewrites the objects `(F ⋙ G).obj Y` in the types of the linear maps
to `G.obj (F.obj N)`, after which the left-hand side no longer matches. -/
lemma moduleCatBaseChangeUnit_app_hom_apply (f : R ⟶ S) (N : ModuleCat.{u} (R ⊗[k] Λ)) (n : N) :
    ((moduleCatBaseChangeUnit Λ f).app N).hom n = moduleCatBaseChangeTmul Λ f 1 n :=
  (rfl)

/-- Along a surjection `f : R ⟶ S`, every element of the base change is of the form `1 ⊗ n`. -/
lemma moduleCatBaseChangeTmul_one_surjective {f : R ⟶ S} (hf : Function.Surjective f.hom)
    (N : ModuleCat.{u} (R ⊗[k] Λ)) :
    Function.Surjective (moduleCatBaseChangeTmul Λ f 1 (N := N)) := by
  let := f.hom.toRingHom.toAlgebra
  simp only [Function.Surjective, moduleCatBaseChangeTmul_def]
  exact TensorProduct.mk_surjective R N S (by rwa [RingHom.algebraMap_toAlgebra])

/-- Along a surjection `f : R ⟶ S` whose kernel is generated by `e`, the tensor `1 ⊗ n` vanishes
exactly when `n` is a multiple of `e`. -/
lemma moduleCatBaseChangeTmul_one_eq_zero_iff {f : R ⟶ S} (hf : Function.Surjective f.hom)
    {e : R} (he : ∀ r, f.hom r = 0 ↔ e ∣ r) {N : ModuleCat.{u} (R ⊗[k] Λ)} (n : N) :
    moduleCatBaseChangeTmul Λ f 1 n = 0 ↔ ∃ x : N, e • x = n := by
  let := f.hom.toRingHom.toAlgebra
  have h := TensorProduct.ker_mk_one_of_surjective (M := N) (S := S) hf
  have hker : RingHom.ker (algebraMap R S) = Ideal.span {e} := by
    ext r
    rw [RingHom.mem_ker, RingHom.algebraMap_toAlgebra, Ideal.mem_span_singleton, ← he]
    simp
  rw [hker, Submodule.ideal_span_singleton_smul] at h
  have hn := SetLike.ext_iff.1 h n
  simp only [LinearMap.mem_ker, TensorProduct.mk_apply, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and] at hn
  rw [moduleCatBaseChangeTmul_def]
  exact hn

/-- Along a surjection `f : R ⟶ S`, the unit `n ↦ 1 ⊗ n` is an epimorphism. -/
lemma epi_moduleCatBaseChangeUnit_app {f : R ⟶ S} (hf : Function.Surjective f.hom)
    (N : ModuleCat.{u} (R ⊗[k] Λ)) : Epi ((moduleCatBaseChangeUnit Λ f).app N) :=
  (ModuleCat.epi_iff_surjective _).2 fun x ↦
    let ⟨n, hn⟩ := moduleCatBaseChangeTmul_one_surjective Λ hf N x
    ⟨n, (moduleCatBaseChangeUnit_app_hom_apply Λ f N n).trans hn⟩

/-- If `f e = 0`, the unit `n ↦ 1 ⊗ n` along `f : R ⟶ S` kills the multiples of `e`. -/
lemma map_smul_id_comp_moduleCatBaseChangeUnit_app {f : R ⟶ S} {e : R} (he : f.hom e = 0)
    (N : ModuleCat.{u} (R ⊗[k] Λ)) :
    (forgetCoefficients Λ R).map (e • 𝟙 N) ≫ (moduleCatBaseChangeUnit Λ f).app N = 0 := by
  rw [NatTrans.naturality, Functor.comp_map, moduleCatBaseChange_map_smul, he, zero_smul,
    Functor.map_zero, comp_zero]

/-- Along a surjection `f : R ⟶ S` whose kernel is generated by `e`, the kernel of the unit
`n ↦ 1 ⊗ n` is the image of multiplication by `e`. -/
lemma exact_moduleCatBaseChangeUnit_app {f : R ⟶ S} (hf : Function.Surjective f.hom) {e : R}
    (he : ∀ r, f.hom r = 0 ↔ e ∣ r) (N : ModuleCat.{u} (R ⊗[k] Λ)) :
    (ShortComplex.mk _ _
      (map_smul_id_comp_moduleCatBaseChangeUnit_app Λ ((he e).2 dvd_rfl) N)).Exact := by
  refine (ShortComplex.moduleCat_exact_iff _).2 fun n hn ↦ ?_
  obtain ⟨x, hx⟩ := (moduleCatBaseChangeTmul_one_eq_zero_iff Λ hf he n).1
    ((moduleCatBaseChangeUnit_app_hom_apply Λ f N n).symm.trans hn)
  exact ⟨x, (forgetCoefficients_map_smul_id_hom_apply Λ N e x).trans hx⟩

end Functor

section Comparison

variable (R : CommAlgCat.{u} k)

/-- The base change along `𝟙 R` is isomorphic to the identity functor, by `r ⊗ n ↦ r • n`
(`TauCeti.CoefficientBaseChange.lid`). -/
noncomputable def moduleCatBaseChangeId : moduleCatBaseChange Λ (𝟙 R) ≅ 𝟭 _ :=
  -- The `R`-algebra structure on `R` given by `𝟙 R` unfolds to `Algebra.id`, so base change
  -- along `𝟙 R` is `R ⊗[R] N` with its standard module structures.
  NatIso.ofComponents (fun N ↦ (CoefficientBaseChange.lid k Λ R N).toModuleIso) fun φ ↦
    moduleCatBaseChange_hom_ext Λ (𝟙 R) fun n ↦ by
      -- Both sides are `1 • φ n`. The components `(lid _).toModuleIso` are morphisms between
      -- `ModuleCat.of _ (R ⊗[R] _)` and `_`, whereas the naturality square types them out of
      -- `(moduleCatBaseChange Λ (𝟙 R)).obj _`, which is `ModuleCat.of _ (R ⊗[R] _)` only after
      -- unfolding `moduleCatBaseChange`. Rewriting with `LinearEquiv.toModuleIso_hom` therefore
      -- produces a goal that is not type-correct at implicit transparency, as in
      -- `moduleCatBaseChangeComp`. Restate the square as the underlying linear maps
      -- (`moduleCatBaseChange_map_hom`) applied to `1 ⊗ n`.
      change CoefficientBaseChange.lid k Λ R _ (CoefficientBaseChange.map k Λ R φ.hom (1 ⊗ₜ n)) =
        φ.hom (CoefficientBaseChange.lid k Λ R _ (1 ⊗ₜ n))
      rw [CoefficientBaseChange.map_tmul, CoefficientBaseChange.lid_tmul,
        CoefficientBaseChange.lid_tmul, one_smul, one_smul]

/-- The unit comparison sends `r ⊗ n` to `r • n`.

Not a simp lemma: `simp` first rewrites `(𝟭 _).obj N` to `N` in the types of
the linear maps (`Functor.id_obj`), after which the left-hand side no longer matches. -/
lemma moduleCatBaseChangeId_hom_app_hom_tmul (N : ModuleCat.{u} (R ⊗[k] Λ)) (r : R) (n : N) :
    ((moduleCatBaseChangeId Λ R).hom.app N).hom (moduleCatBaseChangeTmul Λ (𝟙 R) r n) = r • n :=
  CoefficientBaseChange.lid_tmul r n

/-- The inverse unit comparison sends `n` to `1 ⊗ n`.

Not a simp lemma: `simp` first rewrites `(𝟭 _).obj N` to `N` in the types of
the linear maps (`Functor.id_obj`), after which the left-hand side no longer matches. -/
lemma moduleCatBaseChangeId_inv_app_hom_apply (N : ModuleCat.{u} (R ⊗[k] Λ)) (n : N) :
    ((moduleCatBaseChangeId Λ R).inv.app N).hom n = moduleCatBaseChangeTmul Λ (𝟙 R) 1 n :=
  CoefficientBaseChange.lid_symm_apply n

variable {R} {S T : CommAlgCat.{u} k}

/-- The base change along a composite `fg = f ≫ g` is isomorphic to the composite of the base
changes, by `t ⊗ n ↦ t ⊗ (1 ⊗ n)`, the inverse of
`TauCeti.CoefficientBaseChange.cancelBaseChange`. The composite is given as an arbitrary `fg`
with `f ≫ g = fg`, so that the comparison applies to composites that agree only
propositionally. -/
noncomputable def moduleCatBaseChangeComp (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T)
    (h : f ≫ g = fg) :
    moduleCatBaseChange Λ fg ≅ moduleCatBaseChange Λ f ⋙ moduleCatBaseChange Λ g :=
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := fg.hom.toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom f.hom
  haveI := IsScalarTower.of_algHom g.hom
  haveI := IsScalarTower.of_algHom fg.hom
  haveI := isScalarTower_toAlgebra_of_comp f g fg h
  NatIso.ofComponents
    (fun N ↦ (CoefficientBaseChange.cancelBaseChange k Λ T
      (LinearEquiv.refl (S ⊗[k] Λ) ((moduleCatBaseChange Λ f).obj N))).symm.toModuleIso)
    fun {N N'} φ ↦ moduleCatBaseChange_hom_ext Λ fg fun n ↦ by
      -- Naturality is an equation of composites in `ModuleCat` whose carriers
      -- `(moduleCatBaseChange Λ _).obj _` are `_ ⊗[_] _` only after unfolding
      -- `moduleCatBaseChange`. The goal is not type-correct at implicit transparency, so
      -- `ModuleCat.hom_comp` and `LinearEquiv.toModuleIso_hom` do not fire under `rw` or
      -- `dsimp`. Restate it as the underlying linear maps (`moduleCatBaseChange_map_hom`) of
      -- both composites applied to `1 ⊗ n`.
      change (CoefficientBaseChange.cancelBaseChange k Λ T
          (LinearEquiv.refl (S ⊗[k] Λ) ((moduleCatBaseChange Λ f).obj N'))).symm
          (CoefficientBaseChange.map k Λ T φ.hom (1 ⊗ₜ n)) =
        CoefficientBaseChange.map k Λ T ((moduleCatBaseChange Λ f).map φ).hom
          ((CoefficientBaseChange.cancelBaseChange k Λ T
            (LinearEquiv.refl (S ⊗[k] Λ) ((moduleCatBaseChange Λ f).obj N))).symm (1 ⊗ₜ n))
      have e (P : ModuleCat.{u} (R ⊗[k] Λ)) (t : T) (p : P) :=
        CoefficientBaseChange.cancelBaseChange_symm_tmul (k := k) (Λ := Λ) T
          (LinearEquiv.refl (S ⊗[k] Λ) ((moduleCatBaseChange Λ f).obj P)) t p
      rw [CoefficientBaseChange.map_tmul, e, e, CoefficientBaseChange.map_tmul]
      -- Both sides are `1 ⊗ x` with `x` in `(moduleCatBaseChange Λ f).obj N'`, wrapped in
      -- `LinearEquiv.refl`: `x = 1 ⊗ φ n` on the left, and the image of `1 ⊗ n` under
      -- `(moduleCatBaseChange Λ f).map φ` on the right. The raw tensors `1 ⊗ₜ[R] _` are
      -- `moduleCatBaseChangeTmul Λ f 1 _` by definition (`moduleCatBaseChangeTmul_def`) and
      -- `LinearEquiv.refl` is the identity, so the inner equation is
      -- `moduleCatBaseChange_map_hom_tmul`, used up to these two unfoldings. They are not
      -- available to `rw` or `simp` (`LinearEquiv.refl_apply`): `LinearEquiv.refl` is typed on
      -- the carrier of the base-change object and its argument on `S ⊗[R] _`, so the goal is
      -- not type-correct at implicit transparency.
      exact congrArg (TensorProduct.tmul S (1 : T))
        (moduleCatBaseChange_map_hom_tmul Λ f φ 1 n).symm

/-- The composition comparison sends `t ⊗ n` to `t ⊗ (1 ⊗ n)`.

Not a simp lemma: `simp` first rewrites `(F ⋙ G).obj N` to `G.obj (F.obj N)` in the
types of the linear maps (`Functor.comp_obj`), after which the left-hand side no longer
matches. -/
lemma moduleCatBaseChangeComp_hom_app_hom_tmul (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T)
    (h : f ≫ g = fg) (N : ModuleCat.{u} (R ⊗[k] Λ)) (t : T) (n : N) :
    ((moduleCatBaseChangeComp Λ f g fg h).hom.app N).hom (moduleCatBaseChangeTmul Λ fg t n) =
      moduleCatBaseChangeTmul Λ g t (moduleCatBaseChangeTmul Λ f 1 n) := by
  let _ := f.hom.toRingHom.toAlgebra
  let _ := g.hom.toRingHom.toAlgebra
  let _ := fg.hom.toRingHom.toAlgebra
  have _ := IsScalarTower.of_algHom f.hom
  have _ := IsScalarTower.of_algHom g.hom
  have _ := IsScalarTower.of_algHom fg.hom
  have _ := isScalarTower_toAlgebra_of_comp f g fg h
  exact CoefficientBaseChange.cancelBaseChange_symm_tmul T
    (LinearEquiv.refl (S ⊗[k] Λ) ((moduleCatBaseChange Λ f).obj N)) t n

/-- The inverse composition comparison sends `t ⊗ (s ⊗ n)` to `(g s * t) ⊗ n`.

Not a simp lemma: `simp` first rewrites `(F ⋙ G).obj N` to `G.obj (F.obj N)` in the
types of the linear maps (`Functor.comp_obj`), after which the left-hand side no longer
matches. -/
lemma moduleCatBaseChangeComp_inv_app_hom_tmul (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T)
    (h : f ≫ g = fg) (N : ModuleCat.{u} (R ⊗[k] Λ)) (t : T) (s : S) (n : N) :
    ((moduleCatBaseChangeComp Λ f g fg h).inv.app N).hom
        (moduleCatBaseChangeTmul Λ g t (moduleCatBaseChangeTmul Λ f s n)) =
      moduleCatBaseChangeTmul Λ fg (g.hom s * t) n := by
  let _ := f.hom.toRingHom.toAlgebra
  let _ := g.hom.toRingHom.toAlgebra
  let _ := fg.hom.toRingHom.toAlgebra
  have _ := IsScalarTower.of_algHom f.hom
  have _ := IsScalarTower.of_algHom g.hom
  have _ := IsScalarTower.of_algHom fg.hom
  have _ := isScalarTower_toAlgebra_of_comp f g fg h
  exact CoefficientBaseChange.cancelBaseChange_tmul T
    (LinearEquiv.refl (S ⊗[k] Λ) ((moduleCatBaseChange Λ f).obj N)) t s n

section Section

variable {f : R ⟶ S} {s : S ⟶ R} (hs : s ≫ f = 𝟙 S)

/-- The base change along `f : R ⟶ S` of the constant family `R ⊗[S] N` along a section `s` of `f`
is `N`, naturally in `N`. -/
noncomputable def constantReductionIso :
    moduleCatBaseChange Λ s ⋙ moduleCatBaseChange Λ f ≅ 𝟭 (ModuleCat.{u} (S ⊗[k] Λ)) :=
  (moduleCatBaseChangeComp Λ s f (𝟙 S) hs).symm ≪≫ moduleCatBaseChangeId Λ S

variable (N : ModuleCat.{u} (S ⊗[k] Λ))

/-- The base change of a constant family is identified with `N` by `t ⊗ (r ⊗ n) ↦ (f r * t) • n`.

Not a simp lemma, for the same reason as `moduleCatBaseChangeComp_inv_app_hom_tmul`. -/
lemma constantReductionIso_hom_app_hom_tmul (t : S) (r : R) (n : N) :
    ((constantReductionIso Λ hs).hom.app N).hom
        (moduleCatBaseChangeTmul Λ f t (moduleCatBaseChangeTmul Λ s r n)) = (f.hom r * t) • n := by
  rw [constantReductionIso, Iso.trans_hom, NatTrans.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  exact (congrArg ((moduleCatBaseChangeId Λ S).hom.app N).hom
    (moduleCatBaseChangeComp_inv_app_hom_tmul Λ s f (𝟙 S) hs N t r n)).trans
      (moduleCatBaseChangeId_hom_app_hom_tmul Λ S N _ n)

/-- The inverse identification sends `n` to `1 ⊗ (1 ⊗ n)`.

Not a simp lemma, for the same reason as `moduleCatBaseChangeId_inv_app_hom_apply`. -/
lemma constantReductionIso_inv_app_hom_apply (n : N) :
    ((constantReductionIso Λ hs).inv.app N).hom n =
      moduleCatBaseChangeTmul Λ f 1 (moduleCatBaseChangeTmul Λ s 1 n) := by
  rw [constantReductionIso, Iso.trans_inv, NatTrans.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  exact (congrArg ((moduleCatBaseChangeComp Λ s f (𝟙 S) hs).hom.app N).hom
    (moduleCatBaseChangeId_inv_app_hom_apply Λ S N n)).trans
      (moduleCatBaseChangeComp_hom_app_hom_tmul Λ s f (𝟙 S) hs N 1 n)

/-- The map `n ↦ 1 ⊗ n` into a constant family is a section of the unit of base change along `f`, up
to the identification of the base change with `N`. -/
@[reassoc]
lemma moduleCatBaseChangeUnit_app_comp_moduleCatBaseChangeUnit_app_of_section :
    (moduleCatBaseChangeUnit Λ s).app N ≫
      (moduleCatBaseChangeUnit Λ f).app ((moduleCatBaseChange Λ s).obj N) =
        (forgetCoefficients Λ S).map ((constantReductionIso Λ hs).inv.app N) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun n ↦ ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact ((congrArg ((moduleCatBaseChangeUnit Λ f).app _).hom
    (moduleCatBaseChangeUnit_app_hom_apply Λ s N n)).trans
      (moduleCatBaseChangeUnit_app_hom_apply Λ f _ _)).trans
        ((constantReductionIso_inv_app_hom_apply Λ hs N n).symm.trans
          (ModuleCat.restrictScalars.map_apply _ ((constantReductionIso Λ hs).inv.app N) n).symm)

include hs in
/-- If a module `Y` over `R ⊗[k] Λ` is isomorphic to the constant family `R ⊗[S] N` along a section
of `f : R ⟶ S`, then the unit `y ↦ 1 ⊗ y` from `Y` to its base change along `f` has a `Λ`-linear
section. -/
lemma exists_comp_moduleCatBaseChangeUnit_app_eq_id_of_iso {N : ModuleCat.{u} (S ⊗[k] Λ)}
    {Y : ModuleCat.{u} (R ⊗[k] Λ)} (i : (moduleCatBaseChange Λ s).obj N ≅ Y) :
    ∃ σ : (forgetCoefficients Λ S).obj ((moduleCatBaseChange Λ f).obj Y) ⟶
        (forgetCoefficients Λ R).obj Y, σ ≫ (moduleCatBaseChangeUnit Λ f).app Y = 𝟙 _ := by
  refine ⟨(forgetCoefficients Λ S).map ((moduleCatBaseChange Λ f).map i.inv ≫
    (constantReductionIso Λ hs).hom.app N) ≫ (moduleCatBaseChangeUnit Λ s).app N ≫
      (forgetCoefficients Λ R).map i.hom, ?_⟩
  have hi : (forgetCoefficients Λ R).map i.hom ≫ (moduleCatBaseChangeUnit Λ f).app Y =
      (moduleCatBaseChangeUnit Λ f).app _ ≫
        (forgetCoefficients Λ S).map ((moduleCatBaseChange Λ f).map i.hom) :=
    (moduleCatBaseChangeUnit Λ f).naturality i.hom
  rw [Category.assoc, Category.assoc, hi,
    moduleCatBaseChangeUnit_app_comp_moduleCatBaseChangeUnit_app_of_section_assoc Λ hs N,
    ← Functor.map_comp, ← Functor.map_comp]
  simp [← Functor.map_comp]

end Section

/-- The composition comparisons are associative: the two composites of composition comparisons
from the base change along `fgh` to the base change along `h` of the base change along `g` of the
base change along `f` agree. -/
lemma moduleCatBaseChangeComp_associativity {U : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (h : T ⟶ U) (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (N : ModuleCat.{u} (R ⊗[k] Λ)) :
    (moduleCatBaseChangeComp Λ fg h fgh hfgh).hom.app N ≫
        (moduleCatBaseChange Λ h).map ((moduleCatBaseChangeComp Λ f g fg hfg).hom.app N) =
      (moduleCatBaseChangeComp Λ f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app N ≫
        (moduleCatBaseChangeComp Λ g h gh hgh).hom.app ((moduleCatBaseChange Λ f).obj N) :=
  -- Both sides send `1 ⊗ n` to `1 ⊗ (1 ⊗ (1 ⊗ n))`. `simp` would first rewrite the objects
  -- `(F ⋙ G).obj N` in the types of the linear maps to `G.obj (F.obj N)`, after which the
  -- evaluation lemmas of the comparisons no longer match, so the composites are evaluated by `rw`.
  moduleCatBaseChange_hom_ext Λ fgh fun n ↦ by
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      moduleCatBaseChangeComp_hom_app_hom_tmul, moduleCatBaseChange_map_hom_tmul,
      moduleCatBaseChangeComp_hom_app_hom_tmul, moduleCatBaseChangeComp_hom_app_hom_tmul,
      moduleCatBaseChangeComp_hom_app_hom_tmul]

/-- The left unit law of the comparisons: the composition comparison for `𝟙 R ≫ f = f`,
followed by the base change along `f` of the unit comparison for `R`, is the identity of
`S ⊗[R] N`. -/
lemma moduleCatBaseChangeComp_left_unitality (f : R ⟶ S)
    (N : ModuleCat.{u} (R ⊗[k] Λ)) :
    (moduleCatBaseChangeComp Λ (𝟙 R) f f (Category.id_comp f)).hom.app N ≫
      (moduleCatBaseChange Λ f).map ((moduleCatBaseChangeId Λ R).hom.app N) = 𝟙 _ :=
  -- Both sides send `1 ⊗ n` to `1 ⊗ (1 • n)`; as in `moduleCatBaseChangeComp_associativity`,
  -- the composite is evaluated by `rw`.
  moduleCatBaseChange_hom_ext Λ f fun n ↦ by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, moduleCatBaseChangeComp_hom_app_hom_tmul,
      moduleCatBaseChange_map_hom_tmul, moduleCatBaseChangeId_hom_app_hom_tmul, one_smul,
      ModuleCat.hom_id, LinearMap.id_apply]

/-- The right unit law of the comparisons: the composition comparison for `f ≫ 𝟙 S = f`,
followed by the unit comparison for `S` at `S ⊗[R] N`, is the identity of `S ⊗[R] N`. -/
lemma moduleCatBaseChangeComp_right_unitality (f : R ⟶ S)
    (N : ModuleCat.{u} (R ⊗[k] Λ)) :
    (moduleCatBaseChangeComp Λ f (𝟙 S) f (Category.comp_id f)).hom.app N ≫
      (moduleCatBaseChangeId Λ S).hom.app ((moduleCatBaseChange Λ f).obj N) = 𝟙 _ :=
  -- Both sides send `1 ⊗ n` to `1 • (1 ⊗ n)`; as in `moduleCatBaseChangeComp_associativity`,
  -- the composite is evaluated by `rw`.
  moduleCatBaseChange_hom_ext Λ f fun n ↦ by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, moduleCatBaseChangeComp_hom_app_hom_tmul,
      moduleCatBaseChangeId_hom_app_hom_tmul, one_smul, ModuleCat.hom_id, LinearMap.id_apply]

end Comparison

variable (k) in
/-- The modules over `Λ` with coefficients in the commutative `k`-algebras, as a pseudofunctor
`LocallyDiscrete (CommAlgCat k) ⥤ᵖ Cat`: `R ↦ ModuleCat (R ⊗[k] Λ)`, with the base-change
functors `CommAlgCat.moduleCatBaseChange Λ f` and the comparisons
`CommAlgCat.moduleCatBaseChangeId` and `CommAlgCat.moduleCatBaseChangeComp`. -/
@[expose] noncomputable def moduleCatBaseChangePseudofunctor :
    LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, max (u + 1) v} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun R ↦ Cat.of (ModuleCat.{u} (R ⊗[k] Λ)))
    (fun f ↦ moduleCatBaseChange Λ f) (moduleCatBaseChangeId Λ)
    (fun f g fg h ↦ moduleCatBaseChangeComp Λ f g fg h)
    (moduleCatBaseChangeComp_associativity Λ) (moduleCatBaseChangeComp_left_unitality Λ)
    (moduleCatBaseChangeComp_right_unitality Λ)

variable (k) in
@[simp]
lemma moduleCatBaseChangePseudofunctor_obj (R : LocallyDiscrete (CommAlgCat.{u} k)) :
    (moduleCatBaseChangePseudofunctor k Λ).obj R = Cat.of (ModuleCat.{u} (R.as ⊗[k] Λ)) :=
  rfl

@[simp]
lemma moduleCatBaseChangePseudofunctor_map_toFunctor {R S : LocallyDiscrete (CommAlgCat.{u} k)}
    (f : R ⟶ S) :
    ((moduleCatBaseChangePseudofunctor k Λ).map f).toFunctor = moduleCatBaseChange Λ f.as :=
  rfl

@[simp]
lemma moduleCatBaseChangePseudofunctor_mapId_hom_toNatTrans_app
    (R : LocallyDiscrete (CommAlgCat.{u} k)) (N : ModuleCat.{u} (R.as ⊗[k] Λ)) :
    ((moduleCatBaseChangePseudofunctor k Λ).mapId R).hom.toNatTrans.app N =
      (moduleCatBaseChangeId Λ R.as).hom.app N :=
  rfl

@[simp]
lemma moduleCatBaseChangePseudofunctor_mapComp_hom_toNatTrans_app
    {R S T : LocallyDiscrete (CommAlgCat.{u} k)} (f : R ⟶ S) (g : S ⟶ T)
    (N : ModuleCat.{u} (R.as ⊗[k] Λ)) :
    ((moduleCatBaseChangePseudofunctor k Λ).mapComp f g).hom.toNatTrans.app N =
      (moduleCatBaseChangeComp Λ f.as g.as (f.as ≫ g.as) rfl).hom.app N :=
  rfl

@[simp]
lemma moduleCatBaseChangePseudofunctor_mapId_inv_toNatTrans_app
    (R : LocallyDiscrete (CommAlgCat.{u} k)) (N : ModuleCat.{u} (R.as ⊗[k] Λ)) :
    ((moduleCatBaseChangePseudofunctor k Λ).mapId R).inv.toNatTrans.app N =
      (moduleCatBaseChangeId Λ R.as).inv.app N :=
  rfl

@[simp]
lemma moduleCatBaseChangePseudofunctor_mapComp_inv_toNatTrans_app
    {R S T : LocallyDiscrete (CommAlgCat.{u} k)} (f : R ⟶ S) (g : S ⟶ T)
    (N : ModuleCat.{u} (R.as ⊗[k] Λ)) :
    ((moduleCatBaseChangePseudofunctor k Λ).mapComp f g).inv.toNatTrans.app N =
      (moduleCatBaseChangeComp Λ f.as g.as (f.as ≫ g.as) rfl).inv.app N :=
  rfl

/-- The unit comparison of `moduleCatBaseChangePseudofunctor k Λ` at an arrow `f = 𝟙 R`, which need
not be syntactically `𝟙 R`, sends `r ⊗ n` to `r • n`. -/
lemma moduleCatBaseChangePseudofunctor_mapId'_hom_toNatTrans_app_hom_tmul
    {R : LocallyDiscrete (CommAlgCat.{u} k)} (f : R ⟶ R) (hf : f = 𝟙 R)
    (N : ModuleCat.{u} (R.as ⊗[k] Λ)) (r : R.as) (n : N) :
    (((moduleCatBaseChangePseudofunctor k Λ).mapId' f hf).hom.toNatTrans.app N).hom
      (moduleCatBaseChangeTmul Λ f.as r n) = r • n := by
  subst hf
  rw [Pseudofunctor.mapId'_eq_mapId, moduleCatBaseChangePseudofunctor_mapId_hom_toNatTrans_app]
  exact moduleCatBaseChangeId_hom_app_hom_tmul Λ R.as N r n

/-- The inverse unit comparison of `moduleCatBaseChangePseudofunctor k Λ` at an arrow `f = 𝟙 R`,
which need not be syntactically `𝟙 R`, sends `n` to `1 ⊗ n`. -/
lemma moduleCatBaseChangePseudofunctor_mapId'_inv_toNatTrans_app_hom_apply
    {R : LocallyDiscrete (CommAlgCat.{u} k)} (f : R ⟶ R) (hf : f = 𝟙 R)
    (N : ModuleCat.{u} (R.as ⊗[k] Λ)) (n : N) :
    (((moduleCatBaseChangePseudofunctor k Λ).mapId' f hf).inv.toNatTrans.app N).hom n =
      moduleCatBaseChangeTmul Λ f.as 1 n := by
  subst hf
  rw [Pseudofunctor.mapId'_eq_mapId, moduleCatBaseChangePseudofunctor_mapId_inv_toNatTrans_app]
  exact moduleCatBaseChangeId_inv_app_hom_apply Λ R.as N n

/-- The composition comparison of `moduleCatBaseChangePseudofunctor k Λ` at a factorization
`f ≫ g = fg` is `moduleCatBaseChangeComp`. The composite `fg` need not be syntactically
`f ≫ g`. -/
@[simp]
lemma moduleCatBaseChangePseudofunctor_mapComp'_hom_toNatTrans_app
    {R S T : LocallyDiscrete (CommAlgCat.{u} k)} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T)
    (h : f ≫ g = fg) (N : ModuleCat.{u} (R.as ⊗[k] Λ)) :
    ((moduleCatBaseChangePseudofunctor k Λ).mapComp' f g fg h).hom.toNatTrans.app N =
      (moduleCatBaseChangeComp Λ f.as g.as fg.as (congrArg Discrete.as h)).hom.app N := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact moduleCatBaseChangePseudofunctor_mapComp_hom_toNatTrans_app Λ f g N

/-- The inverse composition comparison of `moduleCatBaseChangePseudofunctor k Λ` at a
factorization `f ≫ g = fg` is the inverse of `moduleCatBaseChangeComp`. The composite `fg` need not
be syntactically `f ≫ g`. -/
@[simp]
lemma moduleCatBaseChangePseudofunctor_mapComp'_inv_toNatTrans_app
    {R S T : LocallyDiscrete (CommAlgCat.{u} k)} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T)
    (h : f ≫ g = fg) (N : ModuleCat.{u} (R.as ⊗[k] Λ)) :
    ((moduleCatBaseChangePseudofunctor k Λ).mapComp' f g fg h).inv.toNatTrans.app N =
      (moduleCatBaseChangeComp Λ f.as g.as fg.as (congrArg Discrete.as h)).inv.app N := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact moduleCatBaseChangePseudofunctor_mapComp_inv_toNatTrans_app Λ f g N

end CommAlgCat
