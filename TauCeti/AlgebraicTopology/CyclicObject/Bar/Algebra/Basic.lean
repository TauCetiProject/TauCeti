/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Tuple
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.Basic
public import TauCeti.RingTheory.HochschildHomology.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.AlgebraicTopology.CyclicCategory.Factorization
import TauCeti.AlgebraicTopology.SimplicialObject.FaceDegeneracyData
import TauCeti.LinearAlgebra.PiTensorProduct.Fin
import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct

/-!
# The cyclic bar construction of a unital algebra

Let `A` be an associative unital algebra over a commutative ring `R`. The tensor powers
`A^{⊗(n+1)}` form a cyclic `R`-module: the faces are the Hochschild faces

```text
dᵢ(a₀ ⊗ ⋯ ⊗ aₙ₊₁) = a₀ ⊗ ⋯ ⊗ aᵢ aᵢ₊₁ ⊗ ⋯ ⊗ aₙ₊₁   (i ≤ n),
dₙ₊₁(a₀ ⊗ ⋯ ⊗ aₙ₊₁) = aₙ₊₁ a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ,
```

the degeneracies insert `1` and the cyclic operator is `t(a₀ ⊗ ⋯ ⊗ aₙ) = aₙ ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁`. Its
homology is the Hochschild homology of `A`, and the cyclic operators give the cyclic theories.

The cyclic module is constructed as a functor on `Λᵒᵖ`, for Connes' cyclic category `Λ`, by the same
formula as the cyclic bar construction of a monoid (`TauCeti.cyclicBar`): a morphism `f` of `Λ` acts
on pure tensors by `TauCeti.ParacyclicCategory.barMap f`. Forgetting the degeneracies gives the
precyclic module `TauCeti.precyclicBar`, which is defined for nonunital algebras too, and forgetting
the cyclic operators gives the Hochschild simplicial module `TauCeti.hochschildSimplicial` with
coefficients in `A`.

## Main definitions

* `TauCeti.algebraCyclicBar R A`: the cyclic bar construction, a cyclic object of `ModuleCat R`.
* `TauCeti.algebraCyclicBar.mk R x`: the pure tensor of a tuple `x`.
* `TauCeti.algebraCyclicBar.objIso`: the identification of the terms with tensor powers.
* `TauCeti.algebraCyclicBarMap φ`: the morphism induced by a homomorphism of algebras.
* `TauCeti.algebraCyclicBar.toPrecyclicIso`: the comparison with `TauCeti.precyclicBar`.
* `TauCeti.algebraCyclicBar.hochschildSimplicialIso`: the comparison with
  `TauCeti.hochschildSimplicial`.
* `TauCeti.algebraCyclicBar.tensorIso`: the cyclic bar construction of `A ⊗[R] B` is the degreewise
  tensor product of those of `A` and `B`.

## Main results

* `TauCeti.algebraCyclicBar.map_τ_mk`, `TauCeti.algebraCyclicBar.map_δ_mk`,
  `TauCeti.algebraCyclicBar.map_σ_mk`: the cyclic operator, the faces and the degeneracies.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §§1.1, 2.1 and 4.2.
* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565-591, §1.
-/

public section

noncomputable section

open CategoryTheory Opposite PiTensorProduct
open scoped TensorProduct Simplicial

universe v u

namespace TauCeti

open ParacyclicCategory (toCyclic barMap)

/-! ### The action of the paracyclic category on tensor powers -/

section BarTensorMap

variable (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- The action of `f` on tuples extends to a linear map of tensor powers. This holds for every
morphism of `Λ_∞`, see `actsLinearly`; it is a predicate so that it can be checked on generators. -/
private def ActsLinearly {a b : ParacyclicCategory} (f : a ⟶ b) : Prop :=
  ∃ F : (⨂[R] _ : Fin (b.len + 1), A) →ₗ[R] ⨂[R] _ : Fin (a.len + 1), A,
    ∀ x, F (tprod R x) = tprod R (barMap f x)

private lemma ActsLinearly.comp {a b c : ParacyclicCategory} {f : a ⟶ b} {g : b ⟶ c}
    (hf : ActsLinearly R (A := A) f) (hg : ActsLinearly R (A := A) g) :
    ActsLinearly R (A := A) (f ≫ g) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨F ∘ₗ G, fun x ↦ by rw [LinearMap.comp_apply, hG, hF, ParacyclicCategory.barMap_comp]⟩

private lemma actsLinearly_fromSimplex_map {m n : SimplexCategory} (φ : m ⟶ n) :
    ActsLinearly R (A := A) (ParacyclicCategory.fromSimplex.map φ) := by
  let W : MorphismProperty SimplexCategory := fun _ _ φ ↦
    ActsLinearly R (A := A) (ParacyclicCategory.fromSimplex.map φ)
  have : W.IsMultiplicative :=
    { id_mem a := ⟨.id, fun x ↦ by
        rw [CategoryTheory.Functor.map_id, ParacyclicCategory.barMap_id, LinearMap.id_apply]⟩
      comp_mem φ ψ hφ hψ := by
        simpa only [W, Functor.map_comp] using ActsLinearly.comp R hφ hψ }
  have hW : W = ⊤ := SimplexCategory.morphismProperty_eq_top W
    (fun i ↦ ⟨((precyclicBar R A).δ i).hom, fun x ↦ (precyclicBar.δ_tprod i x).trans
      (congrArg _ (ParacyclicCategory.barMap_fromSimplex_map_δ i x).symm)⟩)
    (fun i ↦ ⟨insertNth R (fun _ ↦ A) i.succ 1, fun x ↦ (insertNth_tprod ..).trans
      (congrArg _ (ParacyclicCategory.barMap_fromSimplex_map_σ i x).symm)⟩)
  exact MorphismProperty.of_eq_top hW φ

private lemma actsLinearly {a b : ParacyclicCategory} (f : a ⟶ b) :
    ActsLinearly R (A := A) f := by
  obtain ⟨m⟩ := a
  obtain ⟨n⟩ := b
  -- The action of `f` depends only on its image in `Λ`, where induction from `Δ` and the cyclic
  -- operator is available.
  suffices h : ∀ g : CyclicCategory.mk m ⟶ CyclicCategory.mk n,
      ∃ f : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n,
        toCyclic.map f = g ∧ ActsLinearly R (A := A) f by
    obtain ⟨f', hf', F, hF⟩ := h (toCyclic.map f)
    exact ⟨F, fun x ↦ (hF x).trans (congrArg _ (ParacyclicCategory.barMap_eq_of_homRel
      ((ParacyclicCategory.homRel_iff f' f).2
        ((ParacyclicCategory.toCyclic_map_eq_iff f' f).1 hf')) x))⟩
  intro g
  induction g using CyclicCategory.hom_induction with
  | ofSimplex φ => exact ⟨_, ParacyclicCategory.toCyclic_map_ofSimplex φ,
      ParacyclicCategory.ofSimplex_eq φ ▸ actsLinearly_fromSimplex_map R φ⟩
  | τ_comp g ih =>
    obtain ⟨f, rfl, hf⟩ := ih
    exact ⟨ParacyclicCategory.τ m ≫ f, (toCyclic.map_comp _ _).trans
      (congrArg (· ≫ toCyclic.map f) (ParacyclicCategory.toCyclic_map_τ m)), ActsLinearly.comp R
      ⟨((precyclicBar R A).t m).asHom.hom, fun x ↦ (precyclicBar.t_tprod x).trans
        (congrArg _ (ParacyclicCategory.barMap_τ x).symm)⟩ hf⟩

/-- The action of a morphism of `Λ_∞` on tensor powers, extending its action on tuples. -/
private def barTensorMap {a b : ParacyclicCategory} (f : a ⟶ b) :
    (⨂[R] _ : Fin (b.len + 1), A) →ₗ[R] ⨂[R] _ : Fin (a.len + 1), A :=
  (actsLinearly R f).choose

variable {R} in
private lemma barTensorMap_tprod {a b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → A) :
    barTensorMap R f (tprod R x) = tprod R (barMap f x) :=
  (actsLinearly R f).choose_spec x

end BarTensorMap

/-! ### The cyclic module -/

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- The cyclic bar construction of an algebra `A` over `R`: the cyclic `R`-module with term
`A^{⊗(n+1)}` in degree `n`, on which the morphisms of Connes' cyclic category act on pure tensors
through `TauCeti.ParacyclicCategory.barMap`. -/
def algebraCyclicBar : ConnesCyclicObject (ModuleCat.{max u v} R) :=
  .ofParacyclic
    { obj a := .of R (⨂[R] _ : Fin (a.unop.len + 1), A)
      map f := ModuleCat.ofHom (barTensorMap R f.unop)
      map_id _ := ModuleCat.hom_ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x ↦ by
        simp [barTensorMap_tprod]
      map_comp f g := ModuleCat.hom_ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x ↦ by
        simp [barTensorMap_tprod] }
    fun _ _ f g h ↦ ModuleCat.hom_ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x ↦ by
      simp [barTensorMap_tprod, ParacyclicCategory.barMap_eq_of_homRel h]

namespace algebraCyclicBar

variable {A} {n : ℕ} {a b : CyclicCategory}

/-- The pure tensor `x₀ ⊗ ⋯ ⊗ xₙ` in the cyclic bar construction. -/
def mk (x : Fin (a.len + 1) → A) : (algebraCyclicBar R A).obj (op a) :=
  tprod R x

variable (A) in
/-- The term of the cyclic bar construction over an object `a` of `Λ` is a tensor power of `A`. -/
def objIso (a : CyclicCategoryᵒᵖ) :
    (algebraCyclicBar R A).obj a ≅ .of R (⨂[R] _ : Fin (a.unop.len + 1), A) :=
  .refl _

@[simp]
lemma objIso_hom_mk (x : Fin (a.len + 1) → A) :
    (objIso R A (op a)).hom.hom (mk R x) = tprod R x :=
  (rfl)

@[simp]
lemma objIso_inv_tprod (x : Fin (a.len + 1) → A) :
    (objIso R A (op a)).inv.hom (tprod R x) = mk R x :=
  (rfl)

/-- Pure tensors are additive in every entry. -/
@[simp]
lemma mk_update_add (x : Fin (a.len + 1) → A) (i : Fin (a.len + 1)) (u v : A) :
    mk R (Function.update x i (u + v)) =
      mk R (Function.update x i u) + mk R (Function.update x i v) :=
  (tprod R).map_update_add x i u v

/-- Pure tensors are homogeneous in every entry. -/
@[simp]
lemma mk_update_smul (x : Fin (a.len + 1) → A) (i : Fin (a.len + 1)) (c : R) (u : A) :
    mk R (Function.update x i (c • u)) = c • mk R (Function.update x i u) :=
  (tprod R).map_update_smul x i c u

/-- A pure tensor with a zero entry is zero. -/
lemma mk_eq_zero {x : Fin (a.len + 1) → A} (i : Fin (a.len + 1)) (hi : x i = 0) : mk R x = 0 :=
  (tprod R).map_coord_zero i hi

variable {R}

/-- Morphisms out of a term of the cyclic bar construction agree if they agree on pure tensors. -/
lemma hom_ext {M : ModuleCat.{max u v} R} {f g : (algebraCyclicBar R A).obj (op a) ⟶ M}
    (h : ∀ x, f.hom (mk R x) = g.hom (mk R x)) : f = g :=
  -- `mk R x` is `tprod R x` by definition.
  ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext h))

/-- A morphism of `Λ` acts on pure tensors through any morphism of `Λ_∞` representing it. -/
@[simp]
lemma map_toCyclic_map_mk {a b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → A) :
    ((algebraCyclicBar R A).map (toCyclic.map f).op).hom (mk R (a := toCyclic.obj b) x) =
      mk R (a := toCyclic.obj a) (barMap f x) :=
  barTensorMap_tprod f x

/-- Let `F` be a family of maps from the terms of a cyclic module `X` to those of a cyclic bar
construction. If `F` sends `y` to a pure tensor and its image under a morphism `f` of `Λ_∞` to the
pure tensor on which `f` has acted, then `F` is compatible with the action of `f` on `y`.

The lengths of an object `a` of `Λ_∞` and of its image `toCyclic.obj a` in `Λ` agree only up to
unfolding `toCyclic`. In applications of this lemma, the formulas for `hy`, `h` and `h'` are
therefore given as terms, and are not used to rewrite. -/
lemma map_comp_apply_eq_of_eq_mk {X : ConnesCyclicObject (ModuleCat.{max u v} R)}
    (F : ∀ a : CyclicCategory, X.obj (op a) ⟶ (algebraCyclicBar R A).obj (op a))
    {a b : ParacyclicCategory} (f : a ⟶ b) {y : X.obj (op (toCyclic.obj b))}
    {y' : X.obj (op (toCyclic.obj a))} {x : Fin (b.len + 1) → A}
    (hy : (X.map (toCyclic.map f).op).hom y = y')
    (h : (F (toCyclic.obj b)).hom y = mk R (a := toCyclic.obj b) x)
    (h' : (F (toCyclic.obj a)).hom y' = mk R (a := toCyclic.obj a) (barMap f x)) :
    (X.map (toCyclic.map f).op ≫ F (toCyclic.obj a)).hom y =
      (F (toCyclic.obj b) ≫ (algebraCyclicBar R A).map (toCyclic.map f).op).hom y := by
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hy, h, h',
    map_toCyclic_map_mk]

/-- The cyclic operator is `t(x₀ ⊗ ⋯ ⊗ xₙ) = xₙ ⊗ x₀ ⊗ ⋯ ⊗ xₙ₋₁`. -/
@[simp]
lemma map_τ_mk (x : Fin (n + 1) → A) :
    ((algebraCyclicBar R A).map (CyclicCategory.τ n).op).hom (mk R (a := .mk n) x) =
      mk R (a := .mk n) (x ∘ (finRotate (n + 1)).symm) :=
  -- `CyclicCategory.τ n` is `toCyclic.map (ParacyclicCategory.τ n)` by definition. The lemma
  -- `toCyclic_map_τ` cannot be used to rewrite, as the objects agree only up to unfolding.
  (map_toCyclic_map_mk (ParacyclicCategory.τ n) x).trans
    (congrArg _ (ParacyclicCategory.barMap_τ x))

/-- The faces are the Hochschild faces. -/
@[simp]
lemma map_δ_mk (i : Fin (n + 2)) (x : Fin (n + 2) → A) :
    ((algebraCyclicBar R A).map (CyclicCategory.fromSimplex.map (SimplexCategory.δ i)).op).hom
      (mk R (a := .mk (n + 1)) x) = mk R (a := .mk n) (hochschildFace i x) :=
  -- `CyclicCategory.fromSimplex` is `ParacyclicCategory.fromSimplex ⋙ toCyclic` by definition; see
  -- `map_τ_mk` for why this is not a rewrite.
  (map_toCyclic_map_mk (ParacyclicCategory.fromSimplex.map (SimplexCategory.δ i)) x).trans
    (congrArg _ (ParacyclicCategory.barMap_fromSimplex_map_δ i x))

/-- The degeneracy `sᵢ` inserts `1` after the `i`-th factor. -/
@[simp]
lemma map_σ_mk (i : Fin (n + 1)) (x : Fin (n + 1) → A) :
    ((algebraCyclicBar R A).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op).hom
      (mk R (a := .mk n) x) = mk R (a := .mk (n + 1)) (i.succ.insertNth 1 x) :=
  -- `CyclicCategory.fromSimplex` is `ParacyclicCategory.fromSimplex ⋙ toCyclic` by definition; see
  -- `map_τ_mk` for why this is not a rewrite.
  (map_toCyclic_map_mk (ParacyclicCategory.fromSimplex.map (SimplexCategory.σ i)) x).trans
    (congrArg _ (ParacyclicCategory.barMap_fromSimplex_map_σ i x))

/-- Morphisms out of the cyclic bar construction are determined by their values on pure tensors. -/
@[ext]
lemma natTrans_ext {X : ConnesCyclicObject (ModuleCat.{max u v} R)} {f g : algebraCyclicBar R A ⟶ X}
    (h : ∀ (a : CyclicCategory) (x : Fin (a.len + 1) → A),
      (f.app (op a)).hom (mk R x) = (g.app (op a)).hom (mk R x)) : f = g :=
  NatTrans.ext (funext fun a ↦ hom_ext (h a.unop))

end algebraCyclicBar

open algebraCyclicBar

/-! ### Functoriality -/

section Functoriality

variable {R A} {B C : Type v} [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- In a fixed degree, the tensor power of a homomorphism of algebras. -/
private def algebraCyclicBarMapApp (φ : A →ₐ[R] B) (a : CyclicCategory) :
    (algebraCyclicBar R A).obj (op a) ⟶ (algebraCyclicBar R B).obj (op a) :=
  (objIso R A _).hom ≫ ModuleCat.ofHom (PiTensorProduct.map fun _ ↦ φ.toLinearMap) ≫
    (objIso R B _).inv

private lemma algebraCyclicBarMapApp_mk (φ : A →ₐ[R] B) {a : CyclicCategory}
    (x : Fin (a.len + 1) → A) : (algebraCyclicBarMapApp φ a).hom (mk R x) = mk R (φ ∘ x) := by
  rw [algebraCyclicBarMapApp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, objIso_hom_mk, ModuleCat.hom_ofHom, map_tprod]
  simp only [AlgHom.toLinearMap_apply]
  exact objIso_inv_tprod R (φ ∘ x)

/-- The morphism of cyclic modules induced by a homomorphism of algebras, applying it to every
factor of a pure tensor. -/
def algebraCyclicBarMap (φ : A →ₐ[R] B) : algebraCyclicBar R A ⟶ algebraCyclicBar R B :=
  ConnesCyclicObject.homMk (fun a ↦ algebraCyclicBarMapApp φ a.unop) fun _ _ f ↦ hom_ext fun x ↦
    -- The arguments are terms for the reason given at `map_comp_apply_eq_of_eq_mk`.
    map_comp_apply_eq_of_eq_mk (algebraCyclicBarMapApp φ) f (map_toCyclic_map_mk f x)
      (algebraCyclicBarMapApp_mk φ x) <|
        (algebraCyclicBarMapApp_mk φ _).trans (congrArg _ (ParacyclicCategory.comp_barMap φ f x))

@[simp]
lemma algebraCyclicBarMap_app_mk (φ : A →ₐ[R] B) {a : CyclicCategory} (x : Fin (a.len + 1) → A) :
    ((algebraCyclicBarMap φ).app (op a)).hom (mk R x) = mk R (φ ∘ x) := by
  rw [algebraCyclicBarMap, ConnesCyclicObject.homMk_app]
  exact algebraCyclicBarMapApp_mk φ x

variable (R A) in
@[simp]
lemma algebraCyclicBarMap_id : algebraCyclicBarMap (.id R A) = 𝟙 (algebraCyclicBar R A) := by
  ext a x
  simp

@[simp, reassoc]
lemma algebraCyclicBarMap_comp (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    algebraCyclicBarMap (ψ.comp φ) = algebraCyclicBarMap φ ≫ algebraCyclicBarMap ψ := by
  ext a x
  simp [Function.comp_assoc]

/-- Isomorphic algebras have isomorphic cyclic bar constructions. -/
def algebraCyclicBarCongr (e : A ≃ₐ[R] B) : algebraCyclicBar R A ≅ algebraCyclicBar R B where
  hom := algebraCyclicBarMap e.toAlgHom
  inv := algebraCyclicBarMap e.symm.toAlgHom
  hom_inv_id := by simp [← algebraCyclicBarMap_comp]
  inv_hom_id := by simp [← algebraCyclicBarMap_comp]

@[simp]
lemma algebraCyclicBarCongr_hom (e : A ≃ₐ[R] B) :
    (algebraCyclicBarCongr e).hom = algebraCyclicBarMap e.toAlgHom :=
  (rfl)

@[simp]
lemma algebraCyclicBarCongr_inv (e : A ≃ₐ[R] B) :
    (algebraCyclicBarCongr e).inv = algebraCyclicBarMap e.symm.toAlgHom :=
  (rfl)

end Functoriality

namespace algebraCyclicBar

/-! ### The underlying precyclic and simplicial modules -/

/-- Forgetting the degeneracies of the cyclic bar construction of a unital algebra gives its
precyclic bar construction. -/
def toPrecyclicIso :
    ((ConnesCyclicObject.toCyclicObject _).obj (algebraCyclicBar R A)).toPrecyclic ≅
      precyclicBar R A :=
  -- The faces and cyclic operators of the underlying precyclic module are those of the cyclic
  -- module by definition.
  PrecyclicObject.isoMk (fun n ↦ objIso R A (op (.mk n)))
    (fun n i ↦ hom_ext fun x ↦ (congrArg (objIso R A (op (.mk n))).hom.hom (map_δ_mk i x)).trans
      (precyclicBar.δ_tprod i x).symm)
    fun n ↦ hom_ext fun x ↦ (congrArg (objIso R A (op (.mk n))).hom.hom (map_τ_mk x)).trans
      (precyclicBar.t_tprod x).symm

@[simp]
lemma toPrecyclicIso_hom_app {n : ℕ} :
    (toPrecyclicIso R A).hom.app n = (objIso R A (op (.mk n))).hom :=
  PrecyclicObject.isoMk_hom_app ..

@[simp]
lemma toPrecyclicIso_inv_app {n : ℕ} :
    (toPrecyclicIso R A).inv.app n = (objIso R A (op (.mk n))).inv :=
  PrecyclicObject.isoMk_inv_app ..

variable {R A} in
/-- The comparison with the precyclic bar construction is natural in the algebra. -/
@[reassoc]
lemma toPrecyclicIso_hom_naturality {B : Type v} [Ring B] [Algebra R B] (φ : A →ₐ[R] B) :
    CyclicObject.toPrecyclicMap
          ((ConnesCyclicObject.toCyclicObject _).map (algebraCyclicBarMap φ)) ≫
        (toPrecyclicIso R B).hom =
      (toPrecyclicIso R A).hom ≫ precyclicBarMap (φ : A →ₙₐ[R] B) := by
  refine PrecyclicObject.hom_ext fun n ↦ hom_ext fun x ↦ ?_
  rw [PrecyclicObject.comp_app, PrecyclicObject.comp_app, toPrecyclicIso_hom_app,
    toPrecyclicIso_hom_app, CyclicObject.toPrecyclicMap_app]
  have h := precyclicBarMap_app_tprod (φ : A →ₙₐ[R] B) n x
  rw [AlgHom.coe_toNonUnitalAlgHom] at h
  -- Restriction to `Δ` keeps the components of a morphism of cyclic modules by definition.
  exact (congrArg _ (algebraCyclicBarMap_app_mk φ x)).trans <| (objIso_hom_mk R _).trans <|
    h.symm.trans (congrArg _ (objIso_hom_mk R x).symm)

/-- The extra degeneracy inserts the unit in front of a pure tensor. -/
@[reassoc]
lemma extraDegeneracy_comp_toPrecyclicIso_hom_app (n : ℕ) :
    ((ConnesCyclicObject.toCyclicObject _).obj (algebraCyclicBar R A)).extraDegeneracy n ≫
        (toPrecyclicIso R A).hom.app (n + 1) =
      (toPrecyclicIso R A).hom.app n ≫ (precyclicBar.barContraction R A).hom n (n + 1) := by
  refine hom_ext fun x ↦ ?_
  rw [toPrecyclicIso_hom_app, toPrecyclicIso_hom_app, CyclicObject.extraDegeneracy_def]
  have h (x : Fin (n + 1) → A) : (Fin.last n).succ.insertNth 1 x ∘ (finRotate (n + 2)).symm =
      (Fin.cons 1 x : Fin (n + 2) → A) := by
    rw [Equiv.comp_symm_eq, Fin.succ_last, Fin.insertNth_last']
    exact Fin.snoc_eq_cons_rotate ..
  -- The cyclic operators and the degeneracies of the operator presentation are the action of
  -- morphisms of `Λ` by definition.
  exact (congrArg (objIso R A (op (.mk (n + 1)))).hom.hom
    ((congrArg _ (map_σ_mk (Fin.last n) x)).trans ((map_τ_mk _).trans (congrArg _ (h x))))).trans <|
      (objIso_hom_mk R (a := .mk (n + 1)) _).trans <|
        (precyclicBar.barContraction_hom_tprod n x).symm.trans
          (congrArg _ (objIso_hom_mk R (a := .mk n) x).symm)

section Hochschild

variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]

/-- In degree `n`, the isomorphism `A ⊗ A^{⊗n} ≅ A^{⊗(n+1)}`. -/
private def hochschildSimplicialAppIso (n : ℕ) :
    hochschildSimplicial k A A _⦋n⦌ ≅
      ((ConnesCyclicObject.toSimplicial _).obj (algebraCyclicBar k A)) _⦋n⦌ :=
  (finConsEquiv k fun _ : Fin (n + 1) ↦ A).toModuleIso ≪≫ (objIso k A (op (.mk n))).symm

variable {k A} in
private lemma hochschildSimplicialAppIso_hom_tmul_tprod {n : ℕ} (a₀ : A) (x : Fin n → A) :
    (hochschildSimplicialAppIso k A n).hom.hom (a₀ ⊗ₜ tprod k x) =
      mk k (a := .mk n) (Fin.cons a₀ x) :=
  -- The composite is evaluated by definition: `X _⦋n⦌` is a tensor product only up to unfolding
  -- `hochschildSimplicial`, so the lemmas on composites cannot be used to rewrite.
  (congrArg _ (finConsEquiv_tmul k (fun _ ↦ A) a₀ x)).trans
    (objIso_inv_tprod k (a := .mk n) (Fin.cons a₀ x))

variable {k A} in
private lemma δ_comp_hochschildSimplicialAppIso_hom {n : ℕ} (i : Fin (n + 2)) :
    (hochschildSimplicial k A A).δ i ≫ (hochschildSimplicialAppIso k A n).hom =
      (hochschildSimplicialAppIso k A (n + 1)).hom ≫
        ((ConnesCyclicObject.toSimplicial _).obj (algebraCyclicBar k A)).δ i :=
  ModuleCat.hom_ext <| hochschildChains_hom_ext fun a₀ (x : Fin (n + 1) → A) ↦ by
    rw [hochschildSimplicial_δ]
    -- The faces of the restriction to `Δ` are those of the cyclic module by definition.
    exact (congrArg _ (hochschildChainFace_self_tmul_tprod i a₀ x)).trans <|
      (hochschildSimplicialAppIso_hom_tmul_tprod _ _).trans <|
        (congrArg (mk k) (Fin.cons_self_tail _)).trans <| (map_δ_mk i _).symm.trans <|
          (congrArg _ (hochschildSimplicialAppIso_hom_tmul_tprod a₀ x)).symm

variable {k A} in
private lemma σ_comp_hochschildSimplicialAppIso_hom {n : ℕ} (i : Fin (n + 1)) :
    (hochschildSimplicial k A A).σ i ≫ (hochschildSimplicialAppIso k A (n + 1)).hom =
      (hochschildSimplicialAppIso k A n).hom ≫
        ((ConnesCyclicObject.toSimplicial _).obj (algebraCyclicBar k A)).σ i :=
  ModuleCat.hom_ext <| hochschildChains_hom_ext fun a₀ (x : Fin n → A) ↦ by
    rw [hochschildSimplicial_σ]
    -- The degeneracies of the restriction to `Δ` are those of the cyclic module by definition.
    exact (congrArg _ (hochschildChainDegeneracy_tmul_tprod i a₀ x)).trans <|
      (hochschildSimplicialAppIso_hom_tmul_tprod _ _).trans <|
        (congrArg (mk k) (Fin.insertNth_succ_cons _ _ _ _).symm).trans <|
          (map_σ_mk i _).symm.trans <|
            (congrArg _ (hochschildSimplicialAppIso_hom_tmul_tprod a₀ x)).symm

/-- The morphism underlying `hochschildSimplicialIso`. -/
private def hochschildSimplicialHom : hochschildSimplicial k A A ⟶
    (ConnesCyclicObject.toSimplicial _).obj (algebraCyclicBar k A) :=
  SimplicialObject.homOfFaceDegeneracy (fun n ↦ (hochschildSimplicialAppIso k A n).hom)
    δ_comp_hochschildSimplicialAppIso_hom σ_comp_hochschildSimplicialAppIso_hom

private lemma hochschildSimplicialHom_app (n : ℕ) :
    (hochschildSimplicialHom k A).app (op ⦋n⦌) = (hochschildSimplicialAppIso k A n).hom :=
  SimplicialObject.homOfFaceDegeneracy_app _ δ_comp_hochschildSimplicialAppIso_hom
    σ_comp_hochschildSimplicialAppIso_hom n

private instance : IsIso (hochschildSimplicialHom k A) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((hochschildSimplicialHom k A).app n) := by
    induction n using Opposite.rec with | op n
    induction n using SimplexCategory.rec with | _ n
    exact (hochschildSimplicialHom_app k A n).symm ▸ (hochschildSimplicialAppIso k A n).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- The simplicial module underlying the cyclic bar construction of `A` is the Hochschild simplicial
module of `A` with coefficients in `A`, through `a₀ ⊗ (a₁ ⊗ ⋯ ⊗ aₙ) ↦ a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`. -/
def hochschildSimplicialIso : hochschildSimplicial k A A ≅
    (ConnesCyclicObject.toSimplicial _).obj (algebraCyclicBar k A) :=
  asIso (hochschildSimplicialHom k A)

variable {k A} in
@[simp]
lemma hochschildSimplicialIso_hom_app_tmul_tprod {n : ℕ} (a₀ : A) (x : Fin n → A) :
    ((hochschildSimplicialIso k A).hom.app (op ⦋n⦌)).hom (a₀ ⊗ₜ tprod k x) =
      mk k (a := .mk n) (Fin.cons a₀ x) := by
  rw [hochschildSimplicialIso, asIso_hom, hochschildSimplicialHom_app]
  exact hochschildSimplicialAppIso_hom_tmul_tprod a₀ x

variable {k A} in
@[simp]
lemma hochschildSimplicialIso_inv_app_mk {n : ℕ} (x : Fin (n + 1) → A) :
    ((hochschildSimplicialIso k A).inv.app (op ⦋n⦌)).hom (mk k (a := .mk n) x) =
      x 0 ⊗ₜ tprod k (Fin.tail x) :=
  (congrArg _ ((hochschildSimplicialIso_hom_app_tmul_tprod _ _).trans
    (congrArg (mk k) (Fin.cons_self_tail x))).symm).trans
      ((hochschildSimplicialIso k A).hom_inv_id_app_apply (op ⦋n⦌) _)

/-- The comparison with the Hochschild simplicial module is natural in the algebra. -/
@[reassoc]
lemma hochschildSimplicialIso_hom_naturality {B : Type u} [Ring B] [Algebra k B] (φ : A →ₐ[k] B) :
    hochschildSimplicialMap φ φ.toLinearMap (by simp) (by simp) ≫
        (hochschildSimplicialIso k B).hom =
      (hochschildSimplicialIso k A).hom ≫
        (ConnesCyclicObject.toSimplicial _).map (algebraCyclicBarMap φ) := by
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ?_)
  induction n using SimplexCategory.rec with | _ n
  refine ModuleCat.hom_ext (hochschildChains_hom_ext fun a₀ (x : Fin n → A) ↦ ?_)
  rw [NatTrans.comp_app, hochschildSimplicialMap_app]
  -- Restriction to `Δ` keeps the components of a morphism of cyclic modules by definition.
  refine (congrArg _ (hochschildChainsMap_tmul_tprod φ φ.toLinearMap a₀ x)).trans <|
    (hochschildSimplicialIso_hom_app_tmul_tprod _ _).trans <| .trans (congrArg (mk k) ?_) <|
      (algebraCyclicBarMap_app_mk φ _).symm.trans
        (congrArg _ (hochschildSimplicialIso_hom_app_tmul_tprod a₀ x).symm)
  rw [AlgHom.toLinearMap_apply]
  exact (Fin.comp_cons φ a₀ x).symm

end Hochschild

/-! ### Tensor products -/

section Tensor

open MonoidalCategory

variable (k A B : Type u) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- In a fixed degree, `A^{⊗(n+1)} ⊗ B^{⊗(n+1)} ≅ (A ⊗ B)^{⊗(n+1)}`. -/
private def tensorAppIso (a : CyclicCategory) :
    (algebraCyclicBar k A).obj (op a) ⊗ (algebraCyclicBar k B).obj (op a) ≅
      (algebraCyclicBar k (A ⊗[k] B)).obj (op a) :=
  (objIso k A (op a) ⊗ᵢ objIso k B (op a)) ≪≫
    (tensorDistribEquiv k (fun _ : Fin (a.len + 1) ↦ A) fun _ ↦ B).symm.toModuleIso ≪≫
      (objIso k (A ⊗[k] B) (op a)).symm

variable {k A B}

private lemma tensorAppIso_hom_mk_tmul_mk {a : CyclicCategory} (x : Fin (a.len + 1) → A)
    (y : Fin (a.len + 1) → B) :
    (tensorAppIso k A B a).hom.hom (mk k x ⊗ₜ mk k y) = mk k fun i ↦ x i ⊗ₜ y i := by
  simp only [tensorAppIso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply, tensorIso_hom,
    ModuleCat.hom_tensorHom]
  rw [TensorProduct.map_tmul, objIso_hom_mk, objIso_hom_mk]
  -- The linear map underlying `LinearEquiv.toModuleIso e` is `e` by definition.
  exact (congrArg _ (tensorDistribEquiv_symm_tmul x y)).trans (objIso_inv_tprod k _)

/-- The action of `Λ_∞` on tuples of pure tensors is the action on both components. -/
private lemma barMap_tmul {a b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → A)
    (y : Fin (b.len + 1) → B) :
    (fun i ↦ barMap f x i ⊗ₜ[k] barMap f y i) = barMap f fun i ↦ x i ⊗ₜ[k] y i := by
  -- Pure tensors are multiplicative in the pair of their factors.
  let φ : A × B →* A ⊗[k] B :=
    ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) : A →* A ⊗[k] B).noncommCoprod
      ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) : B →* A ⊗[k] B)
      fun _ _ ↦ (Commute.one_right _).tmul (Commute.one_left _)
  have hφ (p : A × B) : φ p = p.1 ⊗ₜ p.2 :=
    (MonoidHom.noncommCoprod_apply ..).trans (by simp)
  simpa [ParacyclicCategory.barMap_prodMk, Function.comp_def, hφ] using
    ParacyclicCategory.comp_barMap φ f fun i ↦ (x i, y i)

/-- Morphisms out of a tensor product of terms of cyclic bar constructions agree if they agree on
tensor products of pure tensors. -/
lemma tensor_hom_ext {a : CyclicCategory} {M : ModuleCat.{u} k}
    {f g : (algebraCyclicBar k A).obj (op a) ⊗ (algebraCyclicBar k B).obj (op a) ⟶ M}
    (h : ∀ x y, f.hom (mk k x ⊗ₜ mk k y) = g.hom (mk k x ⊗ₜ mk k y)) : f = g :=
  -- `mk k x` is `tprod k x` by definition.
  ModuleCat.hom_ext <| TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x ↦
    PiTensorProduct.ext <| MultilinearMap.ext fun y ↦ h x y

variable (k A B) in
/-- **The cyclic bar construction of a tensor product.** The cyclic bar construction of
`A ⊗[k] B` is the degreewise tensor product of the cyclic bar constructions of `A` and `B`. -/
def tensorIso :
    algebraCyclicBar k A ⊗ algebraCyclicBar k B ≅ algebraCyclicBar k (A ⊗[k] B) :=
  ConnesCyclicObject.isoMk (fun a ↦ tensorAppIso k A B a.unop) fun a b f ↦
    tensor_hom_ext fun x y ↦ by
      refine map_comp_apply_eq_of_eq_mk (X := algebraCyclicBar k A ⊗ algebraCyclicBar k B)
        (fun a ↦ (tensorAppIso k A B a).hom) f ?_ (tensorAppIso_hom_mk_tmul_mk x y)
          ((tensorAppIso_hom_mk_tmul_mk _ _).trans (congrArg _ (barMap_tmul f x y)))
      rw [Monoidal.tensorObj_map, ModuleCat.hom_tensorHom, TensorProduct.map_tmul]
      -- These are not rewrites for the reason given at `map_comp_apply_eq_of_eq_mk`.
      exact congrArg₂ (· ⊗ₜ ·) (map_toCyclic_map_mk f x) (map_toCyclic_map_mk f y)

/-- The isomorphism regroups the factors of pure tensors. -/
@[simp]
lemma tensorIso_hom_app_mk_tmul_mk {a : CyclicCategory} (x : Fin (a.len + 1) → A)
    (y : Fin (a.len + 1) → B) :
    ModuleCat.Hom.hom (A := (algebraCyclicBar k A).obj (op a) ⊗ (algebraCyclicBar k B).obj (op a))
      ((tensorIso k A B).hom.app (op a)) (mk k x ⊗ₜ mk k y) = mk k fun i ↦ x i ⊗ₜ y i := by
  rw [tensorIso, ConnesCyclicObject.isoMk_hom_app]
  exact tensorAppIso_hom_mk_tmul_mk x y

/-- The inverse isomorphism separates the factors of pure tensors. -/
@[simp]
lemma tensorIso_inv_app_mk {a : CyclicCategory} (x : Fin (a.len + 1) → A)
    (y : Fin (a.len + 1) → B) :
    ModuleCat.Hom.hom (B := (algebraCyclicBar k A).obj (op a) ⊗ (algebraCyclicBar k B).obj (op a))
      ((tensorIso k A B).inv.app (op a)) (mk k fun i ↦ x i ⊗ₜ y i) = mk k x ⊗ₜ mk k y := by
  rw [← tensorIso_hom_app_mk_tmul_mk]
  exact (tensorIso k A B).hom_inv_id_app_apply (op a) _

/-- The cyclic bar construction of a tensor product is natural in both algebras. -/
@[reassoc]
lemma tensorIso_hom_naturality {A' B' : Type u} [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
    (φ : A →ₐ[k] A') (ψ : B →ₐ[k] B') :
    (algebraCyclicBarMap φ ⊗ₘ algebraCyclicBarMap ψ) ≫ (tensorIso k A' B').hom =
      (tensorIso k A B).hom ≫ algebraCyclicBarMap (Algebra.TensorProduct.map φ ψ) := by
  refine NatTrans.ext (funext fun ⟨a⟩ ↦ tensor_hom_ext fun x y ↦ ?_)
  simp [Function.comp_def]

end Tensor

end algebraCyclicBar

end TauCeti
