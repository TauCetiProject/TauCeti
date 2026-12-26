/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Tuple
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar
public import TauCeti.RingTheory.HochschildHomology.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.RingTheory.TensorProduct.Maps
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

/-- The linear map inserting `1` in position `i` of a pure tensor. -/
private def insertOne {n : ℕ} (i : Fin (n + 2)) :
    (⨂[R] _ : Fin (n + 1), A) →ₗ[R] ⨂[R] _ : Fin (n + 2), A :=
  lift ((tprod R (s := fun _ : Fin (n + 2) ↦ A)).compInsertNth i 1)

variable {R} in
private lemma insertOne_tprod {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1) → A) :
    insertOne R i (tprod R x) = tprod R (i.insertNth (α := fun _ ↦ A) 1 x) := by
  rw [insertOne, lift.tprod, MultilinearMap.compInsertNth_apply]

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
    (fun i ↦ ⟨insertOne R i.succ, fun x ↦ (insertOne_tprod i.succ x).trans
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
    exact ⟨ParacyclicCategory.τ m ≫ f, toCyclic.map_comp _ _, ActsLinearly.comp R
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

/-- A pure tensor with a zero entry is zero. -/
lemma mk_eq_zero {x : Fin (a.len + 1) → A} (i : Fin (a.len + 1)) (hi : x i = 0) : mk R x = 0 :=
  (tprod R).map_coord_zero i hi

variable {R}

/-- Morphisms out of a term of the cyclic bar construction agree if they agree on pure tensors. -/
lemma hom_ext {M : ModuleCat.{max u v} R} {f g : (algebraCyclicBar R A).obj (op a) ⟶ M}
    (h : ∀ x, f.hom (mk R x) = g.hom (mk R x)) : f = g :=
  ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext h))

/-- A morphism of `Λ` acts on pure tensors through any morphism of `Λ_∞` representing it. -/
@[simp]
lemma map_toCyclic_map_mk {a b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → A) :
    ((algebraCyclicBar R A).map (toCyclic.map f).op).hom (mk R (a := toCyclic.obj b) x) =
      mk R (a := toCyclic.obj a) (barMap f x) :=
  barTensorMap_tprod f x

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
  exact objIso_inv_tprod R _

/-- The morphism of cyclic modules induced by a homomorphism of algebras, applying it to every
factor of a pure tensor. -/
def algebraCyclicBarMap (φ : A →ₐ[R] B) : algebraCyclicBar R A ⟶ algebraCyclicBar R B :=
  ConnesCyclicObject.homMk (fun a ↦ algebraCyclicBarMapApp φ a.unop) fun _ _ f ↦
    hom_ext fun x ↦ by
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      -- The next lemmas cannot be used to rewrite, as the lengths of `a` and `toCyclic.obj a` agree
      -- only up to unfolding.
      exact (congrArg _ (map_toCyclic_map_mk f x)).trans <|
        (algebraCyclicBarMapApp_mk φ _).trans <|
          (congrArg (mk R) (ParacyclicCategory.comp_barMap φ f x)).trans <|
            (map_toCyclic_map_mk f _).symm.trans (congrArg _ (algebraCyclicBarMapApp_mk φ x).symm)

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
@[expose, simps]
def algebraCyclicBarCongr (e : A ≃ₐ[R] B) : algebraCyclicBar R A ≅ algebraCyclicBar R B where
  hom := algebraCyclicBarMap e.toAlgHom
  inv := algebraCyclicBarMap e.symm.toAlgHom
  hom_inv_id := by simp [← algebraCyclicBarMap_comp]
  inv_hom_id := by simp [← algebraCyclicBarMap_comp]

end Functoriality

namespace algebraCyclicBar

/-! ### The underlying precyclic and simplicial modules -/

/-- Forgetting the degeneracies of the cyclic bar construction of a unital algebra gives its
precyclic bar construction. -/
def toPrecyclicIso :
    ((ConnesCyclicObject.toCyclicObject _).obj (algebraCyclicBar R A)).toPrecyclic ≅
      precyclicBar R A :=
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
  congrArg (objIso k A (op (.mk n))).inv.hom (finConsEquiv_tmul k (fun _ ↦ A) a₀ x)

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
      mk k (a := .mk n) (Fin.cons a₀ x) :=
  (congrArg (fun f ↦ ModuleCat.Hom.hom f (a₀ ⊗ₜ tprod k x))
    (hochschildSimplicialHom_app k A n)).trans (hochschildSimplicialAppIso_hom_tmul_tprod a₀ x)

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
    (tensorAppIso k A B a).hom.hom (mk k x ⊗ₜ mk k y) = mk k fun i ↦ x i ⊗ₜ y i :=
  congrArg (objIso k (A ⊗[k] B) (op a)).inv.hom (tensorDistribEquiv_symm_tmul x y)

variable (k A B) in
/-- Pure tensors, as a homomorphism of monoids. -/
private def tmulHom : A × B →* A ⊗[k] B where
  toFun p := p.1 ⊗ₜ p.2
  map_one' := rfl
  map_mul' _ _ := (Algebra.TensorProduct.tmul_mul_tmul ..).symm

/-- The action of `Λ_∞` on tuples of pure tensors is the action on both components. -/
private lemma barMap_tmul {a b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → A)
    (y : Fin (b.len + 1) → B) :
    (fun i ↦ barMap f x i ⊗ₜ[k] barMap f y i) = barMap f fun i ↦ x i ⊗ₜ[k] y i := by
  let z i := (x i, y i)
  have h₁ : barMap f x = Prod.fst ∘ barMap f z :=
    (ParacyclicCategory.comp_barMap (MonoidHom.fst A B) f z).symm
  have h₂ : barMap f y = Prod.snd ∘ barMap f z :=
    (ParacyclicCategory.comp_barMap (MonoidHom.snd A B) f z).symm
  rw [h₁, h₂]
  exact ParacyclicCategory.comp_barMap (tmulHom k A B) f z

/-- Morphisms out of a tensor product of terms of cyclic bar constructions agree if they agree on
tensor products of pure tensors. -/
lemma tensor_hom_ext {a : CyclicCategory} {M : ModuleCat.{u} k}
    {f g : (algebraCyclicBar k A).obj (op a) ⊗ (algebraCyclicBar k B).obj (op a) ⟶ M}
    (h : ∀ x y, f.hom (mk k x ⊗ₜ mk k y) = g.hom (mk k x ⊗ₜ mk k y)) : f = g :=
  ModuleCat.hom_ext <| TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x ↦
    PiTensorProduct.ext <| MultilinearMap.ext fun y ↦ h x y

variable (k A B) in
/-- **The cyclic bar construction of a tensor product.** The cyclic bar construction of
`A ⊗[k] B` is the degreewise tensor product of the cyclic bar constructions of `A` and `B`. -/
def tensorIso :
    algebraCyclicBar k A ⊗ algebraCyclicBar k B ≅ algebraCyclicBar k (A ⊗[k] B) :=
  ConnesCyclicObject.isoMk (fun a ↦ tensorAppIso k A B a.unop) fun a b f ↦
    tensor_hom_ext fun x y ↦ by
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      exact (congrArg (tensorAppIso k A B _).hom.hom (congrArg₂ (· ⊗ₜ ·)
          (map_toCyclic_map_mk f x) (map_toCyclic_map_mk f y))).trans <|
        (tensorAppIso_hom_mk_tmul_mk _ _).trans <| (congrArg (mk k) (barMap_tmul f x y)).trans <|
          (map_toCyclic_map_mk f _).symm.trans
            (congrArg _ (tensorAppIso_hom_mk_tmul_mk x y).symm)

/-- The isomorphism regroups the factors of pure tensors. -/
lemma tensorIso_hom_app_mk_tmul_mk {a : CyclicCategory} (x : Fin (a.len + 1) → A)
    (y : Fin (a.len + 1) → B) :
    ((tensorIso k A B).hom.app (op a)).hom (mk k x ⊗ₜ mk k y) = mk k fun i ↦ x i ⊗ₜ y i :=
  tensorAppIso_hom_mk_tmul_mk x y

/-- The inverse isomorphism separates the factors of pure tensors. -/
lemma tensorIso_inv_app_mk {a : CyclicCategory} (x : Fin (a.len + 1) → A)
    (y : Fin (a.len + 1) → B) :
    ((tensorIso k A B).inv.app (op a)).hom (mk k fun i ↦ x i ⊗ₜ y i) = mk k x ⊗ₜ mk k y := by
  rw [← tensorIso_hom_app_mk_tmul_mk]
  exact (tensorIso k A B).hom_inv_id_app_apply (op a) _

/-- The cyclic bar construction of a tensor product is natural in both algebras. -/
@[reassoc]
lemma tensorIso_hom_naturality {A' B' : Type u} [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
    (φ : A →ₐ[k] A') (ψ : B →ₐ[k] B') :
    (algebraCyclicBarMap φ ⊗ₘ algebraCyclicBarMap ψ) ≫ (tensorIso k A' B').hom =
      (tensorIso k A B).hom ≫ algebraCyclicBarMap (Algebra.TensorProduct.map φ ψ) := by
  refine NatTrans.ext (funext fun ⟨a⟩ ↦ tensor_hom_ext fun x y ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, tensorIso_hom_app_mk_tmul_mk,
    algebraCyclicBarMap_app_mk]
  -- The tensor product of morphisms of cyclic modules is degreewise the tensor product of linear
  -- maps by definition.
  exact (congrArg ((tensorIso k A' B').hom.app (op a)).hom (congrArg₂ (· ⊗ₜ ·)
    (algebraCyclicBarMap_app_mk φ x) (algebraCyclicBarMap_app_mk ψ y))).trans <|
      (tensorIso_hom_app_mk_tmul_mk _ _).trans <|
        congrArg _ (funext fun i ↦ (Algebra.TensorProduct.map_tmul φ ψ (x i) (y i)).symm)

end Tensor

end algebraCyclicBar

end TauCeti
