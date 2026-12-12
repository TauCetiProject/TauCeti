/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.DinatTrans
public import TauCeti.Algebra.Homology.CapProduct
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval
public import TauCeti.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.Abel

/-!
# Cap products of cosimplicial and simplicial objects

Let `C` be a preadditive monoidal category, `A` a cosimplicial object and `B`, `D` simplicial
objects in `C`. A *cap pairing* (`CategoryTheory.CosimplicialObject.CapPairing`) is a dinatural
transformation (Mathlib's `CategoryTheory.DinatTrans`) from the difunctor `(m, n) ↦ Aⁿ ⊗ Bₘ`
(`CategoryTheory.CosimplicialObject.tensorDifunctor`) to `(m, n) ↦ Dₘ`: morphisms
`μ n : Aⁿ ⊗ Bₙ ⟶ Dₙ` such that, for every `α : ⦋m⦌ ⟶ ⦋n⦌`, pairing an element of `Aᵐ` with the
restriction `α^* x` of `x ∈ Bₙ` is restricting along `α` the pairing of `α_* a ∈ Aⁿ` with `x`.

The cap product of `a ∈ Aᵏ` and `x ∈ Bₙ`, for `k + q = n`, pairs the extension of `a` along the
front `k`-face of `⦋n⦌` with `x` and restricts the result to the back `q`-face
(`CategoryTheory.CosimplicialObject.CapPairing.cap`). This is Hatcher's front-face/back-face formula
`σ ⌢ φ = φ(σ|[v₀, …, v_k]) σ|[v_k, …, v_n]` in the generality where cochains need not be
homomorphisms out of the chains into one fixed coefficient object: singular cochains with values in
a local coefficient system form a cosimplicial module, and their pairing with chains twisted by a
second local system, with values in chains twisted by the tensor product, is dinatural. With the
alternating (co)face map differentials it satisfies the boundary formula
`∂(a ⌢ x) = (-1)^k (a ⌢ ∂x - δa ⌢ x)`
(`CategoryTheory.CosimplicialObject.CapPairing.cap_comp_objD`).

## Main definitions and results

* `CategoryTheory.CosimplicialObject.CapPairing`: dinatural pairings `Aⁿ ⊗ Bₙ ⟶ Dₙ`, built from
  their components `CategoryTheory.CosimplicialObject.CapPairing.μ` by
  `CategoryTheory.CosimplicialObject.CapPairing.mk'`.
* `CategoryTheory.CosimplicialObject.CapPairing.cap`: the front-face/back-face cap product.
* `CategoryTheory.CosimplicialObject.CapPairing.cap_comp_objD`: its boundary formula.
* `CategoryTheory.CosimplicialObject.CapPairing.capProduct`: for modules, the induced cap product
  of the alternating (co)face map complexes, which descends to (co)homology.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, the cap product and its boundary formula, and
  Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Opposite

open scoped Simplicial

universe v u

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The difunctor `(m, n) ↦ Aⁿ ⊗ Bₘ` of a cosimplicial object `A` and a simplicial object `B`,
contravariant in `m` and covariant in `n`. -/
-- The body is exposed: the statements of its component lemmas below, and of the component
-- `CapPairing.μ`, type-check only up to unfolding it.
@[expose] def tensorDifunctor (A : CosimplicialObject C) (B : SimplicialObject C) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C :=
  B ⋙ (curriedTensor C).flip ⋙ (Functor.whiskeringLeft _ _ _).obj A

/-- The difunctor `(m, n) ↦ Aⁿ ⊗ Bₘ` on objects. -/
@[simp]
lemma tensorDifunctor_obj_obj (A : CosimplicialObject C) (B : SimplicialObject C)
    (m : SimplexCategoryᵒᵖ) (n : SimplexCategory) :
    ((tensorDifunctor A B).obj m).obj n = A.obj n ⊗ B.obj m :=
  rfl

/-- The difunctor `(m, n) ↦ Aⁿ ⊗ Bₘ` acts on the covariant variable `n` through `A`. -/
@[simp]
lemma tensorDifunctor_obj_map (A : CosimplicialObject C) (B : SimplicialObject C)
    (m : SimplexCategoryᵒᵖ) {n n' : SimplexCategory} (f : n ⟶ n') :
    ((tensorDifunctor A B).obj m).map f = A.map f ▷ B.obj m :=
  rfl

/-- The difunctor `(m, n) ↦ Aⁿ ⊗ Bₘ` acts on the contravariant variable `m` through `B`. -/
@[simp]
lemma tensorDifunctor_map_app (A : CosimplicialObject C) (B : SimplicialObject C)
    {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (n : SimplexCategory) :
    ((tensorDifunctor A B).map g).app n = A.obj n ◁ B.map g :=
  rfl

/-- A **cap pairing** of a cosimplicial object `A` with a simplicial object `B`, with values in a
simplicial object `D`: a dinatural transformation with components `Aⁿ ⊗ Bₙ ⟶ Dₙ`, from the
difunctor `(m, n) ↦ Aⁿ ⊗ Bₘ` to `(m, n) ↦ Dₘ`. For `α : m ⟶ n`, pairing `a ∈ Aᵐ` with the
restriction `α^* x` of `x ∈ Bₙ` is the restriction along `α` of the pairing of the extension
`α_* a ∈ Aⁿ` with `x` (`CategoryTheory.CosimplicialObject.CapPairing.dinaturality_μ`). A cap
pairing is built from such components by `CategoryTheory.CosimplicialObject.CapPairing.mk'`. -/
abbrev CapPairing (A : CosimplicialObject C) (B D : SimplicialObject C) :=
  DinatTrans (tensorDifunctor A B) (D ⋙ Functor.const SimplexCategory)

namespace CapPairing

variable {A : CosimplicialObject C} {B D : SimplicialObject C} (P : CapPairing A B D)

/-- The component of a cap pairing in degree `n`, a morphism `Aⁿ ⊗ Bₙ ⟶ Dₙ`. This is
`DinatTrans.app` with its source and target written as `Aⁿ ⊗ Bₙ` and `Dₙ`; the cap product and
its boundary formula compose it with morphisms of `Aⁿ`, `Bₙ` and `Dₙ`. -/
def μ (n : SimplexCategory) : A.obj n ⊗ B.obj (op n) ⟶ D.obj (op n) :=
  P.app n

/-- The component of a cap pairing as a dinatural transformation is its component
`CategoryTheory.CosimplicialObject.CapPairing.μ`. -/
@[simp]
lemma app_eq_μ (n : SimplexCategory) : P.app n = P.μ n :=
  (rfl)

/-- **Dinaturality of a cap pairing**: for `α : m ⟶ n`, pairing with the restriction along `α` is
restricting along `α` the pairing with the extension along `α`. -/
@[reassoc]
lemma dinaturality_μ {m n : SimplexCategory} (α : m ⟶ n) :
    (A.obj m ◁ B.map α.op) ≫ P.μ m = (A.map α ▷ B.obj (op n)) ≫ P.μ n ≫ D.map α.op := by
  simpa only [tensorDifunctor_obj_obj, tensorDifunctor_obj_map, tensorDifunctor_map_app,
    app_eq_μ, Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj, Functor.const_obj_map,
    Functor.const_map_app, Category.comp_id] using P.dinaturality α

/-- A **cap pairing from its components** `μ n : Aⁿ ⊗ Bₙ ⟶ Dₙ`, given their dinaturality: for
`α : m ⟶ n`, `(Aᵐ ◁ α^*) ≫ μ m = (α_* ▷ Bₙ) ≫ μ n ≫ α^*`. -/
def mk' (μ : ∀ n : SimplexCategory, A.obj n ⊗ B.obj (op n) ⟶ D.obj (op n))
    (hμ : ∀ ⦃m n : SimplexCategory⦄ (α : m ⟶ n),
      (A.obj m ◁ B.map α.op) ≫ μ m = (A.map α ▷ B.obj (op n)) ≫ μ n ≫ D.map α.op) :
    CapPairing A B D where
  app := μ
  dinaturality α := by
    simpa only [tensorDifunctor_obj_obj, tensorDifunctor_obj_map, tensorDifunctor_map_app,
      Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj, Functor.const_obj_map,
      Functor.const_map_app, Category.comp_id] using hμ α

/-- The components of the cap pairing built by
`CategoryTheory.CosimplicialObject.CapPairing.mk'` are the given ones. -/
@[simp]
lemma mk'_μ (μ : ∀ n : SimplexCategory, A.obj n ⊗ B.obj (op n) ⟶ D.obj (op n))
    (hμ : ∀ ⦃m n : SimplexCategory⦄ (α : m ⟶ n),
      (A.obj m ◁ B.map α.op) ≫ μ m = (A.map α ▷ B.obj (op n)) ≫ μ n ≫ D.map α.op)
    (n : SimplexCategory) :
    (mk' μ hμ).μ n = μ n :=
  (rfl)

/-- **The cap product** of a cap pairing, for `k + q = n`: `a ∈ Aᵏ` is extended along the front
`k`-face of `⦋n⦌`, paired with `x ∈ Bₙ`, and the result is restricted to the back `q`-face. -/
def cap (k q n : ℕ) (h : k + q = n) : A.obj ⦋k⦌ ⊗ B _⦋n⦌ ⟶ D _⦋q⦌ :=
  (A.map (SimplexCategory.subinterval 0 k (by omega)) ▷ B _⦋n⦌) ≫ P.μ ⦋n⦌ ≫
    D.map (SimplexCategory.subinterval k q (by omega)).op

/-- The cap product is the extension along the front face, the pairing and the restriction to the
back face. -/
lemma cap_def (k q n : ℕ) (h : k + q = n) :
    P.cap k q n h = (A.map (SimplexCategory.subinterval 0 k (by omega)) ▷ B _⦋n⦌) ≫ P.μ ⦋n⦌ ≫
      D.map (SimplexCategory.subinterval k q (by omega)).op :=
  (rfl)

/-- The term `(A f ▷ B) ≫ μ ≫ D g` through which all terms of the boundary formula are compared. -/
private def term {k q m : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋q⦌ ⟶ ⦋m⦌) : A.obj ⦋k⦌ ⊗ B _⦋m⦌ ⟶ D _⦋q⦌ :=
  (A.map f ▷ B _⦋m⦌) ≫ P.μ ⦋m⦌ ≫ D.map g.op

/-- A face of the input of the cap product moves across the pairing. -/
private lemma whiskerLeft_δ_comp_term {k q m : ℕ} (i : Fin (m + 2)) (f : ⦋k⦌ ⟶ ⦋m⦌)
    (g : ⦋q⦌ ⟶ ⦋m⦌) :
    (A.obj ⦋k⦌ ◁ B.δ i) ≫ term P f g =
      term P (f ≫ SimplexCategory.δ i) (g ≫ SimplexCategory.δ i) := by
  simp only [term, SimplicialObject.δ, op_comp, Functor.map_comp, comp_whiskerRight,
    Category.assoc]
  rw [whisker_exchange_assoc, P.dinaturality_μ_assoc]

/-- A coface of the cochain of the cap product moves into its front face. -/
private lemma δ_whiskerRight_comp_term {k q m : ℕ} (j : Fin (k + 2)) (f : ⦋k + 1⦌ ⟶ ⦋m⦌)
    (g : ⦋q⦌ ⟶ ⦋m⦌) :
    (A.δ j ▷ B _⦋m⦌) ≫ term P f g = term P (SimplexCategory.δ j ≫ f) g := by
  simp only [term, CosimplicialObject.δ, ← comp_whiskerRight_assoc, ← Functor.map_comp]

/-- A face of the output of the cap product is a face of its back face. -/
private lemma term_comp_δ {k q m : ℕ} (j : Fin (q + 2)) (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋q + 1⦌ ⟶ ⦋m⦌) :
    term P f g ≫ D.δ j = term P f (SimplexCategory.δ j ≫ g) := by
  simp only [term, SimplicialObject.δ, Category.assoc, ← Functor.map_comp, ← op_comp]

/-! ### Faces of the front and back faces -/

/-- A positive face of the back face is the back face of a face omitting a later vertex. -/
private lemma δ_succ_comp_subinterval {k q : ℕ} (j : Fin (q + 1)) :
    SimplexCategory.δ j.succ ≫ SimplexCategory.subinterval k (q + 1) (by omega) =
      SimplexCategory.subinterval k q (by omega) ≫
        SimplexCategory.δ (Fin.cast (by omega : k + 1 + (q + 1) = k + q + 2)
          (Fin.natAdd (k + 1) j)) :=
  TauCeti.SimplexCategory.δ_comp_subinterval _ _
    (by simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]; omega) _

/-- A face omitting a vertex of the front `k`-face restricts it to a face of the front
`(k + 1)`-face. -/
private lemma subinterval_comp_δ_castAdd {k q : ℕ} (i : Fin (k + 1)) :
    SimplexCategory.subinterval 0 k (by omega) ≫
        SimplexCategory.δ (Fin.cast (by omega : k + 1 + (q + 1) = k + q + 2)
          (Fin.castAdd (q + 1) i)) =
      SimplexCategory.δ i.castSucc ≫ SimplexCategory.subinterval 0 (k + 1) (by omega) :=
  (TauCeti.SimplexCategory.δ_comp_subinterval _ _
    (by simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd]; omega) _).symm

/-- A face omitting a vertex of the front `k`-face shifts the back `q`-face. -/
private lemma subinterval_comp_δ_castAdd' {k q : ℕ} (i : Fin (k + 1)) :
    SimplexCategory.subinterval k q (by omega) ≫
        SimplexCategory.δ (Fin.cast (by omega : k + 1 + (q + 1) = k + q + 2)
          (Fin.castAdd (q + 1) i)) =
      SimplexCategory.subinterval (k + 1) q (by omega) :=
  TauCeti.SimplexCategory.subinterval_comp_δ_of_le _
    (by simp only [Fin.val_cast, Fin.val_castAdd]; omega) _

/-- A face omitting a vertex after the front `k`-face keeps it. -/
private lemma subinterval_comp_δ_natAdd {k q : ℕ} (j : Fin (q + 1)) :
    SimplexCategory.subinterval 0 k (by omega) ≫
        SimplexCategory.δ (Fin.cast (by omega : k + 1 + (q + 1) = k + q + 2)
          (Fin.natAdd (k + 1) j)) =
      SimplexCategory.subinterval 0 k (by omega) :=
  TauCeti.SimplexCategory.subinterval_comp_δ_of_lt _
    (by simp only [Fin.val_cast, Fin.val_natAdd]; omega) _

variable [Preadditive C] [MonoidalPreadditive C]

/-- **The boundary formula for the cap product** of a cap pairing:
`∂(a ⌢ x) = (-1)^k (a ⌢ ∂x - δa ⌢ x)` for `a` of degree `k`, with the alternating face map
differentials of `B` and `D` and the alternating coface map differential of `A`. -/
theorem cap_comp_objD (k q n : ℕ) (h : k + q = n) :
    P.cap k (q + 1) (n + 1) (by omega) ≫ AlternatingFaceMapComplex.objD D q =
      ((-1 : ℤ) ^ k) • ((A.obj ⦋k⦌ ◁ AlternatingFaceMapComplex.objD B n) ≫ P.cap k q n h -
        (AlternatingCofaceMapComplex.objD A k ▷ B _⦋n + 1⦌) ≫
          P.cap (k + 1) q (n + 1) (by omega)) := by
  subst h
  have hcap : ∀ (a b c : ℕ) (hab : a + b = c),
      P.cap a b c hab = term P (SimplexCategory.subinterval 0 a (by omega))
        (SimplexCategory.subinterval a b (by omega)) := fun _ _ _ _ ↦ rfl
  simp only [hcap, AlternatingFaceMapComplex.objD, AlternatingCofaceMapComplex.objD,
    Preadditive.comp_sum, Preadditive.comp_zsmul, whiskerLeft_sum, whiskerLeft_zsmul,
    sum_whiskerRight, zsmul_whiskerRight, Preadditive.sum_comp, Preadditive.zsmul_comp,
    term_comp_δ, whiskerLeft_δ_comp_term, δ_whiskerRight_comp_term]
  -- The output faces: the zeroth face of the back face, and the faces of the back face.
  rw [Fin.sum_univ_succ, TauCeti.SimplexCategory.δ_zero_comp_subinterval]
  simp only [δ_succ_comp_subinterval]
  -- The input faces split into those omitting a vertex of the front face, which are cofaces of
  -- the cochain, and the others, which keep the front face.
  have hsplit : ∀ F : Fin (k + q + 2) → (A.obj ⦋k⦌ ⊗ B _⦋k + q + 1⦌ ⟶ D _⦋q⦌),
      ∑ i, F i = ∑ i : Fin (k + 1), F (Fin.cast (by omega) (Fin.castAdd (q + 1) i)) +
        ∑ j : Fin (q + 1), F (Fin.cast (by omega) (Fin.natAdd (k + 1) j)) := fun F ↦ by
    rw [← Fin.sum_congr' F (show k + 1 + (q + 1) = k + q + 2 by omega), Fin.sum_univ_add]
  rw [hsplit]
  simp only [subinterval_comp_δ_castAdd, subinterval_comp_δ_castAdd',
    subinterval_comp_δ_natAdd]
  -- The last coface of the cochain keeps the front `k`-face.
  rw [Fin.sum_univ_castSucc (n := k + 1), TauCeti.SimplexCategory.δ_last_comp_subinterval]
  -- What is left is sign bookkeeping: the cofaces of the front face cancel, and the last
  -- coface of the cochain cancels the zeroth face of the output.
  simp only [Fin.val_succ, Fin.val_last, Fin.val_castSucc, Fin.val_zero, Fin.val_cast,
    Fin.val_castAdd, Fin.val_natAdd, pow_zero, one_smul]
  rcases Nat.even_or_odd k with hk | hk <;>
    simp only [pow_add, pow_one, hk.neg_one_pow, one_mul, mul_neg, mul_one, neg_mul, neg_neg,
      neg_smul, one_smul, Finset.sum_neg_distrib, smul_sub, smul_add, smul_neg] <;>
    abel

end CapPairing

section ModuleCat

variable {R : Type u} [CommRing R] {A : CosimplicialObject (ModuleCat.{u} R)}
  {B D : SimplicialObject (ModuleCat.{u} R)}

namespace CapPairing

open TensorProduct in
/-- **The cap product of a cap pairing of modules**, on the alternating (co)face map complexes: the
cap product with `a ∈ Aᵖ` is `x ↦ P.cap (a ⊗ x)`. It satisfies the boundary formula
(`CategoryTheory.CosimplicialObject.CapPairing.cap_comp_objD`), so it descends to the cap product
on (co)homology (`TauCeti.CapProduct.cap`). -/
def capProduct (P : CapPairing A B D) :
    TauCeti.CapProduct R ((alternatingCofaceMapComplex _).obj A)
      ((alternatingFaceMapComplex _).obj B) ((alternatingFaceMapComplex _).obj D) where
  capChain p q n h :=
    { toFun a := ModuleCat.ofHom (TensorProduct.mk R (A.obj ⦋p⦌) (B _⦋n⦌) a) ≫ P.cap p q n h
      map_add' a a' := by
        ext x
        exact (congrArg (P.cap p q n h).hom (TensorProduct.add_tmul (M := A.obj ⦋p⦌)
          (N := B _⦋n⦌) a a' x)).trans (map_add _ _ _)
      map_smul' r a := by
        ext x
        exact (congrArg (P.cap p q n h).hom (TensorProduct.smul_tmul' (M := A.obj ⦋p⦌)
          (N := B _⦋n⦌) r a x).symm).trans (map_smul _ _ _) }
  capChain_comp_d p q n h a := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hd : ((alternatingCofaceMapComplex _).obj A).d p (p + 1) =
        AlternatingCofaceMapComplex.objD A p :=
      AlternatingCofaceMapComplex.obj_d_eq A p
    -- Tensoring with `a` commutes with the differential of `B`, and turns the coboundary of `a`
    -- tensored with `B` into tensoring with the coboundary.
    have h₁ : ModuleCat.ofHom (TensorProduct.mk R (A.obj ⦋p⦌) (B _⦋n + 1⦌) a) ≫
        (A.obj ⦋p⦌ ◁ AlternatingFaceMapComplex.objD B n) =
          AlternatingFaceMapComplex.objD B n ≫
            ModuleCat.ofHom (TensorProduct.mk R (A.obj ⦋p⦌) (B _⦋n⦌) a) := by
      ext x
      exact ModuleCat.MonoidalCategory.whiskerLeft_apply _ _ _ _
    have h₂ : ModuleCat.ofHom (TensorProduct.mk R (A.obj ⦋p⦌) (B _⦋n + 1⦌) a) ≫
        (AlternatingCofaceMapComplex.objD A p ▷ B _⦋n + 1⦌) =
          ModuleCat.ofHom (TensorProduct.mk R (A.obj ⦋p + 1⦌) (B _⦋n + 1⦌)
            (AlternatingCofaceMapComplex.objD A p a)) := by
      ext x
      exact ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _
    rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d, hd, Category.assoc,
      P.cap_comp_objD p q n h, Preadditive.comp_zsmul, Preadditive.comp_sub, reassoc_of% h₁,
      reassoc_of% h₂]

/-- The cap product of a cap pairing of modules on `a ⊗ x`: `a` is extended along the front face,
paired with `x`, and the result restricted to the back face. -/
lemma capProduct_capChain_apply (P : CapPairing A B D) (p q n : ℕ) (h : p + q = n)
    (a : ((alternatingCofaceMapComplex _).obj A).X p)
    (x : ((alternatingFaceMapComplex _).obj B).X n) :
    (P.capProduct.capChain p q n h a).hom x =
      (D.map (SimplexCategory.subinterval p q (by omega)).op).hom ((P.μ ⦋n⦌).hom
        (TensorProduct.tmul R (M := A.obj ⦋n⦌) (N := B _⦋n⦌)
          ((A.map (SimplexCategory.subinterval 0 p (by omega))).hom a) x)) :=
  (rfl)

end CapPairing

end ModuleCat

end CategoryTheory.CosimplicialObject
