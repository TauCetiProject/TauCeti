/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval
public import TauCeti.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.Abel

/-!
# Cup products of cosimplicial objects

Let `C` be a monoidal category and `A`, `B`, `D` cosimplicial objects in `C`. A *cup pairing*
(`CategoryTheory.CosimplicialObject.CupPairing`) is a family of morphisms `μ n : Aⁿ ⊗ Bⁿ ⟶ Dⁿ`,
natural in `n`: a morphism of cosimplicial objects from the degreewise tensor product of `A` and
`B` to `D`.

The cup product of `a ∈ Aᵖ` and `b ∈ B^q`, for `p + q = n`, extends `a` along the front `p`-face
`0, …, p` of `⦋n⦌` and `b` along the back `q`-face `p, …, n`, and pairs the results in degree `n`
(`CategoryTheory.CosimplicialObject.CupPairing.cup`). This is the Alexander–Whitney formula
`(φ ⌣ ψ)(σ) = φ(σ|[v₀, …, v_p]) ψ(σ|[v_p, …, v_n])` in the generality where cochains need not be
homomorphisms out of the chains into a fixed coefficient object: singular cochains with values in
a local coefficient system form a cosimplicial module, and a pairing `L ⊗ K ⟶ P` of local systems
pairs them degreewise. With the alternating coface map differentials it satisfies the Leibniz rule
`δ(a ⌣ b) = δa ⌣ b + (-1)^p a ⌣ δb` (`CategoryTheory.CosimplicialObject.CupPairing.cup_comp_objD`).

Cup products are associative whenever the pairings are
(`CategoryTheory.CosimplicialObject.CupPairing.cup_assoc`): the front and back faces of a front or
back face are again front faces, middle faces or back faces.

For modules, the cup product is a bilinear map on the alternating coface map complexes
(`CategoryTheory.CosimplicialObject.CupPairing.cupBilin`) obeying the Leibniz rule
(`CategoryTheory.CosimplicialObject.CupPairing.d_cupBilin`), the hypothesis under which
`TauCeti.CochainComplex.moduleCatHomologyMap₂` gives the product on cohomology.

## Main definitions and results

* `CategoryTheory.CosimplicialObject.CupPairing`: natural pairings `Aⁿ ⊗ Bⁿ ⟶ Dⁿ`, the morphisms
  `A ⊗ B ⟶ D` for the pointwise tensor product of functors.
* `CategoryTheory.CosimplicialObject.CupPairing.cup`: the front-face/back-face cup product.
* `CategoryTheory.CosimplicialObject.CupPairing.cup_comp_objD`: its Leibniz rule.
* `CategoryTheory.CosimplicialObject.CupPairing.cup_assoc`: its associativity.
* `CategoryTheory.CosimplicialObject.CupPairing.cupBilin`: for modules, the cup product as a
  bilinear map of cochains, with its Leibniz rule
  `CategoryTheory.CosimplicialObject.CupPairing.d_cupBilin`, its associativity
  `CategoryTheory.CosimplicialObject.CupPairing.cupBilin_assoc` and its units
  `CategoryTheory.CosimplicialObject.CupPairing.cupBilin_unit_left` and
  `CategoryTheory.CosimplicialObject.CupPairing.cupBilin_unit_right`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2, the cup product and Lemma 3.6, and Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

open scoped Simplicial

universe v u

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A **cup pairing** of cosimplicial objects `A` and `B` with values in `D`: a morphism of
cosimplicial objects from the degreewise tensor product of `A` and `B` to `D`, that is, morphisms
`μ n : Aⁿ ⊗ Bⁿ ⟶ Dⁿ` natural in `n` (`CategoryTheory.CosimplicialObject.CupPairing.naturality_μ`).
A cup pairing is built from such components by `CategoryTheory.CosimplicialObject.CupPairing.mk'`.
-/
abbrev CupPairing (A B D : CosimplicialObject C) :=
  (A : SimplexCategory ⥤ C) ⊗ B ⟶ D

namespace CupPairing

variable {A B D : CosimplicialObject C} (P : CupPairing A B D)

/-- The component of a cup pairing in degree `n`, a morphism `Aⁿ ⊗ Bⁿ ⟶ Dⁿ`. This is
`NatTrans.app` with its source written as `Aⁿ ⊗ Bⁿ`. -/
def μ (n : SimplexCategory) : A.obj n ⊗ B.obj n ⟶ D.obj n :=
  P.app n

/-- The component of a cup pairing as a natural transformation is its component
`CategoryTheory.CosimplicialObject.CupPairing.μ`. -/
@[simp]
lemma app_eq_μ (n : SimplexCategory) : P.app n = P.μ n :=
  (rfl)

/-- **Naturality of a cup pairing**: pairing the images under `α` is the image under `α` of the
pairing. -/
@[reassoc]
lemma naturality_μ ⦃m n : SimplexCategory⦄ (α : m ⟶ n) :
    (A.map α ⊗ₘ B.map α) ≫ P.μ n = P.μ m ≫ D.map α :=
  P.naturality α

/-- Two cup pairings with the same components are equal. -/
@[ext]
lemma ext {P Q : CupPairing A B D} (h : ∀ n, P.μ n = Q.μ n) : P = Q :=
  NatTrans.ext (funext h)

/-- A **cup pairing from its components** `μ n : Aⁿ ⊗ Bⁿ ⟶ Dⁿ`, given their naturality: for
`α : m ⟶ n`, `(α_* ⊗ α_*) ≫ μ n = μ m ≫ α_*`. -/
def mk' (μ : ∀ n : SimplexCategory, A.obj n ⊗ B.obj n ⟶ D.obj n)
    (hμ : ∀ ⦃m n : SimplexCategory⦄ (α : m ⟶ n), (A.map α ⊗ₘ B.map α) ≫ μ n = μ m ≫ D.map α) :
    CupPairing A B D where
  app := μ
  naturality := hμ

/-- The components of the cup pairing built by
`CategoryTheory.CosimplicialObject.CupPairing.mk'` are the given ones. -/
@[simp]
lemma mk'_μ (μ : ∀ n : SimplexCategory, A.obj n ⊗ B.obj n ⟶ D.obj n)
    (hμ : ∀ ⦃m n : SimplexCategory⦄ (α : m ⟶ n), (A.map α ⊗ₘ B.map α) ≫ μ n = μ m ≫ D.map α)
    (n : SimplexCategory) :
    (mk' μ hμ).μ n = μ n :=
  (rfl)

/-- **The cup product** of a cup pairing, for `p + q = n`: `a ∈ Aᵖ` is extended along the front
`p`-face `0, …, p` of `⦋n⦌`, `b ∈ B^q` along the back `q`-face `p, …, n`, and the two are paired in
degree `n`. -/
def cup (p q n : ℕ) (h : p + q = n) : A.obj ⦋p⦌ ⊗ B.obj ⦋q⦌ ⟶ D.obj ⦋n⦌ :=
  (A.map (SimplexCategory.subinterval 0 p (by omega)) ⊗ₘ
    B.map (SimplexCategory.subinterval p q (by omega))) ≫ P.μ ⦋n⦌

/-- The cup product is the extension along the front and back faces followed by the pairing. -/
lemma cup_def (p q n : ℕ) (h : p + q = n) :
    P.cup p q n h = (A.map (SimplexCategory.subinterval 0 p (by omega)) ⊗ₘ
      B.map (SimplexCategory.subinterval p q (by omega))) ≫ P.μ ⦋n⦌ :=
  (rfl)

/-- The term `(A f ⊗ B g) ≫ μ` through which all terms of the Leibniz rule are compared. -/
private def term {a b m : ℕ} (f : ⦋a⦌ ⟶ ⦋m⦌) (g : ⦋b⦌ ⟶ ⦋m⦌) : A.obj ⦋a⦌ ⊗ B.obj ⦋b⦌ ⟶ D.obj ⦋m⦌ :=
  (A.map f ⊗ₘ B.map g) ≫ P.μ ⦋m⦌

/-- A coface of the output of the cup product moves into both faces. -/
private lemma term_comp_δ {a b m : ℕ} (i : Fin (m + 2)) (f : ⦋a⦌ ⟶ ⦋m⦌) (g : ⦋b⦌ ⟶ ⦋m⦌) :
    term P f g ≫ D.δ i = term P (f ≫ SimplexCategory.δ i) (g ≫ SimplexCategory.δ i) := by
  simp only [term, CosimplicialObject.δ, Category.assoc, ← P.naturality_μ,
    tensorHom_comp_tensorHom_assoc, Functor.map_comp]

/-- A coface of the first factor moves into its face. -/
private lemma δ_whiskerRight_comp_term {a b m : ℕ} (j : Fin (a + 2)) (f : ⦋a + 1⦌ ⟶ ⦋m⦌)
    (g : ⦋b⦌ ⟶ ⦋m⦌) :
    (A.δ j ▷ B.obj ⦋b⦌) ≫ term P f g = term P (SimplexCategory.δ j ≫ f) g := by
  simp only [term, CosimplicialObject.δ, whiskerRight_comp_tensorHom_assoc, Functor.map_comp]

/-- A coface of the second factor moves into its face. -/
private lemma whiskerLeft_δ_comp_term {a b m : ℕ} (j : Fin (b + 2)) (f : ⦋a⦌ ⟶ ⦋m⦌)
    (g : ⦋b + 1⦌ ⟶ ⦋m⦌) :
    (A.obj ⦋a⦌ ◁ B.δ j) ≫ term P f g = term P f (SimplexCategory.δ j ≫ g) := by
  simp only [term, CosimplicialObject.δ, whiskerLeft_comp_tensorHom_assoc, Functor.map_comp]

/-- A cup product followed by a pairing is the extension along the two faces composed with the
second face, followed by the pairings. -/
private lemma cup_whiskerRight_comp_cup_aux {E G : CosimplicialObject C} (Q : CupPairing D E G)
    {p q r m n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) :
    (P.cup p q m h₁ ▷ E.obj ⦋r⦌) ≫ Q.cup m r n h₂ =
      ((A.map (SimplexCategory.subinterval 0 p (by omega)) ⊗ₘ
          B.map (SimplexCategory.subinterval p q (by omega))) ⊗ₘ
        E.map (SimplexCategory.subinterval m r (by omega))) ≫ (P.μ ⦋n⦌ ▷ E.obj ⦋n⦌) ≫ Q.μ ⦋n⦌ := by
  rw [cup_def, cup_def, whiskerRight_comp_tensorHom_assoc, Category.assoc, ← P.naturality_μ,
    tensorHom_comp_tensorHom_assoc, ← Functor.map_comp, ← Functor.map_comp,
    TauCeti.SimplexCategory.subinterval_comp_subinterval 0 p 0 0 _ _ rfl,
    TauCeti.SimplexCategory.subinterval_comp_subinterval p q 0 p _ _ (zero_add p),
    tensorHom_comp_whiskerRight_assoc]

/-- A pairing followed by a cup product is the extension along the first face and along the two
faces composed with the second face, followed by the pairings. -/
private lemma whiskerLeft_cup_comp_cup_aux {E H : CosimplicialObject C} {G : CosimplicialObject C}
    (Q : CupPairing B E H) (Q' : CupPairing A H G) {p q r l n : ℕ} (h₃ : q + r = l)
    (h₄ : p + l = n) :
    (A.obj ⦋p⦌ ◁ Q.cup q r l h₃) ≫ Q'.cup p l n h₄ =
      (A.map (SimplexCategory.subinterval 0 p (by omega)) ⊗ₘ
        (B.map (SimplexCategory.subinterval p q (by omega)) ⊗ₘ
          E.map (SimplexCategory.subinterval (p + q) r (by omega)))) ≫
        (A.obj ⦋n⦌ ◁ Q.μ ⦋n⦌) ≫ Q'.μ ⦋n⦌ := by
  rw [cup_def, cup_def, whiskerLeft_comp_tensorHom_assoc, Category.assoc, ← Q.naturality_μ,
    tensorHom_comp_tensorHom_assoc, ← Functor.map_comp, ← Functor.map_comp,
    TauCeti.SimplexCategory.subinterval_comp_subinterval 0 q p p _ _ (add_zero p),
    TauCeti.SimplexCategory.subinterval_comp_subinterval q r p (p + q) _ _ rfl,
    tensorHom_comp_whiskerLeft_assoc]

/-- **Associativity of the cup product**: for cup pairings `P₁ : A ⊗ B → D`, `P₂ : D ⊗ E → G`,
`P₃ : B ⊗ E → H` and `P₄ : A ⊗ H → G` whose two composites agree up to the associator in every
degree, `(a ⌣₁ b) ⌣₂ c = a ⌣₄ (b ⌣₃ c)`. -/
theorem cup_assoc {E G H : CosimplicialObject C} (P₂ : CupPairing D E G) (P₃ : CupPairing B E H)
    (P₄ : CupPairing A H G)
    (hP : ∀ n, (P.μ n ▷ E.obj n) ≫ P₂.μ n = (α_ _ _ _).hom ≫ (A.obj n ◁ P₃.μ n) ≫ P₄.μ n)
    {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l) (h₄ : p + l = n) :
    (P.cup p q m h₁ ▷ E.obj ⦋r⦌) ≫ P₂.cup m r n h₂ =
      (α_ _ _ _).hom ≫ (A.obj ⦋p⦌ ◁ P₃.cup q r l h₃) ≫ P₄.cup p l n h₄ := by
  subst h₁
  rw [cup_whiskerRight_comp_cup_aux, hP, associator_naturality_assoc,
    whiskerLeft_cup_comp_cup_aux]

variable [Preadditive C] [MonoidalPreadditive C]

/-- **The Leibniz rule for the cup product** of a cup pairing:
`δ(a ⌣ b) = δa ⌣ b + (-1)^p a ⌣ δb` for `a` of degree `p`, with the alternating coface map
differentials of `A`, `B` and `D`. -/
theorem cup_comp_objD (p q n : ℕ) (h : p + q = n) :
    P.cup p q n h ≫ AlternatingCofaceMapComplex.objD D n =
      (AlternatingCofaceMapComplex.objD A p ▷ B.obj ⦋q⦌) ≫ P.cup (p + 1) q (n + 1) (by omega) +
        ((-1 : ℤ) ^ p) • ((A.obj ⦋p⦌ ◁ AlternatingCofaceMapComplex.objD B q) ≫
          P.cup p (q + 1) (n + 1) (by omega)) := by
  subst h
  have hcup : ∀ (a b c : ℕ) (hab : a + b = c),
      P.cup a b c hab = term P (SimplexCategory.subinterval 0 a (by omega))
        (SimplexCategory.subinterval a b (by omega)) := fun _ _ _ _ ↦ rfl
  simp only [hcup, AlternatingCofaceMapComplex.objD, Preadditive.comp_sum, Preadditive.comp_zsmul,
    whiskerLeft_sum, whiskerLeft_zsmul, sum_whiskerRight, zsmul_whiskerRight, Preadditive.sum_comp,
    Preadditive.zsmul_comp, term_comp_δ, whiskerLeft_δ_comp_term, δ_whiskerRight_comp_term]
  -- The cofaces of the output split into those omitting a vertex of the front face and the others,
  -- which omit a vertex of the back face other than its first one.
  have hsplit : ∀ F : Fin (p + q + 2) → (A.obj ⦋p⦌ ⊗ B.obj ⦋q⦌ ⟶ D.obj ⦋p + q + 1⦌),
      ∑ i, F i = ∑ i : Fin (p + 1), F (Fin.cast (by omega) (Fin.castAdd (q + 1) i)) +
        ∑ j : Fin (q + 1), F (Fin.cast (by omega) (Fin.natAdd (p + 1) j)) := fun F ↦ by
    rw [← Fin.sum_congr' F (show p + 1 + (q + 1) = p + q + 2 by omega), Fin.sum_univ_add]
  rw [hsplit]
  simp only [TauCeti.SimplexCategory.subinterval_zero_comp_δ_castAdd,
    TauCeti.SimplexCategory.subinterval_comp_δ_castAdd,
    TauCeti.SimplexCategory.subinterval_zero_comp_δ_natAdd,
    ← TauCeti.SimplexCategory.δ_succ_comp_subinterval]
  -- The last coface of the first factor keeps its front `p`-face, and the zeroth coface of the
  -- second factor shifts its back face; these two terms cancel.
  rw [Fin.sum_univ_castSucc (n := p + 1), TauCeti.SimplexCategory.δ_last_comp_subinterval,
    Fin.sum_univ_succ (n := q + 1), TauCeti.SimplexCategory.δ_zero_comp_subinterval]
  simp only [Fin.val_succ, Fin.val_last, Fin.val_castSucc, Fin.val_zero, Fin.val_cast,
    Fin.val_castAdd, Fin.val_natAdd, pow_zero, one_smul, smul_add, Finset.smul_sum, smul_smul,
    ← pow_add]
  rcases Nat.even_or_odd p with hp | hp <;>
    simp only [pow_add, pow_one, hp.neg_one_pow, one_mul, mul_neg, mul_one, neg_mul, neg_neg,
      neg_smul, one_smul, Finset.sum_neg_distrib] <;>
    abel

end CupPairing

section ModuleCat

variable {R : Type u} [CommRing R] {A B D : CosimplicialObject (ModuleCat.{u} R)}

namespace CupPairing

variable (P : CupPairing A B D)

/-- **The cup product of a cup pairing of modules**, as a bilinear map of cochains of the
alternating coface map complexes: `a ⌣ b` is `P.cup (a ⊗ b)`. -/
def cupBilin (p q n : ℕ) (h : p + q = n) :
    ((alternatingCofaceMapComplex _).obj A).X p →ₗ[R]
      ((alternatingCofaceMapComplex _).obj B).X q →ₗ[R]
        ((alternatingCofaceMapComplex _).obj D).X n :=
  (TensorProduct.mk R (A.obj ⦋p⦌) (B.obj ⦋q⦌)).compr₂ (P.cup p q n h).hom

/-- The bilinear cup product of `a` and `b` is the cup product of `a ⊗ b`. -/
lemma cupBilin_apply (p q n : ℕ) (h : p + q = n) (a : ((alternatingCofaceMapComplex _).obj A).X p)
    (b : ((alternatingCofaceMapComplex _).obj B).X q) :
    P.cupBilin p q n h a b =
      (P.μ ⦋n⦌).hom (TensorProduct.tmul R (M := A.obj ⦋n⦌) (N := B.obj ⦋n⦌)
        ((A.map (SimplexCategory.subinterval 0 p (by omega))).hom a)
        ((B.map (SimplexCategory.subinterval p q (by omega))).hom b)) :=
  (rfl)

/-- The bilinear cup product of `a` and `b` is the cup product morphism applied to `a ⊗ b`. -/
lemma cupBilin_apply_eq_cup (p q n : ℕ) (h : p + q = n)
    (a : ((alternatingCofaceMapComplex _).obj A).X p)
    (b : ((alternatingCofaceMapComplex _).obj B).X q) :
    P.cupBilin p q n h a b = (P.cup p q n h).hom (a ⊗ₜ b) :=
  (rfl)

/-- **Associativity of the bilinear cup product**: for cup pairings whose composites agree up to the
associator in every degree, `(a ⌣₁ b) ⌣₂ c = a ⌣₄ (b ⌣₃ c)`. -/
theorem cupBilin_assoc {E G H : CosimplicialObject (ModuleCat.{u} R)} (P₂ : CupPairing D E G)
    (P₃ : CupPairing B E H) (P₄ : CupPairing A H G)
    (hP : ∀ n, (P.μ n ▷ E.obj n) ≫ P₂.μ n = (α_ _ _ _).hom ≫ (A.obj n ◁ P₃.μ n) ≫ P₄.μ n)
    {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
    (a : ((alternatingCofaceMapComplex _).obj A).X p)
    (b : ((alternatingCofaceMapComplex _).obj B).X q)
    (c : ((alternatingCofaceMapComplex _).obj E).X r) :
    P₂.cupBilin m r n h₂ (P.cupBilin p q m h₁ a b) c =
      P₄.cupBilin p l n h₄ a (P₃.cupBilin q r l h₃ b c) :=
  congrArg (fun g ↦ g.hom ((a ⊗ₜ b) ⊗ₜ c)) (P.cup_assoc P₂ P₃ P₄ hP h₁ h₂ h₃ h₄)

/-- **A left unit for the bilinear cup product**: if `e ∈ A⁰`, extended along the initial vertex of
every `⦋n⦌`, pairs every `b ∈ Bⁿ` to `b`, then `e ⌣ b = b`. -/
lemma cupBilin_unit_left (P : CupPairing A B B) (e : ((alternatingCofaceMapComplex _).obj A).X 0)
    (he : ∀ (n : ℕ) (b : B.obj ⦋n⦌),
      (P.μ ⦋n⦌).hom ((A.map (SimplexCategory.subinterval 0 0 (Nat.zero_le n))).hom e ⊗ₜ b) = b)
    {q : ℕ} (b : ((alternatingCofaceMapComplex _).obj B).X q) :
    P.cupBilin 0 q q (zero_add q) e b = b := by
  rw [cupBilin_apply, TauCeti.SimplexCategory.subinterval_zero_eq_id, Functor.map_id]
  exact he q b

/-- **A right unit for the bilinear cup product**: if `e ∈ B⁰`, extended along the last vertex of
every `⦋n⦌`, pairs every `a ∈ Aⁿ` to `a`, then `a ⌣ e = a`. -/
lemma cupBilin_unit_right (P : CupPairing A B A) (e : ((alternatingCofaceMapComplex _).obj B).X 0)
    (he : ∀ (n : ℕ) (a : A.obj ⦋n⦌),
      (P.μ ⦋n⦌).hom (a ⊗ₜ (B.map (SimplexCategory.subinterval n 0 (by omega))).hom e) = a)
    {p : ℕ} (a : ((alternatingCofaceMapComplex _).obj A).X p) :
    P.cupBilin p 0 p (add_zero p) a e = a := by
  rw [cupBilin_apply, TauCeti.SimplexCategory.subinterval_zero_eq_id, Functor.map_id]
  exact he p a

/-- **The Leibniz rule for the bilinear cup product**: `d(a ⌣ b) = da ⌣ b + (-1)^p a ⌣ db` for
`a` of degree `p`. This is the hypothesis of `TauCeti.CochainComplex.moduleCatHomologyMap₂`. -/
theorem d_cupBilin (p q n : ℕ) (h : p + q = n) (a : ((alternatingCofaceMapComplex _).obj A).X p)
    (b : ((alternatingCofaceMapComplex _).obj B).X q) :
    (((alternatingCofaceMapComplex _).obj D).d n (n + 1)).hom (P.cupBilin p q n h a b) =
      P.cupBilin (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((((alternatingCofaceMapComplex _).obj A).d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • P.cupBilin p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h))
          a ((((alternatingCofaceMapComplex _).obj B).d q (q + 1)).hom b) := by
  have hd : ∀ (X : CosimplicialObject (ModuleCat.{u} R)) (m : ℕ),
      ((alternatingCofaceMapComplex _).obj X).d m (m + 1) = AlternatingCofaceMapComplex.objD X m :=
    fun X m ↦ AlternatingCofaceMapComplex.obj_d_eq X m
  -- Tensoring with `b` turns the coboundary of `a` tensored with `B` into tensoring the coboundary,
  -- and likewise on the other side.
  have h₁ : (AlternatingCofaceMapComplex.objD A p ▷ B.obj ⦋q⦌).hom (a ⊗ₜ b) =
      (AlternatingCofaceMapComplex.objD A p).hom a ⊗ₜ b :=
    ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _
  have h₂ : (A.obj ⦋p⦌ ◁ AlternatingCofaceMapComplex.objD B q).hom (a ⊗ₜ b) =
      a ⊗ₜ (AlternatingCofaceMapComplex.objD B q).hom b :=
    ModuleCat.MonoidalCategory.whiskerLeft_apply _ _ _ _
  have e := congrArg (fun f ↦ f.hom (a ⊗ₜ b)) (P.cup_comp_objD p q n h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply, h₁, h₂] at e
  rw [hd, hd, hd]
  exact e

end CupPairing

end ModuleCat

end CategoryTheory.CosimplicialObject
