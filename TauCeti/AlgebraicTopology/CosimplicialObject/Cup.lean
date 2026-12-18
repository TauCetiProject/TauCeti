/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval
public import TauCeti.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Fin.Basic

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

The cup product is graded commutative up to a coboundary, by Steenrod's cup-one product
(`CategoryTheory.CosimplicialObject.CupPairing.cupOne`). For `p + q = n + 1` it sends `a ∈ Aᵖ` and
`b ∈ B^q` to

`a ⌣₁ b = ∑_{0 ≤ i < p} (-1)^(pq + p + i(q + 1)) a|[0, …, i, i + q, …, n] · b|[i, …, i + q]`,

and for a cup pairing `P'` of `B` and `A` that is `P` up to the braiding its coboundary is

`δ(a ⌣₁ b) = δa ⌣₁ b + (-1)^p a ⌣₁ δb + (-1)^(p + q + 1) a ⌣ b + (-1)^(pq + p + q) b ⌣ a`

(`CategoryTheory.CosimplicialObject.CupPairing.cupOne_comp_objD`), the last cup product being that
of `P'`. The cofaces of a term of `a ⌣₁ b` omit a vertex before, inside or after the subinterval
`i, …, i + q`, and these are the terms of `δa ⌣₁ b` and of `a ⌣₁ δb` whose coface does not touch the
ends `i` and `i + q` of the subinterval. The remaining terms of these two cancel in pairs, except
for two, which are `a ⌣ b` and `b ⌣ a`. Only cofaces and codegeneracies of the simplex category
are involved, so the formula holds for every cup pairing, in particular for singular cochains with
values in local systems. For modules it follows that `b ⌣ a - (-1)^(pq) a ⌣ b` is a coboundary for
cocycles `a` and `b`
(`CategoryTheory.CosimplicialObject.CupPairing.cupBilin_sub_zsmul_cupBilin_mem_range`).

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
* `CategoryTheory.CosimplicialObject.CupPairing.cupOne`: Steenrod's cup-one product.
* `CategoryTheory.CosimplicialObject.CupPairing.cupOne_comp_objD`: its coboundary formula.
* `CategoryTheory.CosimplicialObject.CupPairing.cupBilin_sub_zsmul_cupBilin_mem_range`: for
  modules, graded commutativity of the cup product of cocycles up to a coboundary.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2, the cup product and Lemma 3.6, and Section 3.H.
* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) 48 (1947),
  290–320, for the cup-`i` products and their coboundary formula.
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

/-! ### Steenrod's cup-one product -/

/-- The morphism `⦋a⦌ ⟶ ⦋b⦌` sending `j` to `min (f j) b`, for a monotone function `f` of natural
numbers. Every map of the cup-one product and of its coboundary formula is of this form, and two
such maps are compared by their values. -/
private def ofNat (a b : ℕ) (f : ℕ → ℕ) (hf : Monotone f) : ⦋a⦌ ⟶ ⦋b⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ ⟨min (f j) b, by omega⟩, fun _ _ hxy ↦ by
    simp only [Fin.mk_le_mk]
    exact min_le_min_right b (hf (Fin.le_def.1 hxy))⟩

private lemma val_ofNat (a b : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (j : Fin (a + 1)) :
    ((ofNat a b f hf).toOrderHom j : ℕ) = min (f j) b :=
  (rfl)

private lemma hom_ext_val {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ j : Fin (a + 1), (f.toOrderHom j : ℕ) = (g.toOrderHom j : ℕ)) : f = g := by
  ext j : 3
  exact Fin.ext (h j)

private lemma ofNat_congr {a b : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ j ≤ a, min (f j) b = min (g j) b) : ofNat a b f hf = ofNat a b g hg :=
  hom_ext_val fun j ↦ h j (Nat.lt_succ_iff.1 j.isLt)

private lemma ofNat_comp_ofNat {a b c : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g) :
    ofNat a b f hf ≫ ofNat b c g hg =
      ofNat a c (fun j ↦ g (min (f j) b)) fun _ _ hxy ↦ hg (min_le_min_right b (hf hxy)) :=
  hom_ext_val fun _ ↦ (rfl)

/-- The values of the map `⦋p⦌ ⟶ ⦋n⦌` of the cup-one product that is the identity up to `i` and
then jumps over the `q - 1` vertices `i + 1, …, i + q - 1`. -/
private def frontFun (q i j : ℕ) : ℕ := if j ≤ i then j else j + q - 1

private lemma monotone_frontFun (q i : ℕ) : Monotone (frontFun q i) := fun x y hxy ↦ by
  simp only [frontFun]
  split_ifs <;> omega

/-- The values of the coface map omitting the vertex `k`. -/
private def faceFun (k j : ℕ) : ℕ := if j < k then j else j + 1

private lemma monotone_faceFun (k : ℕ) : Monotone (faceFun k) := fun x y hxy ↦ by
  simp only [faceFun]
  split_ifs <;> omega

/-- The map `⦋p⦌ ⟶ ⦋n⦌` that is the identity on `0, …, i` and sends `j > i` to `j + q - 1`. -/
private def front (p q n i : ℕ) : ⦋p⦌ ⟶ ⦋n⦌ := ofNat p n (frontFun q i) (monotone_frontFun q i)

private lemma monotone_add_const (i : ℕ) : Monotone (· + i) := fun _ _ hxy ↦
  Nat.add_le_add_right hxy i

/-- The map `⦋q⦌ ⟶ ⦋n⦌` onto the vertices `i, …, i + q`. -/
private def back (q n i : ℕ) : ⦋q⦌ ⟶ ⦋n⦌ := ofNat q n (· + i) (monotone_add_const i)

/-- The coface map `⦋m⦌ ⟶ ⦋m + 1⦌` omitting the vertex `k`, indexed by a natural number. -/
private def face (m k : ℕ) : ⦋m⦌ ⟶ ⦋m + 1⦌ := ofNat m (m + 1) (faceFun k) (monotone_faceFun k)

private lemma δ_eq_face {m : ℕ} (k : Fin (m + 2)) : SimplexCategory.δ k = face m k :=
  hom_ext_val fun j ↦ by
    rw [face, val_ofNat, faceFun]
    exact (Fin.val_succAbove k j).trans (by split_ifs <;> omega)

private lemma subinterval_eq_back {n i q : ℕ} (h : i + q ≤ n) :
    SimplexCategory.subinterval i q h = back q n i :=
  hom_ext_val fun j ↦ by
    rw [back, val_ofNat, SimplexCategory.val_subinterval_toOrderHom_apply]
    omega

/-- Coefficients are taken modulo two: `(-1)^b = (-1)^a` when `b + 2k = a + 2l`. -/
private lemma neg_one_pow_eq_of_add_two_mul {a b : ℕ} (k l : ℕ) (h : b + 2 * k = a + 2 * l) :
    (-1 : ℤ) ^ b = (-1) ^ a := by
  rw [← TauCeti.neg_one_pow_add_two_mul b k, h, TauCeti.neg_one_pow_add_two_mul]

/-- Coefficients of opposite parity: `(-1)^b = -(-1)^a` when `b + 1 + 2k = a + 2l`. -/
private lemma neg_one_pow_eq_neg_of_add_two_mul {a b : ℕ} (k l : ℕ)
    (h : b + 1 + 2 * k = a + 2 * l) : (-1 : ℤ) ^ b = -(-1) ^ a := by
  rw [← TauCeti.neg_one_pow_add_two_mul a l, ← h, TauCeti.neg_one_pow_add_two_mul, pow_succ,
    mul_neg_one, neg_neg]

/-- Two coefficients of opposite parity cancel: `(-1)^a + (-1)^b = 0` when `b + 1 + 2k = a + 2l`. -/
private lemma neg_one_pow_add_neg_one_pow_eq_zero {a b : ℕ} (k l : ℕ)
    (h : b + 1 + 2 * k = a + 2 * l) : (-1 : ℤ) ^ a + (-1) ^ b = 0 := by
  rw [neg_one_pow_eq_neg_of_add_two_mul k l h, add_neg_cancel]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The alternating coface map differential as a sum over natural numbers. -/
private lemma objD_eq_sum_range (X : CosimplicialObject C) (m : ℕ) :
    AlternatingCofaceMapComplex.objD X m =
      ∑ k ∈ Finset.range (m + 2), ((-1 : ℤ) ^ k) • X.map (face m k) := by
  rw [AlternatingCofaceMapComplex.objD,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ ((-1 : ℤ) ^ k) • X.map (face m k))]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [CosimplicialObject.δ, δ_eq_face]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A coface of the output of a term moves into both of its maps. -/
private lemma term_comp_map {a b m m' : ℕ} (f : ⦋a⦌ ⟶ ⦋m⦌) (g : ⦋b⦌ ⟶ ⦋m⦌) (φ : ⦋m⦌ ⟶ ⦋m'⦌) :
    term P f g ≫ D.map φ = term P (f ≫ φ) (g ≫ φ) := by
  simp only [term, Category.assoc, ← P.naturality_μ, tensorHom_comp_tensorHom_assoc,
    Functor.map_comp]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A map of the first factor moves into the first map of a term. -/
private lemma map_whiskerRight_comp_term {a a' b m : ℕ} (φ : ⦋a⦌ ⟶ ⦋a'⦌) (f : ⦋a'⦌ ⟶ ⦋m⦌)
    (g : ⦋b⦌ ⟶ ⦋m⦌) : (A.map φ ▷ B.obj ⦋b⦌) ≫ term P f g = term P (φ ≫ f) g := by
  simp only [term, whiskerRight_comp_tensorHom_assoc, Functor.map_comp]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A map of the second factor moves into the second map of a term. -/
private lemma whiskerLeft_map_comp_term {a b b' m : ℕ} (φ : ⦋b⦌ ⟶ ⦋b'⦌) (f : ⦋a⦌ ⟶ ⦋m⦌)
    (g : ⦋b'⦌ ⟶ ⦋m⦌) : (A.obj ⦋a⦌ ◁ B.map φ) ≫ term P f g = term P f (φ ≫ g) := by
  simp only [term, whiskerLeft_comp_tensorHom_assoc, Functor.map_comp]

/-- **Steenrod's cup-one product** of a cup pairing, for `p + q = n + 1`: the sum over
`0 ≤ i < p` of `(-1)^(pq + p + i(q + 1))` times the pairing of `a ∈ Aᵖ`, extended along the map
`⦋p⦌ ⟶ ⦋n⦌` with vertices `0, …, i, i + q, …, n` (sending `j ≤ i` to `j` and `j > i` to
`j + q - 1`), with `b ∈ B^q`, extended along the subinterval `i, …, i + q`. On singular cochains
this is `(a ⌣₁ b)(σ) = ∑ᵢ ± a(σ|[v₀, …, vᵢ, v_{i+q}, …, vₙ]) b(σ|[vᵢ, …, v_{i+q}])`. Its coboundary
(`CategoryTheory.CosimplicialObject.CupPairing.cupOne_comp_objD`) compares `a ⌣ b` with `b ⌣ a`,
which makes the cup product graded commutative on cohomology. -/
def cupOne (p q n : ℕ) (h : p + q = n + 1) : A.obj ⦋p⦌ ⊗ B.obj ⦋q⦌ ⟶ D.obj ⦋n⦌ :=
  ∑ i : Fin p, ((-1 : ℤ) ^ (p * q + p + (i : ℕ) * (q + 1))) •
    ((A.map (front p q n i) ⊗ₘ B.map (SimplexCategory.subinterval i q (by omega))) ≫ P.μ ⦋n⦌)

omit [MonoidalPreadditive C] in
/-- The cup-one product with a cochain of degree `0` on the left vanishes. -/
@[simp]
lemma cupOne_zero_left (q n : ℕ) (h : 0 + q = n + 1) : P.cupOne 0 q n h = 0 :=
  Fin.sum_univ_zero _

omit [MonoidalPreadditive C] in
private lemma cupOne_eq_sum_range (p q n : ℕ) (h : p + q = n + 1) :
    P.cupOne p q n h = ∑ i ∈ Finset.range p,
      ((-1 : ℤ) ^ (p * q + p + i * (q + 1))) • term P (front p q n i) (back q n i) := by
  rw [cupOne, ← Fin.sum_univ_eq_sum_range
    (fun i ↦ ((-1 : ℤ) ^ (p * q + p + i * (q + 1))) • term P (front p q n i) (back q n i))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [subinterval_eq_back]; rfl

/-- A term of the coboundary of the cup-one product: the coface omitting `j` applied to its
`i`-th term. -/
private def termX (p q n i j : ℕ) : A.obj ⦋p⦌ ⊗ B.obj ⦋q⦌ ⟶ D.obj ⦋n + 1⦌ :=
  ((-1 : ℤ) ^ (p * q + p + i * (q + 1) + j)) •
    term P (front p q n i ≫ face n j) (back q n i ≫ face n j)

/-- A term of the cup-one product of a coboundary on the left: the coface omitting `k` applied to
the first factor of its `i`-th term. -/
private def termY (p q n i k : ℕ) : A.obj ⦋p⦌ ⊗ B.obj ⦋q⦌ ⟶ D.obj ⦋n + 1⦌ :=
  ((-1 : ℤ) ^ ((p + 1) * q + (p + 1) + i * (q + 1) + k)) •
    term P (face p k ≫ front (p + 1) q (n + 1) i) (back q (n + 1) i)

/-- A term of the cup-one product of a coboundary on the right, with the sign `(-1)^p` of the
coboundary formula: the coface omitting `k` applied to the second factor of its `i`-th term. -/
private def termZ (p q n i k : ℕ) : A.obj ⦋p⦌ ⊗ B.obj ⦋q⦌ ⟶ D.obj ⦋n + 1⦌ :=
  ((-1 : ℤ) ^ (p + (p * (q + 1) + p + i * (q + 1 + 1)) + k)) •
    term P (front p (q + 1) (n + 1) i) (face q k ≫ back (q + 1) (n + 1) i)

omit [MonoidalPreadditive C] in
/-- The coboundary of the cup-one product, as a double sum over the cofaces. -/
private lemma cupOne_comp_objD_eq (p q n : ℕ) (h : p + q = n + 1) :
    P.cupOne p q n h ≫ AlternatingCofaceMapComplex.objD D n =
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range (n + 2), termX P p q n i j := by
  rw [cupOne_eq_sum_range, objD_eq_sum_range, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.comp_zsmul, term_comp_map, smul_smul, termX]
  congr 1
  ring

/-- The cup-one product of a coboundary on the left, as a double sum over the cofaces. -/
private lemma objD_whiskerRight_comp_cupOne_eq (p q n : ℕ) (h : p + 1 + q = n + 1 + 1) :
    (AlternatingCofaceMapComplex.objD A p ▷ B.obj ⦋q⦌) ≫ P.cupOne (p + 1) q (n + 1) h =
      ∑ i ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (p + 2), termY P p q n i k := by
  rw [objD_eq_sum_range, sum_whiskerRight, Preadditive.sum_comp, cupOne_eq_sum_range]
  simp_rw [Preadditive.comp_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_whiskerRight, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
    map_whiskerRight_comp_term, termY]
  congr 1
  ring

/-- The cup-one product of a coboundary on the right, with the sign `(-1)^p` of the coboundary
formula, as a double sum over the cofaces. -/
private lemma whiskerLeft_objD_comp_cupOne_eq (p q n : ℕ) (h : p + (q + 1) = n + 1 + 1) :
    ((-1 : ℤ) ^ p) •
        ((A.obj ⦋p⦌ ◁ AlternatingCofaceMapComplex.objD B q) ≫ P.cupOne p (q + 1) (n + 1) h) =
      ∑ i ∈ Finset.range p, ∑ k ∈ Finset.range (q + 2), termZ P p q n i k := by
  rw [objD_eq_sum_range, whiskerLeft_sum, Preadditive.sum_comp, cupOne_eq_sum_range]
  simp_rw [Preadditive.comp_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [whiskerLeft_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, smul_smul,
    whiskerLeft_map_comp_term, termZ]
  congr 1
  ring

/-! The terms of the coboundary formula match in five families. -/

omit [MonoidalPreadditive C] in
/-- A coface omitting a vertex of the front part `0, …, i` of a term of the cup-one product is the
coface of the first factor omitting the same vertex. -/
private lemma termX_of_le {p q n i j : ℕ} (h : p + q = n + 1) (hi : i < p) (hj : j ≤ i) :
    termX P p q n i j = termY P p q n (i + 1) j := by
  have h₁ : front p q n i ≫ face n j = face p j ≫ front (p + 1) q (n + 1) (i + 1) := by
    simp only [front, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [frontFun, faceFun]
    split_ifs <;> omega
  have h₂ : back q n i ≫ face n j = back q (n + 1) (i + 1) := by
    simp only [back, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [faceFun]
    split_ifs <;> omega
  rw [termX, termY, h₁, h₂]
  congr 1
  exact neg_one_pow_eq_of_add_two_mul (q + 1) 0 (by ring)

omit [MonoidalPreadditive C] in
/-- A coface omitting one of the inner vertices `i + 1, …, i + q` of a term of the cup-one product
is a coface of the second factor. -/
private lemma termX_of_lt {p q n i t : ℕ} (h : p + q = n + 1) (hi : i < p) (ht : t < q) :
    termX P p q n i (i + 1 + t) = termZ P p q n i (t + 1) := by
  have h₁ : front p q n i ≫ face n (i + 1 + t) = front p (q + 1) (n + 1) i := by
    simp only [front, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [frontFun, faceFun]
    split_ifs <;> omega
  have h₂ : back q n i ≫ face n (i + 1 + t) = face q (t + 1) ≫ back (q + 1) (n + 1) i := by
    simp only [back, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [faceFun]
    split_ifs <;> omega
  rw [termX, termZ, h₁, h₂]
  congr 1
  exact neg_one_pow_eq_of_add_two_mul p 0 (by ring)

omit [MonoidalPreadditive C] in
/-- A coface omitting a vertex of the back part `i + q + 1, …, n + 1` of a term of the cup-one
product is a coface of the first factor. -/
private lemma termX_of_ge {p q n i t : ℕ} (h : p + q = n + 1) (hi : i < p) :
    termX P p q n i (i + q + 1 + t) = termY P p q n i (i + 2 + t) := by
  have h₁ : front p q n i ≫ face n (i + q + 1 + t) =
      face p (i + 2 + t) ≫ front (p + 1) q (n + 1) i := by
    simp only [front, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [frontFun, faceFun]
    split_ifs <;> omega
  have h₂ : back q n i ≫ face n (i + q + 1 + t) = back q (n + 1) i := by
    simp only [back, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [faceFun]
    split_ifs <;> omega
  rw [termX, termY, h₁, h₂]
  congr 1
  exact neg_one_pow_eq_of_add_two_mul 1 0 (by ring)

omit [MonoidalPreadditive C] in
/-- The coface of the first factor omitting its vertex `i + 1`, in the `(i + 1)`-th term, cancels
the zeroth coface of the second factor in the `i`-th term. -/
private lemma termY_succ_add_termZ_zero {p q n i : ℕ} (h : p + q = n + 1) (hi : i < p) :
    termY P p q n (i + 1) (i + 1) + termZ P p q n i 0 = 0 := by
  have h₁ : face p (i + 1) ≫ front (p + 1) q (n + 1) (i + 1) = front p (q + 1) (n + 1) i := by
    simp only [front, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [frontFun, faceFun]
    split_ifs <;> omega
  have h₂ : back q (n + 1) (i + 1) = face q 0 ≫ back (q + 1) (n + 1) i := by
    simp only [back, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [faceFun]
    split_ifs <;> omega
  rw [termY, termZ, h₁, h₂, ← add_smul,
    neg_one_pow_add_neg_one_pow_eq_zero (q + 1) p (by ring), zero_smul]

omit [MonoidalPreadditive C] in
/-- The coface of the first factor omitting its vertex `i + 1`, in the `i`-th term, cancels the
last coface of the second factor in the same term. -/
private lemma termY_add_termZ_last {p q n i : ℕ} (h : p + q = n + 1) (hi : i < p) :
    termY P p q n i (i + 1) + termZ P p q n i (q + 1) = 0 := by
  have h₁ : face p (i + 1) ≫ front (p + 1) q (n + 1) i = front p (q + 1) (n + 1) i := by
    simp only [front, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [frontFun, faceFun]
    split_ifs <;> omega
  have h₂ : back q (n + 1) i = face q (q + 1) ≫ back (q + 1) (n + 1) i := by
    simp only [back, face, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [faceFun]
    split_ifs <;> omega
  rw [termY, termZ, h₁, h₂, ← add_smul,
    neg_one_pow_add_neg_one_pow_eq_zero 0 p (by ring), zero_smul]

omit [MonoidalPreadditive C] in
/-- The zeroth coface of the first factor in the zeroth term pairs the back `p`-face with the front
`q`-face: up to sign, it is the cup product taken in the other order. -/
private lemma termY_zero_zero {p q n : ℕ} (h : p + q = n + 1) :
    termY P p q n 0 0 = -(((-1 : ℤ) ^ (p * q + p + q)) •
      term P (SimplexCategory.subinterval q p (by omega))
        (SimplexCategory.subinterval 0 q (by omega))) := by
  have h₁ : face p 0 ≫ front (p + 1) q (n + 1) 0 = SimplexCategory.subinterval q p (by omega) := by
    rw [subinterval_eq_back]
    simp only [front, face, back, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [frontFun, faceFun]
    split_ifs <;> omega
  rw [termY, h₁, subinterval_eq_back, subinterval_eq_back, ← neg_smul]
  congr 1
  exact neg_one_pow_eq_neg_of_add_two_mul 0 1 (by ring)

omit [MonoidalPreadditive C] in
/-- The last coface of the first factor in the last term pairs the front `p`-face with the back
`q`-face: up to sign, it is the cup product. -/
private lemma termY_last {p q n : ℕ} (h : p + q = n + 1) :
    termY P p q n p (p + 1) = -(((-1 : ℤ) ^ (p + q + 1)) •
      term P (SimplexCategory.subinterval 0 p (by omega))
        (SimplexCategory.subinterval p q (by omega))) := by
  have h₁ : face p (p + 1) ≫ front (p + 1) q (n + 1) p =
      SimplexCategory.subinterval 0 p (by omega) := by
    rw [subinterval_eq_back]
    simp only [front, face, back, ofNat_comp_ofNat]
    refine ofNat_congr _ _ fun x hx ↦ ?_
    simp only [frontFun, faceFun]
    split_ifs <;> omega
  rw [termY, h₁, subinterval_eq_back, subinterval_eq_back, ← neg_smul]
  congr 1
  exact neg_one_pow_eq_neg_of_add_two_mul 0 (p * q + p + 1) (by ring)


omit [Preadditive C] [MonoidalPreadditive C] in
private lemma cup_eq_term (p q n : ℕ) (h : p + q = n) :
    P.cup p q n h = term P (SimplexCategory.subinterval 0 p (by omega))
      (SimplexCategory.subinterval p q (by omega)) :=
  (rfl)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- For a pairing `P'` of `B` and `A` that is `P` up to the braiding, the term pairing the back
`p`-face of `a` with the front `q`-face of `b` is the cup product `b ⌣ a` for `P'`. -/
private lemma term_subinterval_eq_braiding_comp_cup [BraidedCategory C] (P' : CupPairing B A D)
    (hP : ∀ n, (β_ (A.obj n) (B.obj n)).hom ≫ P'.μ n = P.μ n) {p q m : ℕ} (h : q + p = m) :
    term P (SimplexCategory.subinterval q p (by omega))
        (SimplexCategory.subinterval 0 q (by omega)) =
      (β_ _ _).hom ≫ P'.cup q p m h := by
  rw [term, cup_def, ← hP, BraidedCategory.braiding_naturality_assoc]

omit [MonoidalPreadditive C] in
/-- The cofaces of a term of `a ⌣₁ b` omit a vertex of its front part, one of its inner vertices,
or a vertex of its back part. -/
private lemma sum_sum_termX {p q n : ℕ} (h : p + q = n + 1) :
    ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range (n + 2), termX P p q n i j =
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range (i + 1), termY P p q n (i + 1) j +
        ∑ i ∈ Finset.range p, ∑ t ∈ Finset.range q, termZ P p q n i (t + 1) +
        ∑ i ∈ Finset.range p, ∑ t ∈ Finset.range (p - i), termY P p q n i (i + 2 + t) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.1 hi
  rw [show n + 2 = i + 1 + (q + (p - i)) by omega,
    Finset.sum_range_add (fun j ↦ termX P p q n i j) (i + 1),
    Finset.sum_range_add (fun t ↦ termX P p q n i (i + 1 + t)) q, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun j hj ↦
      termX_of_le P h hi (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · exact Finset.sum_congr rfl fun t ht ↦ termX_of_lt P h hi (Finset.mem_range.1 ht)
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show i + 1 + (q + t) = i + q + 1 + t by omega]
    exact termX_of_ge P h hi

omit [MonoidalPreadditive C] in
/-- The cofaces of the first factor of a term of `δa ⌣₁ b` omit a vertex before the jump, the
vertex `i` or `i + 1` at the jump, or a vertex after it. -/
private lemma sum_sum_termY {p q n : ℕ} (h : p + q = n + 1) :
    ∑ i ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (p + 2), termY P p q n i k =
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range (i + 1), termY P p q n (i + 1) j +
        (∑ i ∈ Finset.range p, termY P p q n (i + 1) (i + 1) + termY P p q n 0 0) +
        (∑ i ∈ Finset.range p, termY P p q n i (i + 1) + termY P p q n p (p + 1)) +
        ∑ i ∈ Finset.range p, ∑ t ∈ Finset.range (p - i), termY P p q n i (i + 2 + t) := by
  have hsplit : ∀ i ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (p + 2), termY P p q n i k =
      ∑ k ∈ Finset.range i, termY P p q n i k + termY P p q n i i + termY P p q n i (i + 1) +
        ∑ t ∈ Finset.range (p - i), termY P p q n i (i + 2 + t) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [show p + 2 = i + (2 + (p - i)) by omega,
      Finset.sum_range_add (fun k ↦ termY P p q n i k) i,
      Finset.sum_range_add (fun t ↦ termY P p q n i (i + t)) 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      ← add_assoc, ← add_assoc]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun t _ ↦ by
      rw [show i + (2 + t) = i + 2 + t by omega])
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_range_succ' (fun i ↦ ∑ k ∈ Finset.range i, _),
    Finset.sum_range_zero, add_zero, Finset.sum_range_succ' (fun i ↦ termY P p q n i i),
    Finset.sum_range_succ (fun i ↦ termY P p q n i (i + 1)),
    Finset.sum_range_succ (fun i ↦ ∑ t ∈ Finset.range (p - i), _), Nat.sub_self,
    Finset.sum_range_zero, add_zero]

omit [MonoidalPreadditive C] in
/-- The cofaces of the second factor of a term of `a ⌣₁ δb` omit its first vertex, an inner
vertex, or its last vertex. -/
private lemma sum_sum_termZ {p q n : ℕ} :
    ∑ i ∈ Finset.range p, ∑ k ∈ Finset.range (q + 2), termZ P p q n i k =
      ∑ i ∈ Finset.range p, termZ P p q n i 0 +
        ∑ i ∈ Finset.range p, ∑ t ∈ Finset.range q, termZ P p q n i (t + 1) +
        ∑ i ∈ Finset.range p, termZ P p q n i (q + 1) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ', add_comm (∑ t ∈ Finset.range q, _)]

omit [MonoidalPreadditive C] in
/-- The cofaces of the first factors at the start of the jumps cancel the zeroth cofaces of the
second factors. -/
private lemma sum_termY_succ_succ {p q n : ℕ} (h : p + q = n + 1) :
    ∑ i ∈ Finset.range p, termY P p q n (i + 1) (i + 1) =
      -∑ i ∈ Finset.range p, termZ P p q n i 0 := by
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i hi ↦ termY_succ_add_termZ_zero P h (Finset.mem_range.1 hi)

omit [MonoidalPreadditive C] in
/-- The cofaces of the first factors at the end of the jumps cancel the last cofaces of the
second factors. -/
private lemma sum_termY_succ {p q n : ℕ} (h : p + q = n + 1) :
    ∑ i ∈ Finset.range p, termY P p q n i (i + 1) =
      -∑ i ∈ Finset.range p, termZ P p q n i (q + 1) := by
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i hi ↦ termY_add_termZ_last P h (Finset.mem_range.1 hi)

/-- **The coboundary of Steenrod's cup-one product.** Let `P'` be a cup pairing of `B` and `A`
that is `P` up to the braiding. For `a` of degree `p` and `b` of degree `q`,
`δ(a ⌣₁ b) = δa ⌣₁ b + (-1)^p a ⌣₁ δb + (-1)^(p + q + 1) a ⌣ b + (-1)^(pq + p + q) b ⌣ a`, the
last cup product being that of `P'`. For cocycles `a` and `b` this says that `a ⌣ b` and
`(-1)^(pq) b ⌣ a` differ by a coboundary. -/
theorem cupOne_comp_objD [BraidedCategory C] (P' : CupPairing B A D)
    (hP : ∀ n, (β_ (A.obj n) (B.obj n)).hom ≫ P'.μ n = P.μ n) (p q n : ℕ) (h : p + q = n + 1) :
    P.cupOne p q n h ≫ AlternatingCofaceMapComplex.objD D n =
      (AlternatingCofaceMapComplex.objD A p ▷ B.obj ⦋q⦌) ≫ P.cupOne (p + 1) q (n + 1) (by omega) +
        ((-1 : ℤ) ^ p) • ((A.obj ⦋p⦌ ◁ AlternatingCofaceMapComplex.objD B q) ≫
          P.cupOne p (q + 1) (n + 1) (by omega)) +
        ((-1 : ℤ) ^ (p + q + 1)) • P.cup p q (n + 1) (by omega) +
        ((-1 : ℤ) ^ (p * q + p + q)) • ((β_ _ _).hom ≫ P'.cup q p (n + 1) (by omega)) := by
  rw [cupOne_comp_objD_eq, objD_whiskerRight_comp_cupOne_eq, whiskerLeft_objD_comp_cupOne_eq,
    ← term_subinterval_eq_braiding_comp_cup P P' hP, cup_eq_term, sum_sum_termX P h,
    sum_sum_termY P h, sum_sum_termZ, sum_termY_succ_succ P h, sum_termY_succ P h,
    termY_zero_zero P h, termY_last P h]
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


/-- In degree `0` the cup products of `a` and `b` in the two orders agree. -/
private lemma cup_zero_hom_tmul (P' : CupPairing B A D)
    (hP : ∀ n, (β_ (A.obj n) (B.obj n)).hom ≫ P'.μ n = P.μ n) (a : A.obj ⦋0⦌) (b : B.obj ⦋0⦌) :
    (P'.cup 0 0 0 rfl).hom (b ⊗ₜ a) = (P.cup 0 0 0 rfl).hom (a ⊗ₜ b) := by
  rw [cup_eq_term P, term_subinterval_eq_braiding_comp_cup P P' hP rfl, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]

/-- In positive degree, `b ⌣ a - (-1)^(pq) a ⌣ b` is the coboundary of
`(-1)^(pq + p + q) a ⌣₁ b` for cocycles `a` and `b`. -/
private lemma objD_hom_zsmul_cupOne_hom_tmul (P' : CupPairing B A D)
    (hP : ∀ n, (β_ (A.obj n) (B.obj n)).hom ≫ P'.μ n = P.μ n) {p q n : ℕ} (h : p + q = n + 1)
    (a : A.obj ⦋p⦌) (b : B.obj ⦋q⦌) (ha : (AlternatingCofaceMapComplex.objD A p).hom a = 0)
    (hb : (AlternatingCofaceMapComplex.objD B q).hom b = 0) :
    (AlternatingCofaceMapComplex.objD D n).hom
        (((-1 : ℤ) ^ (p * q + p + q)) • (P.cupOne p q n h).hom (a ⊗ₜ b)) =
      (P'.cup q p (n + 1) (by omega)).hom (b ⊗ₜ a) -
        ((-1 : ℤ) ^ (p * q)) • (P.cup p q (n + 1) h).hom (a ⊗ₜ b) := by
  have e := congrArg (fun f ↦ f.hom (a ⊗ₜ b)) (P.cupOne_comp_objD P' hP p q n h)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    ha, hb, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero, zero_add] at e
  have s₁ : (-1 : ℤ) ^ (p * q + p + q + (p + q + 1)) = -(-1) ^ (p * q) :=
    neg_one_pow_eq_neg_of_add_two_mul 0 (p + q + 1) (by ring)
  have s₂ : (-1 : ℤ) ^ (p * q + p + q + (p * q + p + q)) = 1 :=
    (neg_one_pow_eq_of_add_two_mul 0 (p * q + p + q) (by ring)).trans (pow_zero _)
  rw [map_zsmul, e, smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, s₁, s₂, one_smul,
    neg_smul]
  abel

/-- **Graded commutativity of the bilinear cup product up to a coboundary.** Let `P'` be a cup
pairing of `B` and `A` that is `P` up to the braiding. For cocycles `a` of degree `p` and `b` of
degree `q`, `b ⌣ a - (-1)^(pq) a ⌣ b` is a coboundary, the first cup product being that of `P'`.
In positive degree it is the coboundary of `(-1)^(pq + p + q) a ⌣₁ b`
(`CategoryTheory.CosimplicialObject.CupPairing.cupOne_comp_objD`); in degree `0` the two cup
products agree. -/
theorem cupBilin_sub_zsmul_cupBilin_mem_range (P' : CupPairing B A D)
    (hP : ∀ n, (β_ (A.obj n) (B.obj n)).hom ≫ P'.μ n = P.μ n) {p q m : ℕ} (h : p + q = m)
    (a : ((alternatingCofaceMapComplex _).obj A).X p)
    (b : ((alternatingCofaceMapComplex _).obj B).X q)
    (ha : (((alternatingCofaceMapComplex _).obj A).d p (p + 1)).hom a = 0)
    (hb : (((alternatingCofaceMapComplex _).obj B).d q (q + 1)).hom b = 0) :
    P'.cupBilin q p m ((add_comm q p).trans h) b a - ((-1 : ℤ) ^ (p * q)) • P.cupBilin p q m h a b ∈
      LinearMap.range (((alternatingCofaceMapComplex _).obj D).d (m - 1) m).hom := by
  rcases m with _ | n
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, sub_eq_zero, mul_zero, pow_zero, one_smul]
    exact cup_zero_hom_tmul P P' hP a b
  · rw [AlternatingCofaceMapComplex.obj_d_eq] at ha hb
    refine ⟨((-1 : ℤ) ^ (p * q + p + q)) • (P.cupOne p q n h).hom (a ⊗ₜ b), ?_⟩
    -- The source degree `n + 1 - 1` of the differential is `n` by computation.
    change (((alternatingCofaceMapComplex _).obj D).d n (n + 1)).hom _ = _
    rw [AlternatingCofaceMapComplex.obj_d_eq]
    exact objD_hom_zsmul_cupOne_hom_tmul P P' hP h a b ha hb
end CupPairing

end ModuleCat

end CategoryTheory.CosimplicialObject
