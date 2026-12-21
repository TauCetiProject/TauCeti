/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.RingTheory.Morita.Basic
public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Cover
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
public import TauCeti.CategoryTheory.Preadditive.SingleObj
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Tests: matrix and corner Morita equivalences from modules over preadditive categories

A ring `A` is a preadditive category with one object, `SingleObj Aᵐᵒᵖ`, whose modules are the
left `A`-modules (`TauCeti.moduleCatEquivModCat`). Restriction of modules along a fully faithful
additive functor `F` is an equivalence as soon as every object of the target of `F` is a retract
of a finite sum of objects in its image
(`CategoryTheory.Functor.FullyFaithful.isEquivalence_additiveWhiskeringLeft_op_of_retract_sum`).
This file checks that this recovers two classical Morita equivalences of rings, `R`-linearly for
`R`-algebras:

* **Matrix rings** (Mathlib's `IsMoritaEquivalent.matrix`). For a nonempty finite type `ι`, the
  matrices `Matrix ι ι A` are the endomorphisms of the family `(∗)_{i : ι}` in the matrix category
  `Mat_ (SingleObj Aᵐᵒᵖ)`, and every object of the matrix category is a retract of a finite sum
  of copies of this family. As modules over the matrix category are modules over
  `SingleObj Aᵐᵒᵖ`, the rings `A` and `Matrix ι ι A` are Morita equivalent.
* **Corners of full idempotents** (proved directly for rings as
  `IsIdempotentElem.cornerEquivalence`). For an idempotent `e` of `A` generating `A` as a
  two-sided ideal, the corner ring `eAe` is the ring of endomorphisms of the summand `(∗, e)` of
  the Karoubi envelope `Karoubi (SingleObj Aᵐᵒᵖ)`.
  Writing `1 = ∑ aᵢ e bᵢ`, every object of the Karoubi envelope is a retract of a finite sum of
  copies of `(∗, e)`. As modules over the Karoubi envelope are modules over `SingleObj Aᵐᵒᵖ`,
  the rings `A` and `eAe` are Morita equivalent.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Theorem (17.20), p. 470 (matrix rings), and Example (18.30), p. 490 (full idempotents).
-/

public section

noncomputable section

open CategoryTheory Idempotents MulOpposite

open scoped TauCeti.ModCat ModuleCat.Algebra

namespace TauCeti.ModCatMoritaExamples

universe u

variable {R : Type*} [CommRing R]

/-- If `J : SingleObj Aᵐᵒᵖ ⥤ X` induces an equivalence of modules and the image of
`Φ : SingleObj Bᵐᵒᵖ ⥤ X` covers `X` by retracts of finite sums, then `A` and `B` are Morita
equivalent. -/
theorem isMoritaEquivalent_of_cover {A B : Type u} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] {X : Type*} [Category* X] [Preadditive X] [Linear R X]
    (J : SingleObj Aᵐᵒᵖ ⥤ X) [J.Additive] [J.Linear R]
    [(J.op.additiveWhiskeringLeft AddCommGrpCat.{u}).IsEquivalence]
    (Φ : SingleObj Bᵐᵒᵖ ⥤ X) [Φ.Additive] [Φ.Linear R] (hΦ : Φ.FullyFaithful)
    (h : ∀ Y : X, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → SingleObj Bᵐᵒᵖ)
      (p : ∀ i, Y ⟶ Φ.obj (Z i)) (q : ∀ i, Φ.obj (Z i) ⟶ Y), ∑ i, p i ≫ q i = 𝟙 Y) :
    IsMoritaEquivalent R A B := by
  have := hΦ.isEquivalence_additiveWhiskeringLeft_op_of_retract_sum h AddCommGrpCat.{u}
  let e₂ := (J.op.additiveWhiskeringLeft AddCommGrpCat.{u}).asEquivalence
  let e₃ := (Φ.op.additiveWhiskeringLeft AddCommGrpCat.{u}).asEquivalence
  have : e₂.functor.Linear R := inferInstanceAs ((J.op.additiveWhiskeringLeft _).Linear R)
  have : e₃.functor.Linear R := inferInstanceAs ((Φ.op.additiveWhiskeringLeft _).Linear R)
  exact ⟨⟨{ eqv := (moduleCatEquivModCat.{u} A).trans
                (e₂.symm.trans (e₃.trans (moduleCatEquivModCat.{u} B).symm))
            linear := inferInstanceAs ((_ ⋙ _ ⋙ _ ⋙ _).Linear R) }⟩⟩

/-! ### Matrix rings -/

section Matrix

variable (A : Type u) [Ring A] [Algebra R A] (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The ring `Matrix ι ι A` acting on the family `(∗)_{i : ι}` of the matrix category of `A`:
a matrix `M` goes to the morphism with entries `op (M i j)`. It is reducible so that the
morphisms of `Mat_` it produces unfold to entry functions in the proofs below. -/
abbrev matrixFunctor : SingleObj (Matrix ι ι A)ᵐᵒᵖ ⥤ Mat_ (SingleObj Aᵐᵒᵖ) where
  obj _ := ⟨ι, fun _ ↦ SingleObj.star _⟩
  map f i j := op (unop f i j)
  map_id _ := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [SingleObj.id_as_one]
    · simp [SingleObj.id_as_one, Matrix.one_apply_ne h, Mat_.id_apply_of_ne _ _ _ h]
  map_comp f g := by
    ext i k
    -- The entries of a composite in `Mat_` live in the hom-type of the single object; `simp`
    -- cannot see this through the object `⟨ι, fun _ ↦ SingleObj.star _⟩`, so state it.
    change @Eq (SingleObj.star Aᵐᵒᵖ ⟶ SingleObj.star Aᵐᵒᵖ) (op ((unop f * unop g) i k))
      (∑ j, op (unop f i j) ≫ op (unop g j k))
    simp [Matrix.mul_apply, SingleObj.comp_as_mul]

instance : (matrixFunctor A ι).Additive where
  map_add := rfl

instance : (matrixFunctor A ι).Linear R where
  map_smul _ _ := rfl

/-- `matrixFunctor A ι` is fully faithful: a morphism of the family `(∗)_{i : ι}` is a matrix. -/
def matrixFunctorFullyFaithful : (matrixFunctor A ι).FullyFaithful where
  preimage g := op (Matrix.of fun i j ↦ unop (g i j))
  map_preimage _ := rfl
  preimage_map _ := rfl

variable [Nonempty ι]

/-- Every object of the matrix category of `A` is a retract of a finite sum of copies of the
family `(∗)_{i : ι}`: for a fixed `j₀ : ι`, the `a`-th summand `∗` of an object `Y` is the
`j₀`-th entry of the `a`-th copy. -/
theorem matrixFunctor_retract_sum (Y : Mat_ (SingleObj Aᵐᵒᵖ)) :
    ∃ (κ : Type) (_ : Fintype κ) (Z : κ → SingleObj (Matrix ι ι A)ᵐᵒᵖ)
      (p : ∀ a, Y ⟶ (matrixFunctor A ι).obj (Z a)) (q : ∀ a, (matrixFunctor A ι).obj (Z a) ⟶ Y),
      ∑ a, p a ≫ q a = 𝟙 Y := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  classical
  refine ⟨Y.ι, inferInstance, fun _ ↦ SingleObj.star _,
    fun a ↦ Mat_.single a j₀ (𝟙 _), fun a ↦ Mat_.single j₀ a (𝟙 _), ?_⟩
  simp only [Mat_.single_comp_single, Category.comp_id]
  conv_rhs => rw [← Mat_.sum_single (𝟙 Y)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [Mat_.id_apply_of_ne _ _ _ (Ne.symm hb),
    Mat_.single_zero]) (fun h ↦ absurd (Finset.mem_univ a) h), Mat_.id_apply_self]

/-- **Matrix rings are Morita equivalent to the base ring** (Mathlib's
`IsMoritaEquivalent.matrix`), deduced from modules over the matrix category of `A`. -/
example : IsMoritaEquivalent R A (Matrix ι ι A) :=
  isMoritaEquivalent_of_cover (Mat_.embedding (SingleObj Aᵐᵒᵖ)) (matrixFunctor A ι)
    (matrixFunctorFullyFaithful A ι) (matrixFunctor_retract_sum A ι)

end Matrix

/-! ### Corners of full idempotents -/

section Corner

variable {A : Type u} [Ring A] [Algebra R A] {e : A} (he : IsIdempotentElem e)

/-- The corner ring `eAe` acting on the summand `(∗, e)` of the Karoubi envelope of `A`. In
`SingleObj Aᵐᵒᵖ` the composite `op a ≫ op b` is `op (a * b)` by definition, so the axioms reduce
to computations in `A`. It is reducible so that its morphisms unfold to elements of `Aᵐᵒᵖ`. -/
abbrev cornerKaroubiFunctor : SingleObj he.Cornerᵐᵒᵖ ⥤ Karoubi (SingleObj Aᵐᵒᵖ) where
  obj _ := ⟨SingleObj.star _, op e, congrArg op he.eq⟩
  map f := ⟨op (unop f).val, congrArg op (show e * ((unop f).val * e) = (unop f).val by
    rw [he.corner_val_mul, he.mul_corner_val])⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (cornerKaroubiFunctor he).Additive where
  map_add := rfl

instance : (cornerKaroubiFunctor he).Linear R where
  map_smul _ _ := rfl

/-- `cornerKaroubiFunctor he` is fully faithful: an endomorphism of `(∗, e)` is an element
`x = e x e` of `A`. -/
def cornerKaroubiFunctorFullyFaithful : (cornerKaroubiFunctor he).FullyFaithful where
  preimage g := op ⟨unop g.f, unop g.f, (mul_assoc _ _ _).trans (congrArg unop g.comm)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- If `e` generates `A` as a two-sided ideal, then `1 = ∑ i, a i * e * b i` for finitely many
`a i, b i : A`. -/
theorem exists_sum_mul_mul_eq_one (hfull : TwoSidedIdeal.span {e} = ⊤) :
    ∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * e * b i = 1 := by
  let H : AddSubgroup A :=
    { carrier := {z | ∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * e * b i = z}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨n, a, b, rfl⟩ ⟨m, c, d, rfl⟩
        exact ⟨n + m, Fin.append a c, Fin.append b d, by simp [Fin.sum_univ_add]⟩
      neg_mem' := by
        rintro _ ⟨n, a, b, rfl⟩
        exact ⟨n, -a, b, by simp⟩ }
  exact (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff (H := H)).2
    (fun a x hx b ↦ ⟨1, fun _ ↦ a, fun _ ↦ b, by simp [Set.mem_singleton_iff.1 hx]⟩)
    (hfull ▸ trivial : (1 : A) ∈ TwoSidedIdeal.span {e})

/-- For a full idempotent `e`, every object `(∗, p)` of the Karoubi envelope of `A` is a retract
of a finite sum of copies of `(∗, e)`: writing `1 = ∑ aᵢ e bᵢ`, use `p aᵢ e : (∗, p) ⟶ (∗, e)`
and `e bᵢ p : (∗, e) ⟶ (∗, p)`. -/
theorem cornerKaroubiFunctor_retract_sum (hfull : TwoSidedIdeal.span {e} = ⊤)
    (Y : Karoubi (SingleObj Aᵐᵒᵖ)) :
    ∃ (κ : Type) (_ : Fintype κ) (Z : κ → SingleObj he.Cornerᵐᵒᵖ)
      (p : ∀ i, Y ⟶ (cornerKaroubiFunctor he).obj (Z i))
      (q : ∀ i, (cornerKaroubiFunctor he).obj (Z i) ⟶ Y), ∑ i, p i ≫ q i = 𝟙 Y := by
  obtain ⟨n, a, b, hab⟩ := exists_sum_mul_mul_eq_one hfull
  have hY : unop Y.p * unop Y.p = unop Y.p := congrArg unop Y.idem
  refine ⟨Fin n, inferInstance, fun _ ↦ SingleObj.star _,
    fun i ↦ ⟨op (unop Y.p * a i * e), congrArg op
      (show unop Y.p * (unop Y.p * a i * e * e) = unop Y.p * a i * e by
        simp only [mul_assoc, he.eq]; simp only [← mul_assoc, hY])⟩,
    fun i ↦ ⟨op (e * b i * unop Y.p), congrArg op
      (show e * (e * b i * unop Y.p * unop Y.p) = e * b i * unop Y.p by
        simp only [mul_assoc, hY]; simp only [← mul_assoc, he.eq])⟩, ?_⟩
  refine Karoubi.hom_ext _ _ ?_
  rw [Karoubi.sum_hom, Karoubi.id_f]
  have h (i : Fin n) : unop Y.p * a i * e * (e * b i * unop Y.p) =
      unop Y.p * (a i * e * b i) * unop Y.p := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ e e, he.eq]
    simp only [mul_assoc]
  have : ∑ i, op (unop Y.p * a i * e * (e * b i * unop Y.p)) = op (unop Y.p) := by
    rw [← Finset.op_sum, Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.sum_mul, ← Finset.mul_sum,
      hab, mul_one, hY]
  exact this

/-- **A ring is Morita equivalent to the corner ring of a full idempotent**
(proved directly for rings as `IsIdempotentElem.cornerEquivalence`), deduced from modules over
the Karoubi envelope of `A`. -/
example (hfull : TwoSidedIdeal.span {e} = ⊤) : IsMoritaEquivalent R A he.Corner :=
  isMoritaEquivalent_of_cover (toKaroubi (SingleObj Aᵐᵒᵖ)) (cornerKaroubiFunctor he)
    (cornerKaroubiFunctorFullyFaithful he) (cornerKaroubiFunctor_retract_sum he hfull)

end Corner

end TauCeti.ModCatMoritaExamples
