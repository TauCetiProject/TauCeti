/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import TauCeti.CategoryTheory.Triangulated.Compact.Localization

import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import TauCeti.CategoryTheory.ObjectProperty.Small
import TauCeti.CategoryTheory.Triangulated.Compact.Telescope
import TauCeti.CategoryTheory.Triangulated.HomExact

/-!
# Brown representability

Let `T` be a pretriangulated category with coproducts indexed by `Type v`, which is compactly
generated: there is an essentially small class `P` of compact objects such that only the zero
objects receive no nonzero morphism from the shifts of the objects of `P`. **Brown
representability** says that a cohomological functor `H : Tᵒᵖ ⥤ AddCommGrpCat` sending coproducts
to products is representable: there are an object `X` and an element `u` of `H(X)` such that, for
every object `A`, the map `(A ⟶ X) → H(A)`, `f ↦ H(f)(u)`, is bijective.

The main consequence is the existence of right adjoints: a triangulated functor out of a compactly
generated category which preserves coproducts is a left adjoint, because for every object `Y` of
the target the functor `Hom(F(-), Y)` is cohomological and sends coproducts to products. This is
how one constructs the right adjoint of the total direct image `Rf_*` along a quasi-compact
quasi-separated morphism of schemes, on derived categories of complexes with quasi-coherent
cohomology.

The proof follows Neeman. Let `G` be a set of representatives of the shifts of the objects of `P`.
One builds a sequence `X₀ ⟶ X₁ ⟶ ⋯` with compatible elements `uₙ` of `H(Xₙ)`. The object `X₀` is
the coproduct of copies of the objects `K` of `G`, one for each element of `H(K)`, so that every
element of `H(K)` is the pullback of `u₀` along a morphism `K ⟶ X₀`. The object `Xₙ₊₁` is the cone
of the morphism to `Xₙ` from the coproduct of copies of the objects `K` of `G`, one for each
morphism `K ⟶ Xₙ` along which `uₙ` pulls back to zero; it kills those morphisms. Let `X` be the
homotopy colimit of the sequence. As `H` turns the coproduct `∐ Xₙ` into a product and the
telescope triangle into an exact sequence, the `uₙ` come from one element `u` of `H(X)`. Since the
objects of `G` are compact, every morphism `K ⟶ X` factors through a stage, which makes
`f ↦ H(f)(u)` bijective for `K` in `G`. Finally the objects `A` such that `f ↦ H(f)(u)` is bijective
for all shifts of `A` form a triangulated subcategory, by the five lemma, closed under coproducts;
it contains `P`, hence everything.

## Main results

* `CategoryTheory.Functor.exists_bijective_of_isHomological`: **Brown representability**, in
  terms of a universal element.
* `CategoryTheory.Functor.isRepresentable_of_isHomological`: the same statement with Mathlib's
  `Functor.IsRepresentable`.
* `CategoryTheory.Functor.isLeftAdjoint_of_preservesCoproducts`: a triangulated functor out of a
  compactly generated pretriangulated category which preserves coproducts has a right adjoint.

## References

* A. Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
  representability*, J. Amer. Math. Soc. 9 (1996), 205–236, Theorems 3.1 and 4.1.
* [Stacks Project, Lemma 13.38.1 (Tag 0A8F)](https://stacks.math.columbia.edu/tag/0A8F), Brown
  representability, and
  [Proposition 13.38.2 (Tag 0A8G)](https://stacks.math.columbia.edu/tag/0A8G), the existence of
  right adjoints.
-/

public section

open CategoryTheory Limits Opposite Pretriangulated Pretriangulated.Opposite TauCeti ZeroObject

universe v u u'

namespace CategoryTheory.Functor

variable {T : Type u} [Category.{v} T]

section Representability

variable (H : Tᵒᵖ ⥤ AddCommGrpCat.{v})

section Coproducts

variable [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H]

/-- `H` sends a coproduct to a product: a family of elements of the `H(Aⱼ)` is the family of
pullbacks of exactly one element of `H(∐ Aⱼ)`. -/
private lemma existsUnique_of_isColimit {J : Type u'} [Small.{v} J] {F : Discrete J ⥤ T}
    {c : Cocone F} (hc : IsColimit c) (s : ∀ j, H.obj (op (F.obj j))) :
    ∃! x : H.obj (op c.pt), ∀ j, (H.map (c.ι.app j).op).hom x = s j := by
  have : PreservesLimitsOfShape (Discrete J)ᵒᵖ H :=
    preservesLimitsOfShape_of_equiv
      ((Discrete.equivalence (equivShrink.{v} J).symm).trans (Discrete.opposite J).symm) H
  obtain ⟨x, hx, hx'⟩ := (Types.isLimit_iff _).1
    ⟨isLimitOfPreserves (H ⋙ forget AddCommGrpCat) hc.op⟩ (fun j ↦ s j.unop) (by
      rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ g
      obtain rfl : j = i := Discrete.eq_of_hom g.unop
      obtain rfl : g = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      simp)
  exact ⟨x, fun j ↦ hx (op j), fun y hy ↦ hx' y fun j ↦ hy j.unop⟩

/-- Elements of `H(∐ Aᵢ)` with prescribed pullbacks to the summands exist. -/
private lemma exists_sigma {I : Type u'} [Small.{v} I] (A : I → T) [HasCoproduct A]
    (s : ∀ i, H.obj (op (A i))) :
    ∃ x : H.obj (op (∐ A)), ∀ i, (H.map (Sigma.ι A i).op).hom x = s i := by
  obtain ⟨x, hx, -⟩ :=
    existsUnique_of_isColimit H (colimit.isColimit (Discrete.functor A)) fun j ↦ s j.as
  exact ⟨x, fun i ↦ hx ⟨i⟩⟩

/-- An element of `H(∐ Aᵢ)` is determined by its pullbacks to the summands. -/
private lemma sigma_ext {I : Type u'} [Small.{v} I] (A : I → T) [HasCoproduct A]
    {x y : H.obj (op (∐ A))}
    (h : ∀ i, (H.map (Sigma.ι A i).op).hom x = (H.map (Sigma.ι A i).op).hom y) : x = y :=
  (existsUnique_of_isColimit H (colimit.isColimit (Discrete.functor A))
    fun j ↦ (H.map (Sigma.ι A j.as).op).hom y).unique (fun j ↦ h j.as) fun _ ↦ rfl

end Coproducts

variable [HasZeroObject T] [Preadditive T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [H.IsHomological]

/-- The comparison map `(A ⟶ X) →+ H(A)`, `f ↦ H(f)(u)`, attached to an element `u` of `H(X)`. -/
private def eval {X : T} (u : H.obj (op X)) (A : T) : (A ⟶ X) →+ H.obj (op A) where
  toFun f := (H.map f.op).hom u
  map_zero' := by simp
  map_add' f g := by simp

private lemma eval_apply {X : T} (u : H.obj (op X)) {A : T} (f : A ⟶ X) :
    eval H u A f = (H.map f.op).hom u := rfl

private lemma eval_comp {X : T} (u : H.obj (op X)) {A B : T} (m : A ⟶ B) (f : B ⟶ X) :
    eval H u A (m ≫ f) = (H.map m.op).hom (eval H u B f) := by
  simp [eval_apply]

/-- A cohomological functor turns a distinguished triangle `A₁ ⟶ A₂ ⟶ A₃ ⟶ A₁⟦1⟧` into an exact
sequence `H(A₃) ⟶ H(A₂) ⟶ H(A₁)`. -/
private lemma exact_map_op {t : Triangle T} (ht : t ∈ distTriang T) :
    Function.Exact (H.map t.mor₂.op).hom (H.map t.mor₁.op).hom :=
  (ShortComplex.ab_exact_iff_function_exact _).1 (H.map_distinguished_op_exact t ht)

/-- The comparison map is bijective on a zero object. -/
private lemma bijective_eval_of_isZero {X : T} (u : H.obj (op X)) {Z : T} (hZ : IsZero Z) :
    Function.Bijective (eval H u Z) := by
  refine ⟨fun f g _ ↦ hZ.eq_of_src f g, fun y ↦ ⟨0, ?_⟩⟩
  have h := congrArg (fun φ ↦ φ.hom y) ((H.map_isZero hZ.op).eq_of_src (𝟙 _) 0)
  simp only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
    zero_apply] at h
  rw [_root_.map_zero, h]

/-- Bijectivity of the comparison map is invariant under isomorphism. -/
private lemma bijective_eval_of_iso {X : T} (u : H.obj (op X)) {A B : T} (e : A ≅ B)
    (h : Function.Bijective (eval H u A)) : Function.Bijective (eval H u B) := by
  have hcomp : (H.map e.hom.op).hom ∘ eval H u B = eval H u A ∘ (e.hom ≫ ·) :=
    funext fun f ↦ (eval_comp H u e.hom f).symm
  have hH : Function.Bijective (H.map e.hom.op).hom :=
    ConcreteCategory.bijective_of_isIso (H.map e.hom.op)
  have he : Function.Bijective (e.hom ≫ · : (B ⟶ X) → (A ⟶ X)) :=
    Function.bijective_iff_has_inverse.2 ⟨(e.inv ≫ ·), fun f ↦ by simp, fun f ↦ by simp⟩
  rw [← Function.Bijective.of_comp_iff' hH, hcomp]
  exact h.comp he

/-- The five lemma: along a distinguished triangle, the comparison map is bijective on the middle
vertex if it is bijective on the two others and their adjacent shifts. -/
private lemma bijective_eval_obj₂ {X : T} (u : H.obj (op X)) {t : Triangle T}
    (ht : t ∈ distTriang T) (h₁ : Function.Bijective (eval H u t.obj₁))
    (h₃ : Function.Bijective (eval H u t.obj₃))
    (h₁' : Function.Bijective (eval H u (t.obj₁⟦(1 : ℤ)⟧)))
    (h₃' : Function.Bijective (eval H u (t.obj₃⟦(-1 : ℤ)⟧))) :
    Function.Bijective (eval H u t.obj₂) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (Preadditive.leftComp X t.mor₃) (Preadditive.leftComp X t.mor₂)
    (Preadditive.leftComp X t.mor₁) (Preadditive.leftComp X t.invRotate.mor₁)
    (H.map t.mor₃.op).hom (H.map t.mor₂.op).hom (H.map t.mor₁.op).hom
    (H.map t.invRotate.mor₁.op).hom
    (eval H u _) (eval H u _) (eval H u _) (eval H u _) (eval H u _)
    (AddMonoidHom.ext fun f ↦ (eval_comp H u _ f).symm)
    (AddMonoidHom.ext fun f ↦ (eval_comp H u _ f).symm)
    (AddMonoidHom.ext fun f ↦ (eval_comp H u _ f).symm)
    (AddMonoidHom.ext fun f ↦ (eval_comp H u _ f).symm)
    (Triangle.exact_leftComp (rot_of_distTriang t ht) X) (Triangle.exact_leftComp ht X)
    (Triangle.exact_leftComp (inv_rot_of_distTriang t ht) X)
    (exact_map_op H (rot_of_distTriang t ht)) (exact_map_op H ht)
    (exact_map_op H (inv_rot_of_distTriang t ht))
    h₁'.2 h₃ h₁ h₃'.1

variable {H} in
/-- The objects `A` such that the comparison map is bijective on every shift of `A`. -/
private def bijectiveShifts {X : T} (u : H.obj (op X)) : ObjectProperty T :=
  fun A ↦ ∀ n : ℤ, Function.Bijective (eval H u (A⟦n⟧))

private lemma bijectiveShifts_shift {X : T} (u : H.obj (op X)) {A : T}
    (hA : bijectiveShifts u A) (a : ℤ) : bijectiveShifts u (A⟦a⟧) := fun n ↦
  bijective_eval_of_iso H u ((shiftFunctorAdd' T a n (a + n) rfl).app A) (hA (a + n))

private lemma bijectiveShifts_isClosedUnderIsomorphisms {X : T} (u : H.obj (op X)) :
    (bijectiveShifts u).IsClosedUnderIsomorphisms where
  of_iso e hA n := bijective_eval_of_iso H u ((shiftFunctor T n).mapIso e) (hA n)

private lemma bijectiveShifts_isTriangulated {X : T} (u : H.obj (op X)) :
    (bijectiveShifts u).IsTriangulated where
  exists_zero := ⟨0, isZero_zero T, fun n ↦
    bijective_eval_of_isZero H u ((shiftFunctor T n).map_isZero (isZero_zero T))⟩
  isStableUnderShiftBy a := ⟨fun _ hA ↦ bijectiveShifts_shift H u hA a⟩
  toIsTriangulatedClosed₂ :=
    have := bijectiveShifts_isClosedUnderIsomorphisms H u
    .mk' fun t ht h₁ h₃ n ↦
      bijective_eval_obj₂ H u (Triangle.shift_distinguished t ht n) (h₁ n) (h₃ n)
        (bijectiveShifts_shift H u h₁ n 1) (bijectiveShifts_shift H u h₃ n (-1))

variable [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H]

/-- The comparison map is bijective on a coproduct of objects on which it is bijective. -/
private lemma bijective_eval_of_isColimit {X : T} (u : H.obj (op X)) {J : Type u'}
    [Small.{v} J] {F : Discrete J ⥤ T} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, Function.Bijective (eval H u (F.obj j))) :
    Function.Bijective (eval H u c.pt) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦ hc.hom_ext fun j ↦ ?_, fun y ↦ ?_⟩
  · refine (h j).1 ?_
    rw [eval_comp, hf, _root_.map_zero, comp_zero, _root_.map_zero]
  · choose f hf using fun j ↦ (h j).2 ((H.map (c.ι.app j).op).hom y)
    refine ⟨hc.desc ⟨X, Discrete.natTrans f⟩, ?_⟩
    refine (existsUnique_of_isColimit H hc fun j ↦ (H.map (c.ι.app j).op).hom y).unique
      (fun j ↦ ?_) fun _ ↦ rfl
    refine (eval_comp H u (c.ι.app j) _).symm.trans ?_
    rw [hc.fac]
    exact hf j

private lemma bijectiveShifts_isClosedUnderColimitsOfShape {X : T} (u : H.obj (op X))
    (J : Type v) : (bijectiveShifts u).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := fun _ ⟨p⟩ n ↦
    bijective_eval_of_isColimit H u (isColimitOfPreserves (shiftFunctor T n) p.isColimit)
      fun j ↦ p.prop_diag_obj j n

variable [HasCoproducts.{v} T] {ι : Type v} (G : ι → T)

/-- The first stage of the construction: an element `u₀` of some `H(X₀)` of which every element of
every `H(G i)` is a pullback. -/
private lemma exists_surjective :
    ∃ (X : T) (u : H.obj (op X)), ∀ i, Function.Surjective (eval H u (G i)) := by
  let A : (Σ i, H.obj (op (G i))) → T := fun p ↦ G p.1
  obtain ⟨u, hu⟩ := exists_sigma H A fun p ↦ p.2
  exact ⟨∐ A, u, fun i s ↦ ⟨Sigma.ι A ⟨i, s⟩, hu ⟨i, s⟩⟩⟩

/-- The inductive step of the construction: a morphism `X ⟶ Y` killing every morphism from some
`G i` along which `u` pulls back to zero, and an element of `H(Y)` pulling back to `u`. -/
private lemma exists_step (X : T) (u : H.obj (op X)) :
    ∃ (Y : T) (j : X ⟶ Y) (v : H.obj (op Y)), (H.map j.op).hom v = u ∧
      ∀ i (f : G i ⟶ X), eval H u (G i) f = 0 → f ≫ j = 0 := by
  let A : (Σ i, {f : G i ⟶ X // eval H u (G i) f = 0}) → T := fun p ↦ G p.1
  let w : ∐ A ⟶ X := Sigma.desc fun p ↦ p.2.val
  obtain ⟨Y, j, δ, hT⟩ := distinguished_cocone_triangle w
  have hw : (H.map w.op).hom u = 0 := sigma_ext H A fun p ↦ by
    rw [_root_.map_zero, ← eval_apply H u w, ← eval_comp, Sigma.ι_comp_desc]
    exact p.2.property
  obtain ⟨v, hv⟩ := ((exact_map_op H hT) u).1 hw
  refine ⟨Y, j, v, hv, fun i f hf ↦ ?_⟩
  simpa [w] using Sigma.ι A ⟨i, f, hf⟩ ≫= comp_distTriang_mor_zero₁₂ _ hT

/-- Brown representability on the members of a family of compact objects: some element `u` of some
`H(X)` induces bijections `(G i ⟶ X) ≃ H(G i)`. -/
private lemma exists_bijective_eval (hG : ∀ i, IsCompactForCoproducts (G i)) :
    ∃ (X : T) (u : H.obj (op X)), ∀ i, Function.Bijective (eval H u (G i)) := by
  obtain ⟨X₀, u₀, h₀⟩ := exists_surjective H G
  choose Y j v hv hj using exists_step H G
  -- The sequence `X₀ ⟶ X₁ ⟶ ⋯` of objects with compatible elements.
  let S : ℕ → Σ X : T, H.obj (op X) :=
    fun n ↦ Nat.rec ⟨X₀, u₀⟩ (fun _ p ↦ ⟨Y p.1 p.2, v p.1 p.2⟩) n
  let D : ℕ ⥤ T := Functor.ofSequence fun n ↦ j (S n).1 (S n).2
  have hD (n : ℕ) : D.map (homOfLE (n.le_add_right 1)) = j (S n).1 (S n).2 :=
    Functor.ofSequence_map_homOfLE_succ _ n
  have := hasCoproductsOfShape_of_small.{v} T ℕ
  -- Its homotopy colimit `Z`, and an element of `H(Z)` pulling back to every `uₙ`.
  obtain ⟨Z, p, δ, hT⟩ := distinguished_cocone_triangle D.telescopeMap
  obtain ⟨w, hw⟩ := exists_sigma H D.obj fun n ↦ (S n).2
  have htel : (H.map D.telescopeMap.op).hom w = 0 := sigma_ext H D.obj fun n ↦ by
    rw [_root_.map_zero, ← eval_apply H w D.telescopeMap, ← eval_comp, Functor.ι_telescopeMap,
      _root_.map_sub, eval_comp, eval_apply, eval_apply, hw, hw, hD]
    exact sub_eq_zero.2 (hv _ _).symm
  obtain ⟨z, hz⟩ := ((exact_map_op H hT) w).1 htel
  have hzn (n : ℕ) : eval H z _ (Sigma.ι D.obj n ≫ p) = (S n).2 := by
    rw [eval_comp, eval_apply]
    exact (congrArg _ hz).trans (hw n)
  refine ⟨Z, z, fun i ↦ ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦ ?_, fun s ↦ ?_⟩⟩
  · -- A morphism `G i ⟶ Z` factors through a stage, where it is killed by the next step.
    obtain ⟨n, h, rfl⟩ := (hG i).exists_eq_comp_telescope hT f
    have hn : h ≫ D.map (homOfLE (n.le_add_right 1)) = 0 := by
      rw [hD]
      refine hj _ _ i h ?_
      rwa [eval_comp, hzn] at hf
    have hp : D.telescopeMap ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [← Functor.map_comp_ι_comp_of_telescopeMap_comp_eq_zero hp (n.le_add_right 1),
      reassoc_of% hn, zero_comp]
  · obtain ⟨f, rfl⟩ := h₀ i s
    exact ⟨f ≫ Sigma.ι D.obj 0 ≫ p, (eval_comp H z f _).trans (congrArg _ (hzn 0))⟩

variable {P : ObjectProperty T} [ObjectProperty.EssentiallySmall.{v} P]

/-- **Brown representability.** Let `T` be a pretriangulated category with coproducts, compactly
generated by an essentially small class `P` of compact objects: only the zero objects receive no
nonzero morphism from the shifts of the objects of `P`. Let `H : Tᵒᵖ ⥤ AddCommGrpCat` be a
cohomological functor sending coproducts to products. Then `H` is representable: there are an
object `X` and an element `u` of `H(X)` such that `f ↦ H(f)(u)` is a bijection `(A ⟶ X) ≃ H(A)`
for every object `A`. -/
theorem exists_bijective_of_isHomological (hP : P ≤ IsCompactForCoproducts)
    (hgen : (P.shiftClosure ℤ).rightOrthogonal = IsZero) :
    ∃ (X : T) (u : H.obj (op X)), ∀ A : T,
      Function.Bijective fun f : A ⟶ X ↦ (H.map f.op).hom u := by
  -- A set of representatives of the shifts of the objects of `P`, indexed by `Type v`.
  obtain ⟨Q, _, hQ, hQ'⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{v} (P.shiftClosure ℤ)
  let G : Shrink.{v} (Subtype Q) → T := fun i ↦ ((equivShrink _).symm i).val
  have hG (i) : IsCompactForCoproducts (G i) := by
    obtain ⟨K, a, e, hK⟩ := hQ _ ((equivShrink _).symm i).property
    exact ((hP K hK).shift a).of_iso e.symm
  obtain ⟨X, u, hu⟩ := exists_bijective_eval H G hG
  refine ⟨X, u, fun A ↦ ?_⟩
  have := bijectiveShifts_isTriangulated H u
  have := bijectiveShifts_isClosedUnderColimitsOfShape H u
  have hle : P ≤ bijectiveShifts u := fun A hA n ↦ by
    obtain ⟨Z, hZ, ⟨e⟩⟩ := hQ' _ ⟨A, n, Iso.refl _, hA⟩
    exact bijective_eval_of_iso H u (eqToIso (by simp [G]) ≪≫ e.symm)
      (hu (equivShrink _ ⟨Z, hZ⟩))
  have hA : bijectiveShifts u A := by
    rw [← ObjectProperty.localizingClosure_le_iff, (ObjectProperty.localizingClosure_eq_top_iff
      hP).2 hgen] at hle
    exact hle A trivial
  exact bijective_eval_of_iso H u ((shiftFunctorZero T ℤ).app A) (hA 0)

/-- **Brown representability**, with Mathlib's notion of representable functor: a cohomological
functor sending coproducts to products on a compactly generated pretriangulated category with
coproducts is representable. -/
theorem isRepresentable_of_isHomological (hP : P ≤ IsCompactForCoproducts)
    (hgen : (P.shiftClosure ℤ).rightOrthogonal = IsZero) :
    (H ⋙ forget AddCommGrpCat).IsRepresentable := by
  obtain ⟨X, u, hu⟩ := H.exists_bijective_of_isHomological hP hgen
  exact RepresentableBy.isRepresentable
    { homEquiv := Equiv.ofBijective _ (hu _)
      homEquiv_comp g f := by simp }

end Representability

variable [HasZeroObject T] [Preadditive T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [HasCoproducts.{v} T]
  {T' : Type u'} [Category.{v} T'] [HasZeroObject T'] [Preadditive T'] [HasShift T' ℤ]
  [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']
  {P : ObjectProperty T} [ObjectProperty.EssentiallySmall.{v} P]

/-- **Existence of right adjoints.** A triangulated functor which preserves coproducts, out of a
pretriangulated category with coproducts compactly generated by an essentially small class `P` of
compact objects, has a right adjoint. -/
theorem isLeftAdjoint_of_preservesCoproducts (F : T ⥤ T') [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v, PreservesColimitsOfShape (Discrete J) F] (hP : P ≤ IsCompactForCoproducts)
    (hgen : (P.shiftClosure ℤ).rightOrthogonal = IsZero) : F.IsLeftAdjoint := by
  have (J : Type v) : PreservesLimitsOfShape (Discrete J) F.op :=
    have := preservesColimitsOfShape_of_equiv (Discrete.opposite J).symm F
    preservesLimitsOfShape_op _ F
  refine isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top (funext fun Y ↦ eq_true ?_)
  obtain ⟨X, u, hu⟩ :=
    (F.op ⋙ preadditiveYoneda.obj Y).exists_bijective_of_isHomological hP hgen
  -- The element `u` is a morphism `F.obj X ⟶ Y`, and `preadditiveYoneda.obj Y` acts on morphisms
  -- by precomposition, so the bijection of `hu` is `f ↦ F.map f ≫ u` by definition.
  exact RepresentableBy.isRepresentable
    { homEquiv := Equiv.ofBijective (fun f ↦ F.map f ≫ u) (hu _)
      homEquiv_comp g f := F.map_comp_assoc g f u }

end CategoryTheory.Functor
