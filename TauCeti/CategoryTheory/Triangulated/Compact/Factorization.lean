/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough
public import TauCeti.CategoryTheory.Triangulated.Compact.Basic
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

/-!
# Morphisms from compact objects into a localizing closure

Let `Q` be a triangulated subcategory of a pretriangulated category `T` whose objects are all
compact for coproducts. If `N` lies in the localizing closure of `Q` and `E` is
compact, then every morphism `E ⟶ N` factors through an object of `Q`. Consequently a compact
object of the localizing closure is a direct summand of an object of `Q`.

The proof first replaces `Q` by its isomorphism closure, which has the same localizing closure,
and considers the objects `N` such that every morphism from a compact object to `N`
factors through an object of `Q`. They contain `Q` and are closed under isomorphisms, shifts and
coproducts indexed by `Type v`; the factorization of a morphism into a coproduct is a finite sum
of factorizations, because the source is compact. The point is closure under extensions. For an
`N` of this class, if `C` lies in `Q`, `E` is compact and `E ⟶ C ⟶ N` is zero, then `C ⟶ N`
extends to the cone of `E ⟶ C`, which is compact, so it factors through some `C₁` in `Q` with
`E ⟶ C ⟶ C₁` zero. Given a distinguished triangle `N' ⟶ N ⟶ N'' ⟶ N'⟦1⟧` with `N'` and `N''`
in the class and `f : E ⟶ N`, factor `E ⟶ N''` through `C''` in `Q`, apply the remark to
`C'' ⟶ N'⟦1⟧`, take the fibre `K` of `C'' ⟶ C₁`, which lies in `Q`, and map `K` to `N` by the
axiom on morphisms of triangles; then `f` is the sum of a morphism through `K` and a morphism
through `N'`. No homotopy colimit and no octahedral axiom is used.

## Main results

* `CategoryTheory.ObjectProperty.factorsThrough_of_prop_localizingClosure`: a morphism from a
  compact object to an object of the localizing closure of `Q` factors through an object of `Q`.
* `CategoryTheory.ObjectProperty.prop_retractClosure_of_prop_localizingClosure`: a compact object
  of the localizing closure of `Q` is a direct summand of an object of `Q`.

## References

* [Stacks Project, Tag 09SN](https://stacks.math.columbia.edu/tag/09SN) (Lemma 13.37.3) and
  [Stacks Project, Tag 09SP](https://stacks.math.columbia.edu/tag/09SP) (Lemma 13.37.4).
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject TauCeti

universe v u

namespace CategoryTheory.ObjectProperty

section Preadditive

variable {T : Type u} [Category.{v} T] [Preadditive T] (Q : ObjectProperty T)

/-- The objects `N` such that every morphism from a compact object to `N` factors through an
object of `Q`. -/
private def compactFactorsThrough : ObjectProperty T := fun N ↦
  ∀ ⦃E : T⦄, IsCompactForCoproducts E → ∀ f : E ⟶ N, Q.FactorsThrough f

/-- A morphism from a compact object into a coproduct factors through an object of `Q` as soon as
every morphism into each summand does: it is a finite sum of such morphisms. -/
private lemma factorsThrough_of_isCompactForCoproducts_sigma [HasBinaryBiproducts T]
    [Q.IsClosedUnderBinaryProducts] [Q.Nonempty] {E : T}
    (hE : IsCompactForCoproducts E) {J : Type v} (X : J → T) [HasCoproduct X]
    (h : ∀ j (g : E ⟶ X j), Q.FactorsThrough g) (f : E ⟶ ∐ X) : Q.FactorsThrough f := by
  classical
  obtain ⟨a, rfl⟩ := (isCompactForCoproducts_iff_surjective E).1 hE J X f
  induction a using DirectSum.induction_on with
  | zero => simpa using FactorsThrough.zero Q E (∐ X)
  | of j g => simpa using (h j g).comp_right (Sigma.ι X j)
  | add a b ha hb => simpa using ha.add hb

namespace compactFactorsThrough

variable {Q}

/-- The class contains `Q`. -/
private lemma of_prop {N : T} (hN : Q N) : compactFactorsThrough Q N := fun _ _ f ↦ by
  simpa using factorsThrough_comp Q hN f (𝟙 N)

/-- The class is closed under isomorphisms. -/
private lemma of_iso {N N' : T} (hN : compactFactorsThrough Q N) (e : N ≅ N') :
    compactFactorsThrough Q N' := fun _ hE f ↦ by
  simpa using (hN hE (f ≫ e.inv)).comp_right e.hom

/-- The class is stable under shifts, because compact objects are. -/
private lemma shift [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Q.IsStableUnderShift ℤ] {N : T} (hN : compactFactorsThrough Q N) (n : ℤ) :
    compactFactorsThrough Q (N⟦n⟧) := fun E hE f ↦ by
  let eE : E⟦-n⟧⟦n⟧ ≅ E := (shiftFunctorCompIsoId T (-n) n (neg_add_cancel n)).app E
  obtain ⟨C, hC, a, b, hab⟩ := (factorsThrough_iff Q _).1
    (hN (hE.shift (-n)) ((shiftFunctor T n).preimage (eE.hom ≫ f)))
  have hf : f = (eE.inv ≫ a⟦n⟧') ≫ b⟦n⟧' := by
    rw [Category.assoc, ← Functor.map_comp, ← hab, Functor.map_preimage, Iso.inv_hom_id_assoc]
  rw [hf]
  exact factorsThrough_comp Q (Q.le_shift n C hC) _ _

end compactFactorsThrough

end Preadditive

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {Q : ObjectProperty T} [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
  (hQ : ∀ X, Q X → IsCompactForCoproducts X)
include hQ

namespace compactFactorsThrough

omit [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms] in
/-- If `C` lies in `Q`, `E` is compact and `E ⟶ C ⟶ N` is zero, then `C ⟶ N` factors through
some `C₁` in `Q` by a morphism `C ⟶ C₁` killing `E ⟶ C`. -/
private lemma exists_factorization_of_comp_eq_zero {N : T} (hN : compactFactorsThrough Q N)
    {E C : T} (hE : IsCompactForCoproducts E) (hC : Q C) (u : E ⟶ C) (g : C ⟶ N)
    (hug : u ≫ g = 0) :
    ∃ (C₁ : T) (_ : Q C₁) (a : C ⟶ C₁) (b : C₁ ⟶ N), g = a ≫ b ∧ u ≫ a = 0 := by
  obtain ⟨D, v, w, ht⟩ := distinguished_cocone_triangle u
  obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₂ _ ht g hug
  have hD : IsCompactForCoproducts D := IsCompactForCoproducts.of_distTriang₃ ht hE (hQ C hC)
  obtain ⟨C₁, hC₁, a', b, rfl⟩ := (factorsThrough_iff Q g').1 (hN hD g')
  refine ⟨C₁, hC₁, v ≫ a', b, by simp [hg'], ?_⟩
  rw [← Category.assoc, show u ≫ v = 0 from comp_distTriang_mor_zero₁₂ _ ht, zero_comp]

/-- The class is closed under extensions: the middle vertex of a distinguished triangle whose
outer vertices lie in the class lies in it. -/
private lemma of_distTriang₂ {t : Triangle T} (ht : t ∈ distTriang T)
    (h₁ : compactFactorsThrough Q t.obj₁) (h₃ : compactFactorsThrough Q t.obj₃) :
    compactFactorsThrough Q t.obj₂ := fun E hE f ↦ by
  -- Factor `E ⟶ N''` through `C''` in `Q`.
  obtain ⟨C'', hC'', p, q, hpq⟩ := (factorsThrough_iff Q _).1 (h₃ hE (f ≫ t.mor₂))
  -- Factor `C'' ⟶ N'⟦1⟧` through `C₁` in `Q` by a morphism killing `p`.
  obtain ⟨C₁, hC₁, a, b, hab, hpa⟩ := exists_factorization_of_comp_eq_zero hQ (h₁.shift 1) hE
    hC'' p (q ≫ t.mor₃) (by
      rw [← Category.assoc, ← hpq, Category.assoc, comp_distTriang_mor_zero₂₃ _ ht, comp_zero])
  -- The fibre `K` of `C'' ⟶ C₁` lies in `Q`, and `p` lifts to it.
  obtain ⟨K, k, δ, hK⟩ := distinguished_cocone_triangle₁ a
  have hKQ : Q K := Q.ext_of_isTriangulatedClosed₁ _ hK hC'' hC₁
  obtain ⟨e, he⟩ : ∃ e : E ⟶ K, p = e ≫ k := Triangle.coyoneda_exact₂ _ hK p hpa
  -- Map `K` to `N` compatibly with `C'' ⟶ N''`.
  obtain ⟨m, hm, -⟩ : ∃ m : K ⟶ t.obj₂, k ≫ q = m ≫ t.mor₂ ∧ _ :=
    complete_distinguished_triangle_morphism₁ _ _ hK (rot_of_distTriang _ ht) q b hab.symm
  -- The difference `f - e ≫ m` comes from `N'`.
  obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ _ ht (f - e ≫ m) (by
    rw [Preadditive.sub_comp, Category.assoc, ← hm, ← Category.assoc, ← he, hpq, sub_self])
  rw [show f = e ≫ m + h ≫ t.mor₁ by rw [← hh]; abel]
  exact (factorsThrough_comp Q hKQ e m).add ((h₁ hE h).comp_right _)

end compactFactorsThrough

/-- The class of objects receiving only factorizable morphisms from compact objects is a
triangulated subcategory closed under coproducts, and it contains `Q`. -/
private lemma localizingClosure_le_compactFactorsThrough :
    Q.localizingClosure ≤ compactFactorsThrough Q := by
  have : (compactFactorsThrough Q).IsClosedUnderIsomorphisms := ⟨fun e hN ↦ hN.of_iso e⟩
  have : (compactFactorsThrough Q).IsTriangulated :=
    { exists_zero := by
        obtain ⟨Z, hZ, hQZ⟩ := Q.exists_prop_of_containsZero
        exact ⟨Z, hZ, .of_prop hQZ⟩
      isStableUnderShiftBy n := ⟨fun _ hN ↦ hN.shift n⟩
      toIsTriangulatedClosed₂ := .mk' fun _ ht h₁ h₃ ↦
        compactFactorsThrough.of_distTriang₂ hQ ht h₁ h₃ }
  have (J : Type v) : (compactFactorsThrough Q).IsClosedUnderColimitsOfShape (Discrete J) := by
    refine .mk' ?_
    rintro _ ⟨F, hF⟩ E hE f
    have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
      hasColimit_of_iso Discrete.natIsoFunctor.symm
    let e := HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := F))
    simpa using (factorsThrough_of_isCompactForCoproducts_sigma Q hE (F.obj ∘ Discrete.mk)
      (fun j g ↦ hF ⟨j⟩ hE g) (f ≫ e.hom)).comp_right e.inv
  exact localizingClosure_le fun _ hN ↦ .of_prop hN

omit [Q.IsClosedUnderIsomorphisms] in
/-- **Morphisms from a compact object into a localizing closure factor through the generating
class.** Let `Q` be a triangulated subcategory whose objects are compact for coproducts. If `N`
lies in the localizing closure of `Q` and `E` is compact, then every morphism `E ⟶ N` factors
through an object of `Q`. -/
theorem factorsThrough_of_prop_localizingClosure {E N : T} (hE : IsCompactForCoproducts E)
    (hN : Q.localizingClosure N) (f : E ⟶ N) :
    Q.FactorsThrough f := by
  -- Pass to the isomorphism closure of `Q`, which has the same localizing closure.
  have hQ' (X : T) (hX : Q.isoClosure X) : IsCompactForCoproducts X := by
    obtain ⟨Y, hY, ⟨e⟩⟩ := hX
    exact (hQ Y hY).of_iso e.symm
  obtain ⟨C, ⟨Y, hY, ⟨e⟩⟩, i, p, rfl⟩ := (factorsThrough_iff _ f).1
    (localizingClosure_le_compactFactorsThrough hQ' N
      (monotone_localizingClosure Q.le_isoClosure N hN) hE f)
  simpa using factorsThrough_comp Q hY (i ≫ e.hom) (e.inv ≫ p)

omit [Q.IsClosedUnderIsomorphisms] in
/-- A compact object of the localizing closure of `Q` is a direct summand of an object of `Q`,
when the objects of `Q` are compact for coproducts. -/
theorem prop_retractClosure_of_prop_localizingClosure {N : T} (hN : Q.localizingClosure N)
    (hN' : IsCompactForCoproducts N) : Q.retractClosure N := by
  obtain ⟨C, hC, i, r, h⟩ := (factorsThrough_iff Q (𝟙 N)).1
    (factorsThrough_of_prop_localizingClosure hQ hN' hN (𝟙 N))
  exact ⟨C, hC, ⟨⟨i, r, h.symm⟩⟩⟩

end CategoryTheory.ObjectProperty
