/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Endomorphism rings in the idempotent completion are corners

An object `P` of the idempotent completion `Karoubi C` of a preadditive category `C` is an object
`P.X` of `C` with an idempotent `P.p`, which is an idempotent of the ring `End P.X`
(`CategoryTheory.Idempotents.Karoubi.isIdempotentElem_p`). An endomorphism of `P` is an
endomorphism `f` of `P.X` with `f = P.p ≫ f ≫ P.p`, so the endomorphism ring of `P` is the corner
ring of `End P.X` at `P.p`, as an algebra when `C` is linear
(`CategoryTheory.Idempotents.Karoubi.endAlgEquivCorner`).

The idempotent `P.p` is full, i.e. generates `End P.X` as a two-sided ideal, exactly when the
identity of `P.X` decomposes in `Karoubi C` as a finite sum `∑ i, p i ≫ q i` of composites of
morphisms `p i : P.X ⟶ P` and `q i : P ⟶ P.X`
(`CategoryTheory.Idempotents.Karoubi.span_p_eq_top_iff`): a decomposition
`𝟙 = ∑ i, aᵢ ≫ P.p ≫ bᵢ` in `End P.X` is the same as such a family, with `p i = aᵢ ≫ P.p` and
`q i = P.p ≫ bᵢ`. When the finite biproducts of copies of `P` exist in `Karoubi C`, this says
that `P.X` is a retract of a finite sum of copies of `P`.

For right modules over a ring `A`, these are the facts that the endomorphism ring of a direct
summand `P` of `Aⁿ` is a corner of the matrix ring `Mₙ(A)`, cut out by the projection onto `P`,
and, for `n > 0`, that this projection is a full idempotent exactly when `P` is a generator. (For
left modules, the endomorphism ring of `Aⁿ` is the opposite ring `Mₙ(A)ᵐᵒᵖ`.)

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer (1999),
  Remark (18.10)(D), pp. 484–485, and the proof of Proposition (18.33), p. 491.
-/

public section

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type*} [Category* C]

/-- The idempotent of an object of `Karoubi C` is an idempotent of the endomorphism monoid of
the underlying object. -/
theorem isIdempotentElem_p (P : Karoubi C) : IsIdempotentElem (End.of P.p) :=
  End.ext P.idem

variable [Preadditive C]

section Corner

variable (R : Type*) [CommSemiring R] [Linear R C]

/-- **The endomorphism algebra of an object `P` of the idempotent completion is the corner of
`End P.X` at the idempotent `P.p`**: an endomorphism of `P` is an endomorphism `f` of `P.X` with
`f = P.p ≫ f ≫ P.p`. -/
def endAlgEquivCorner (P : Karoubi C) : End P ≃ₐ[R] (isIdempotentElem_p P).Corner where
  toFun f := ⟨End.of f.asHom.f, (Subsemigroup.mem_corner_iff (isIdempotentElem_p P)).2
    ⟨End.ext (comp_p _), End.ext (p_comp _)⟩⟩
  -- The compression `P.p * x * P.p` of `x` is `P.p ≫ x ≫ P.p`, as multiplication in `End P.X` is
  -- composition in the reverse order.
  invFun x := End.of ⟨x.val.asHom, congrArg End.asHom <|
    ((isIdempotentElem_p P).val_compress _).symm.trans
      (congrArg Subtype.val ((isIdempotentElem_p P).compress_val x))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Karoubi.endAlgEquivCorner` sends an endomorphism of `P` to its underlying morphism. -/
@[simp]
theorem asHom_val_endAlgEquivCorner_apply (P : Karoubi C) (f : End P) :
    (endAlgEquivCorner R P f).val.asHom = f.asHom.f :=
  (rfl)

/-- The inverse of `Karoubi.endAlgEquivCorner` sends an element of the corner to the endomorphism
of `P` with that underlying morphism. -/
@[simp]
theorem asHom_f_endAlgEquivCorner_symm_apply (P : Karoubi C) (x : (isIdempotentElem_p P).Corner) :
    ((endAlgEquivCorner R P).symm x).asHom.f = x.val.asHom :=
  (rfl)

end Corner

/-- **The idempotent of `P` is full in `End P.X` exactly when the identity of `P.X` factors
finitely through `P`**: there are finitely many morphisms `p i : P.X ⟶ P` and `q i : P ⟶ P.X` in
`Karoubi C` with `∑ i, p i ≫ q i = 𝟙 P.X`. When the finite biproducts of copies of `P` exist,
this says that `P.X` is a retract of a finite sum of copies of `P`. -/
theorem span_p_eq_top_iff (P : Karoubi C) :
    TwoSidedIdeal.span {End.of P.p} = ⊤ ↔
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → ((toKaroubi C).obj P.X ⟶ P))
        (q : ι → (P ⟶ (toKaroubi C).obj P.X)), ∑ i, p i ≫ q i = 𝟙 _ := by
  constructor
  · intro h
    obtain ⟨n, a, b, hab⟩ := TauCeti.TwoSidedIdeal.mem_span_singleton_iff_exists_sum.1
      (h ▸ TwoSidedIdeal.mem_top _ : (1 : End P.X) ∈ TwoSidedIdeal.span {End.of P.p})
    refine ⟨Fin n, inferInstance, fun i ↦ ⟨(b i).asHom ≫ P.p, by simp [P.idem]⟩,
      fun i ↦ ⟨P.p ≫ (a i).asHom, by simp [reassoc_of% P.idem]⟩, hom_ext _ _ ?_⟩
    have := congrArg End.asHom hab
    simp only [End.one_asHom, End.sum_asHom, End.mul_asHom] at this
    simp [sum_hom, reassoc_of% P.idem, this]
  · rintro ⟨ι, _, p, q, hpq⟩
    refine (TwoSidedIdeal.one_mem_iff _).1 ?_
    have hsum : (1 : End P.X) =
        ∑ i, End.of (X := P.X) (q i).f * End.of P.p * End.of (X := P.X) (p i).f := by
      ext
      have := congrArg Hom.f hpq
      simp only [sum_hom, comp_f, id_f, toKaroubi_obj_p] at this
      simp [← this]
    rw [hsum]
    exact sum_mem fun i _ ↦ TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))

end CategoryTheory.Idempotents.Karoubi
