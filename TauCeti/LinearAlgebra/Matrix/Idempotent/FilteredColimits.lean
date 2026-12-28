/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.FilteredColimits
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Monoid

/-!
# Idempotent matrices over filtered colimits

An idempotent matrix over a filtered colimit of semirings comes from an idempotent matrix of the
same size at some stage, and two square matrices over a stage whose images in the colimit are
equivalent idempotents become equivalent idempotents at a later stage. Both statements hold because
an idempotent matrix, and an equivalence between two of them, consist of finitely many matrix
entries subject to finitely many equations.

In terms of the idempotent monoid `V(R)` (`TauCeti.IdempotentMonoid`), every class over the colimit
comes from a stage, and two classes at a stage with the same image over the colimit already agree
at a later stage. This is the form in which the statements pass to the projective `K₀`, the group
completion of `V(R)`. The transition maps need not be injective, and the semirings need not be
commutative.

## Main results

* `CategoryTheory.Limits.IsColimit.exists_isIdempotentElem_lift`: descent of an idempotent matrix.
* `CategoryTheory.Limits.IsColimit.exists_idempotentEquivalent_map`: descent of an equivalence of
  idempotent matrices.
* `CategoryTheory.Limits.IsColimit.exists_idempotentMonoid_lift` and
  `CategoryTheory.Limits.IsColimit.exists_idempotentMonoid_map_eq`: the two statements for `V(R)`,
  with the versions `exists_idempotentMonoid_lift_ringCat` and
  `exists_idempotentMonoid_map_eq_ringCat` for diagrams of rings.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2, where `K₀` is
  described by idempotent matrices and shown to commute with filtered colimits of rings.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, §1.2.
-/

public section

open CategoryTheory CategoryTheory.Limits Matrix TauCeti

universe v u

namespace CategoryTheory.Limits.IsColimit

section Blocks

variable {A B ι κ : Type*} [Semiring A] [Semiring B]

/-- The six equations defining an equivalence of idempotents `e = x * y` and `f = y * x`
(`Matrix.idempotentEquivalent_iff`), as three equations between square block matrices. -/
private theorem fromBlocks_mul_eq_iff [Fintype ι] [Fintype κ] {e : Matrix ι ι A}
    {f : Matrix κ κ A} {x : Matrix ι κ A} {y : Matrix κ ι A} :
    (fromBlocks 0 x y 0 * fromBlocks 0 x y 0 = fromBlocks e 0 0 f ∧
      fromBlocks e 0 0 f * fromBlocks 0 x y 0 = fromBlocks 0 x y 0 ∧
      fromBlocks 0 x y 0 * fromBlocks e 0 0 f = fromBlocks 0 x y 0) ↔
    x * y = e ∧ y * x = f ∧ e * x = x ∧ x * f = x ∧ f * y = y ∧ y * e = y := by
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero]
  tauto

private theorem map_fromBlocks_diagonal (φ : A →+* B) (e : Matrix ι ι A) (f : Matrix κ κ A) :
    (fromBlocks e 0 0 f).map φ = fromBlocks (e.map φ) 0 0 (f.map φ) := by
  simp [fromBlocks_map]

private theorem map_fromBlocks_zero_diagonal (φ : A →+* B) (x : Matrix ι κ A)
    (y : Matrix κ ι A) :
    (fromBlocks 0 x y 0).map φ = fromBlocks 0 (x.map φ) (y.map φ) 0 := by
  simp [fromBlocks_map]

end Blocks

variable {J : Type v} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ SemiRingCat.{max v u}} {c : Cocone F}

/-- An idempotent matrix over a filtered colimit of semirings lifts to an idempotent matrix of the
same size at some stage. -/
theorem exists_isIdempotentElem_lift (hc : IsColimit c) {ι : Type*} [Fintype ι]
    {e : Matrix ι ι c.pt} (he : IsIdempotentElem e) :
    ∃ (i : J) (e' : Matrix ι ι (F.obj i)), IsIdempotentElem e' ∧ e'.map (c.ι.app i).hom = e := by
  obtain ⟨i, M, hM⟩ := exists_matrix_lift_family hc fun _ : Unit ↦ e
  obtain ⟨j, g, hg⟩ := exists_matrix_map_family_eq hc (M := fun _ : Unit ↦ M () * M ()) (N := M)
    fun _ ↦ by rw [Matrix.map_mul, hM, he.eq]
  exact ⟨j, (M ()).map (F.map g).hom, by rw [IsIdempotentElem, ← Matrix.map_mul, hg],
    by rw [map_map_cocone_ι, hM]⟩

/-- Two square matrices over a stage of a filtered colimit of semirings, possibly of different
sizes, whose images over the colimit are equivalent idempotents become equivalent idempotents at a
later stage. -/
theorem exists_idempotentEquivalent_map (hc : IsColimit c) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {i : J} {e : Matrix ι ι (F.obj i)} {f : Matrix κ κ (F.obj i)}
    (h : IdempotentEquivalent (e.map (c.ι.app i).hom) (f.map (c.ι.app i).hom)) :
    ∃ (j : J) (g : i ⟶ j),
      IdempotentEquivalent (e.map (F.map g).hom) (f.map (F.map g).hom) := by
  obtain ⟨x, y, hxy, hyx, hex, hxf, hfy, hye⟩ := idempotentEquivalent_iff.1 h
  -- Lift `x` and `y` to a common stage `j` after `i`, as the two corners of one block matrix.
  obtain ⟨i', M, hM⟩ := exists_matrix_lift_family hc fun _ : Unit ↦ fromBlocks 0 x y 0
  let j := IsFiltered.max i i'
  let a : i ⟶ j := IsFiltered.leftToMax i i'
  let N : Matrix (ι ⊕ κ) (ι ⊕ κ) (F.obj j) := (M ()).map (F.map (IsFiltered.rightToMax i i')).hom
  have hN : N.map (c.ι.app j).hom = fromBlocks 0 x y 0 := by rw [map_map_cocone_ι, hM]
  let z : Matrix (ι ⊕ κ) (ι ⊕ κ) (F.obj j) := fromBlocks 0 N.toBlocks₁₂ N.toBlocks₂₁ 0
  let w : Matrix (ι ⊕ κ) (ι ⊕ κ) (F.obj j) :=
    fromBlocks (e.map (F.map a).hom) 0 0 (f.map (F.map a).hom)
  have hz : z.map (c.ι.app j).hom = fromBlocks 0 x y 0 := by
    rw [map_fromBlocks_zero_diagonal]
    exact congrArg₂ (fromBlocks 0 · · 0) (congrArg toBlocks₁₂ hN) (congrArg toBlocks₂₁ hN)
  have hw : w.map (c.ι.app j).hom =
      fromBlocks (e.map (c.ι.app i).hom) 0 0 (f.map (c.ι.app i).hom) := by
    rw [map_fromBlocks_diagonal, map_map_cocone_ι, map_map_cocone_ι]
  -- The equations between `z` and `w` over the colimit hold at a later stage `k`.
  obtain ⟨hzz, hwz, hzw⟩ := fromBlocks_mul_eq_iff.2 ⟨hxy, hyx, hex, hxf, hfy, hye⟩
  obtain ⟨k, b, hb⟩ := exists_matrix_map_family_eq hc (M := ![z * z, w * z, z * w])
    (N := ![w, z, z]) fun s ↦ by
      fin_cases s
      exacts [Matrix.map_mul.trans (by rw [hz, hzz]; exact hw.symm),
        Matrix.map_mul.trans (by rw [hz, hw, hwz]; exact hz.symm),
        Matrix.map_mul.trans (by rw [hz, hw, hzw]; exact hz.symm)]
  have hw' : w.map (F.map b).hom =
      fromBlocks (e.map (F.map (a ≫ b)).hom) 0 0 (f.map (F.map (a ≫ b)).hom) := by
    rw [map_fromBlocks_diagonal, F.map_comp, SemiRingCat.hom_comp, RingHom.coe_comp,
      ← Matrix.map_map, ← Matrix.map_map]
  refine ⟨k, a ≫ b, idempotentEquivalent_iff.2 ⟨N.toBlocks₁₂.map (F.map b).hom,
    N.toBlocks₂₁.map (F.map b).hom, fromBlocks_mul_eq_iff.1 ?_⟩⟩
  rw [← hw', ← map_fromBlocks_zero_diagonal]
  exact ⟨Matrix.map_mul.symm.trans (hb 0), Matrix.map_mul.symm.trans (hb 1),
    Matrix.map_mul.symm.trans (hb 2)⟩

/-- Every class in the idempotent monoid of a filtered colimit of semirings comes from a stage. -/
theorem exists_idempotentMonoid_lift (hc : IsColimit c) (x : IdempotentMonoid c.pt) :
    ∃ (i : J) (y : IdempotentMonoid (F.obj i)),
      IdempotentMonoid.map (c.ι.app i).hom.toNonUnitalRingHom y = x := by
  induction x using IdempotentMonoid.ind with | mk n e he
  obtain ⟨i, e', he', h⟩ := exists_isIdempotentElem_lift hc he
  exact ⟨i, .mk e' he', (IdempotentMonoid.map_mk _ _ _).trans
    (IdempotentMonoid.mk_congr_matrix _ _ h)⟩

/-- Two classes in the idempotent monoid of a stage that agree over the colimit already agree at a
later stage. -/
theorem exists_idempotentMonoid_map_eq (hc : IsColimit c) {i : J}
    {x y : IdempotentMonoid (F.obj i)}
    (h : IdempotentMonoid.map (c.ι.app i).hom.toNonUnitalRingHom x =
      IdempotentMonoid.map (c.ι.app i).hom.toNonUnitalRingHom y) :
    ∃ (j : J) (f : i ⟶ j),
      IdempotentMonoid.map (F.map f).hom.toNonUnitalRingHom x =
        IdempotentMonoid.map (F.map f).hom.toNonUnitalRingHom y := by
  induction x using IdempotentMonoid.ind with | mk m e he
  induction y using IdempotentMonoid.ind with | mk n e' he'
  simp only [IdempotentMonoid.map_mk, IdempotentMonoid.mk_eq_mk_iff] at h ⊢
  exact exists_idempotentEquivalent_map hc h

section RingCat

variable {F : J ⥤ RingCat.{max v u}} {c : Cocone F}

/-- Every class in the idempotent monoid of a filtered colimit of rings comes from a stage. This is
`CategoryTheory.Limits.IsColimit.exists_idempotentMonoid_lift` for the underlying semirings. -/
theorem exists_idempotentMonoid_lift_ringCat (hc : IsColimit c) (x : IdempotentMonoid c.pt) :
    ∃ (i : J) (y : IdempotentMonoid (F.obj i)),
      IdempotentMonoid.map (c.ι.app i).hom.toNonUnitalRingHom y = x :=
  -- By definition, `forget₂ RingCat SemiRingCat` keeps the carriers and the homomorphisms.
  hc.mapCoconeSemiRing.exists_idempotentMonoid_lift x

/-- Two classes in the idempotent monoid of a stage that agree over a filtered colimit of rings
already agree at a later stage. This is
`CategoryTheory.Limits.IsColimit.exists_idempotentMonoid_map_eq` for the underlying semirings. -/
theorem exists_idempotentMonoid_map_eq_ringCat (hc : IsColimit c) {i : J}
    {x y : IdempotentMonoid (F.obj i)}
    (h : IdempotentMonoid.map (c.ι.app i).hom.toNonUnitalRingHom x =
      IdempotentMonoid.map (c.ι.app i).hom.toNonUnitalRingHom y) :
    ∃ (j : J) (f : i ⟶ j),
      IdempotentMonoid.map (F.map f).hom.toNonUnitalRingHom x =
        IdempotentMonoid.map (F.map f).hom.toNonUnitalRingHom y :=
  -- By definition, `forget₂ RingCat SemiRingCat` keeps the carriers and the homomorphisms.
  hc.mapCoconeSemiRing.exists_idempotentMonoid_map_eq h

end RingCat

end CategoryTheory.Limits.IsColimit
