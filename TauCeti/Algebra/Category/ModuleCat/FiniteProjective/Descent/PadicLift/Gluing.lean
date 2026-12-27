/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Defs
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Gluing
import TauCeti.RingTheory.AdicCompletion.SpanSingleton

/-!
# Gluing sections of a `p`-adic lift

For a `p`-adic lift `ρ : R ⟶ R'`, the sheaf condition for `R'` implies the sheaf condition for `R`
along the same family. If `p ^ k` does not vanish everywhere, the image modulo `p` of a quotient by
`p ^ k` is independent of the choice of quotient. This allows us to glue the successive corrections
to a section of `R` using only gluing in `R'`.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, directory `drafts/W2` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open CategoryTheory Opposite

universe u v w t

namespace TauCeti.finiteProjectiveOver.IsPadicLift

variable {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} {ρ : R ⟶ R'} {p : ℕ}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

private theorem eq_zero_of_map_eq_zero (hρ : IsPadicLift ρ p)
    (hf : Presieve.IsSheafFor (R' ⋙ forget CommRingCat) (Presieve.ofArrows X f))
    {a : R.obj (op S)} (ha : ∀ i, (R.map (f i).op).hom a = 0) : a = 0 := by
  have := hρ.isAdicComplete S
  refine IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul (r := (p : R.obj (op S))) fun k ↦ ?_
  simp only [smul_eq_mul]
  induction k with
  | zero => exact ⟨a, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    rcases hρ.pow_eq_zero_or_dvd k with h0 | hk
    · exact ⟨0, by rw [hb, h0, zero_mul, mul_zero]⟩
    have h : (ρ.app (op S)).hom b = 0 := by
      refine (isSheafFor_iff.mp hf (fun _ ↦ 0)
        (fun _ _ _ _ _ _ ↦ by rw [map_zero, map_zero])).unique
        (fun i ↦ ?_) (fun _ ↦ map_zero _)
      obtain ⟨z, hz⟩ := hk (X i) ((R.map (f i).op).hom b) (by
        simpa only [hb, map_mul, map_pow, map_natCast] using ha i)
      rw [← NatTrans.naturality_hom_apply_op, hz, map_mul, map_natCast,
        hρ.natCast_eq_zero, zero_mul]
    obtain ⟨z, hz⟩ := hρ.dvd S b h
    exact ⟨z, by rw [hb, hz, pow_succ, mul_assoc]⟩

private theorem exists_correction (hρ : IsPadicLift ρ p)
    (hf : Presieve.IsSheafFor (R' ⋙ forget CommRingCat) (Presieve.ofArrows X f)) {k : ℕ}
    (c : ∀ i, R.obj (op (X i)))
    (hc : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
      u ≫ f i = v ≫ f j → (R.map u.op).hom (c i) = (R.map v.op).hom (c j))
    (hd : ∀ i, ∃ z, c i = (p : R.obj (op (X i))) ^ k * z) :
    ∃ b : R.obj (op S), ∀ i, ∃ z,
      c i - (R.map (f i).op).hom ((p : R.obj (op S)) ^ k * b) =
        (p : R.obj (op (X i))) ^ (k + 1) * z := by
  choose y hy using hd
  rcases hρ.pow_eq_zero_or_dvd k with h0 | hk
  · exact ⟨0, fun i ↦ ⟨0, by rw [hy, h0, zero_mul, mul_zero, map_zero, sub_zero, mul_zero]⟩⟩
  have hcompat : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j),
      u ≫ f i = v ≫ f j →
        (R'.map u.op).hom ((ρ.app (op (X i))).hom (y i)) =
          (R'.map v.op).hom ((ρ.app (op (X j))).hom (y j)) := by
    intro Y i j u v huv
    obtain ⟨z, hz⟩ := hk Y ((R.map u.op).hom (y i) - (R.map v.op).hom (y j)) (by
      rw [mul_sub, sub_eq_zero]
      simpa only [hy, map_mul, map_pow, map_natCast] using hc u v huv)
    rw [← NatTrans.naturality_hom_apply_op, ← NatTrans.naturality_hom_apply_op,
      ← sub_eq_zero, ← map_sub, hz,
      map_mul, map_natCast, hρ.natCast_eq_zero, zero_mul]
  obtain ⟨a, ha, -⟩ := isSheafFor_iff.mp hf _ hcompat
  obtain ⟨b, rfl⟩ := hρ.surjective S a
  refine ⟨b, fun i ↦ ?_⟩
  obtain ⟨z, hz⟩ := hρ.dvd (X i) (y i - (R.map (f i).op).hom b)
    (by rw [map_sub, NatTrans.naturality_hom_apply_op, ha, sub_self])
  exact ⟨z, by rw [hy, map_mul, map_pow, map_natCast, ← mul_sub, hz, pow_succ, mul_assoc]⟩

/-- The sheaf condition for a family passes to a `p`-adic lift. -/
theorem isSheafFor (hρ : IsPadicLift ρ p)
    (hf : Presieve.IsSheafFor (R' ⋙ forget CommRingCat) (Presieve.ofArrows X f)) :
    Presieve.IsSheafFor (R ⋙ forget CommRingCat) (Presieve.ofArrows X f) := by
  rw [isSheafFor_iff]
  intro c hc
  let Approx (k : ℕ) := {a : R.obj (op S) // ∀ i, ∃ z,
    c i - (R.map (f i).op).hom a = (p : R.obj (op (X i))) ^ k * z}
  choose b hb using fun k (a : Approx k) ↦ hρ.exists_correction hf
    (fun i ↦ c i - (R.map (f i).op).hom a.val) (fun Y i j u v huv ↦ by
      rw [map_sub, map_sub, hc u v huv, Functor.map_map_apply_op R rfl,
        Functor.map_map_apply_op R huv.symm]) a.property
  let a (k : ℕ) : Approx k :=
    Nat.rec (motive := Approx) ⟨0, fun i ↦ ⟨c i, by simp⟩⟩
      (fun k x ↦ ⟨x.val + (p : R.obj (op S)) ^ k * b k x, fun i ↦ by
        rw [map_add, ← sub_sub]
        exact hb k x i⟩) k
  have := hρ.isAdicComplete S
  obtain ⟨L, hL⟩ := IsPrecomplete.exists_forall_eq_add_pow_smul
    (r := (p : R.obj (op S))) (x := fun k ↦ (a k).val) (fun k ↦ ⟨b k (a k), rfl⟩)
  have h (i) : (R.map (f i).op).hom L = c i := by
    have := hρ.isAdicComplete (X i)
    refine sub_eq_zero.mp (IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul
      (r := (p : R.obj (op (X i)))) fun k ↦ ?_)
    obtain ⟨z, hz⟩ := (a k).property i
    obtain ⟨w, hw⟩ := hL k
    refine ⟨(R.map (f i).op).hom w - z, ?_⟩
    rw [hw, smul_eq_mul, map_add, map_mul, map_pow, map_natCast, smul_eq_mul, mul_sub, ← hz]
    abel
  exact ⟨L, h, fun a ha ↦ sub_eq_zero.mp (hρ.eq_zero_of_map_eq_zero hf fun i ↦ by
    rw [map_sub, ha, h, sub_self])⟩

end TauCeti.finiteProjectiveOver.IsPadicLift
