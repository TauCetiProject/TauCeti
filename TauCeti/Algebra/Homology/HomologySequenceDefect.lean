/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence

/-!
# Connecting homomorphisms and maps that commute with the differential up to a defect

Let `S` and `T` be short exact sequences of homological complexes in an abelian category, with
morphisms of complexes `a : S.X₁ ⟶ T.X₁` and `e : S.X₃ ⟶ T.X₃`, and let `b` be compatible maps
between the terms of `S.X₂` and `T.X₂`. Assume that `b` commutes with the differential only up to
a map `h` from the quotient complex to the subcomplex, `b ≫ d = d ≫ b + g ≫ h ≫ f`. Then `h` sends
cycles to cycles, and the connecting homomorphisms satisfy `H(e) ≫ δ = δ ≫ H(a) + H(h)`. For `h = 0`
this is the naturality of the connecting homomorphism.

The typical case is a multiplication by a function `r` on complexes of differential forms, whose
defect is the exterior product with `dr`. The formula is then the Leibniz rule for the connection
defined by the connecting homomorphism.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.iCycles_comp_defect_comp_d`: the defect sends cycles to
  cycles.
* `CategoryTheory.ShortComplex.ShortExact.homologyπ_homologyMap_comp_δ_of_defect` and
  `CategoryTheory.ShortComplex.ShortExact.homologyMap_comp_δ_of_defect`: the formula above.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, §2.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (hT : T.ShortExact)
  {i j : ι} (hij : c.Rel i j) (a : S.X₁ ⟶ T.X₁) (e : S.X₃ ⟶ T.X₃)
  {bi : S.X₂.X i ⟶ T.X₂.X i} {bj : S.X₂.X j ⟶ T.X₂.X j} {h : S.X₃.X i ⟶ T.X₁.X j}

include hS in
/-- Locally, a cycle of the quotient complex lifts to a chain of the middle complex whose
differential comes from a chain of the subcomplex. -/
private lemma exists_lift_iCycles :
    ∃ (P : C) (p : P ⟶ S.X₃.cycles i) (_ : Epi p) (x₂ : P ⟶ S.X₂.X i) (x₁ : P ⟶ S.X₁.X j),
      x₂ ≫ S.g.f i = p ≫ S.X₃.iCycles i ∧ x₁ ≫ S.f.f j = x₂ ≫ S.X₂.d i j := by
  have := hS.epi_g
  have hj := (hS.map_of_exact (eval C c j)).exact
  have := hS.mono_f
  have : Mono (S.map (eval C c j)).f := inferInstanceAs (Mono (S.f.f j))
  refine ⟨pullback (S.X₃.iCycles i) (S.g.f i), pullback.fst _ _, inferInstance, pullback.snd _ _,
    hj.lift (pullback.snd _ _ ≫ S.X₂.d i j) ?_, pullback.condition.symm, hj.lift_f _ _⟩
  -- the maps of `S.map (eval C c j)` are by definition those of `S` in degree `j`
  change (pullback.snd _ _ ≫ S.X₂.d i j) ≫ S.g.f j = 0
  rw [Category.assoc, ← S.g.comm, ← pullback.condition_assoc, iCycles_d, comp_zero]

include hS hT in
/-- The defect sends cycles to cycles. -/
lemma iCycles_comp_defect_comp_d (hf : S.f.f j ≫ bj = a.f j ≫ T.f.f j)
    (hd : bi ≫ T.X₂.d i j = S.X₂.d i j ≫ bj + S.g.f i ≫ h ≫ T.f.f j) (k : ι) :
    (S.X₃.iCycles i ≫ h) ≫ T.X₁.d j k = 0 := by
  obtain ⟨P, p, _, x₂, x₁, h₂, h₁⟩ := hS.exists_lift_iCycles (i := i) (j := j)
  have := hS.mono_f
  have := hT.mono_f
  have hx₁ : x₁ ≫ S.X₁.d j k = 0 := by
    rw [← cancel_mono (S.f.f k), Category.assoc, ← S.f.comm, reassoc_of% h₁, d_comp_d, comp_zero,
      zero_comp]
  have key : x₂ ≫ S.g.f i ≫ h ≫ T.f.f j = x₂ ≫ bi ≫ T.X₂.d i j - x₁ ≫ a.f j ≫ T.f.f j := by
    rw [hd, ← hf, reassoc_of% h₁, Preadditive.comp_add, add_sub_cancel_left]
  rw [← cancel_epi p, ← cancel_mono (T.f.f k), comp_zero, zero_comp]
  calc _ = (x₂ ≫ S.g.f i ≫ h ≫ T.f.f j) ≫ T.X₂.d j k := by simp [reassoc_of% h₂]
    _ = 0 := by simp [key, reassoc_of% hx₁]

/-- The formula `H(e) ≫ δ = δ ≫ H(a) + H(h)` on cycles. -/
lemma homologyπ_homologyMap_comp_δ_of_defect (hf : S.f.f j ≫ bj = a.f j ≫ T.f.f j)
    (hg : bi ≫ T.g.f i = S.g.f i ≫ e.f i)
    (hd : bi ≫ T.X₂.d i j = S.X₂.d i j ≫ bj + S.g.f i ≫ h ≫ T.f.f j) (k : ι)
    (hk : c.next j = k) :
    S.X₃.homologyπ i ≫ HomologicalComplex.homologyMap e i ≫ hT.δ i j hij =
      S.X₃.homologyπ i ≫ hS.δ i j hij ≫ HomologicalComplex.homologyMap a j +
        T.X₁.liftCycles (S.X₃.iCycles i ≫ h) k hk
          (hS.iCycles_comp_defect_comp_d hT a hf hd k) ≫ T.X₁.homologyπ j := by
  obtain ⟨P, p, _, x₂, x₁, h₂, h₁⟩ := hS.exists_lift_iCycles (i := i) (j := j)
  rw [← cancel_epi p]
  have hS' := hS.δ_eq i j hij (p ≫ S.X₃.iCycles i) (by simp) x₂ h₂ x₁ h₁ k hk
  have hT' := hT.δ_eq i j hij (p ≫ S.X₃.iCycles i ≫ e.f i) (by simp) (x₂ ≫ bi)
    (by rw [Category.assoc, hg, reassoc_of% h₂]) (x₁ ≫ a.f j + p ≫ S.X₃.iCycles i ≫ h)
    (by simp [hd, ← hf, reassoc_of% h₁, reassoc_of% h₂]) k hk
  have e₁ : S.X₃.liftCycles (p ≫ S.X₃.iCycles i) j (c.next_eq' hij) (by simp) = p := by
    simp [← cancel_mono (S.X₃.iCycles i)]
  have e₂ : T.X₃.liftCycles (p ≫ S.X₃.iCycles i ≫ e.f i) j (c.next_eq' hij) (by simp) =
      p ≫ HomologicalComplex.cyclesMap e i := by simp [← cancel_mono (T.X₃.iCycles i)]
  rw [e₁] at hS'
  rw [e₂] at hT'
  rw [HomologicalComplex.homologyπ_naturality_assoc, ← Category.assoc, hT']
  simp only [Preadditive.comp_add, reassoc_of% hS', HomologicalComplex.homologyπ_naturality]
  simp only [← Category.assoc, ← Preadditive.add_comp]
  congr 1
  simp [← cancel_mono (T.X₁.iCycles j)]

/-- The formula `H(e) ≫ δ = δ ≫ H(a) + H(h)`, for a map `H` on homology induced by the defect. -/
theorem homologyMap_comp_δ_of_defect (hf : S.f.f j ≫ bj = a.f j ≫ T.f.f j)
    (hg : bi ≫ T.g.f i = S.g.f i ≫ e.f i)
    (hd : bi ≫ T.X₂.d i j = S.X₂.d i j ≫ bj + S.g.f i ≫ h ≫ T.f.f j) (k : ι)
    (hk : c.next j = k) (H : S.X₃.homology i ⟶ T.X₁.homology j)
    (hH : S.X₃.homologyπ i ≫ H = T.X₁.liftCycles (S.X₃.iCycles i ≫ h) k hk
      (hS.iCycles_comp_defect_comp_d hT a hf hd k) ≫ T.X₁.homologyπ j) :
    HomologicalComplex.homologyMap e i ≫ hT.δ i j hij =
      hS.δ i j hij ≫ HomologicalComplex.homologyMap a j + H := by
  rw [← cancel_epi (S.X₃.homologyπ i), Preadditive.comp_add, hH,
    hS.homologyπ_homologyMap_comp_δ_of_defect hT hij a e hf hg hd k hk]

end CategoryTheory.ShortComplex.ShortExact
