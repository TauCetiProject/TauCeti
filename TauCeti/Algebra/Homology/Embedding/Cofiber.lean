/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Extension by zero of a homotopy cofiber

For an embedding into integer cochain degrees whose image is closed under predecessors,
extension by zero takes homotopy cofibers to mapping cones. The comparison extends the right
inclusion and its canonical null-homotopy
`HomologicalComplex.homotopyCofiber.inrCompHomotopy`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.homotopyCofiber

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  {ι : Type*} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (φ : F ⟶ G)
  (e : c.Embedding (ComplexShape.up ℤ)) [e.IsTruncLE]
  [HasHomotopyCofiber φ] [HasHomotopyCofiber (extendMap φ e)]

/-- The comparison from the cofiber of the extended morphism to the extended cofiber. -/
private def toExtend :
    homotopyCofiber (extendMap φ e) ⟶ (homotopyCofiber φ).extend e := by
  have hc (j : ι) : ∃ i, c.Rel i j := by
    have h : (ComplexShape.up ℤ).Rel (e.f j - 1) (e.f j) := sub_add_cancel _ _
    obtain ⟨i, hi⟩ := e.mem_prev h
    exact ⟨i, (e.rel_iff i j).1 (hi.symm ▸ h)⟩
  exact desc _ (extendMap (inr φ) e)
    ((Homotopy.ofEq (extendMap_comp _ _ _).symm).trans
      (((inrCompHomotopy φ hc).extend e).trans (Homotopy.ofEq (extendMap_zero F _ e))))

@[reassoc]
private lemma inrX_toExtend_f (j : ι) :
    inrX (extendMap φ e) (e.f j) ≫ (toExtend φ e).f (e.f j) =
      (G.extendXIso e rfl).hom ≫ inrX φ j ≫ ((homotopyCofiber φ).extendXIso e rfl).inv := by
  rw [toExtend, inrX_desc_f, extendMap_f _ _ rfl, inr_f]

@[reassoc]
private lemma inlX_toExtend_f {i j : ι} (h : c.Rel i j) :
    inlX (extendMap φ e) (e.f j) (e.f i) (e.rel h) ≫ (toExtend φ e).f (e.f i) =
      (F.extendXIso e rfl).hom ≫ inlX φ j i h ≫ ((homotopyCofiber φ).extendXIso e rfl).inv := by
  simp [toExtend, Homotopy.extend_hom_eq _ e rfl rfl, inrCompHomotopy_hom _ _ _ _ h]

private lemma isIso_toExtend_at_image (i : ι) :
    IsIso ((toExtend φ e).f (e.f i)) := by
  let a := extendMap φ e
  let s := (homotopyCofiber φ).extendXIso e (i := i) rfl
  by_cases hi : c.Rel i (c.next i)
  · let j := c.next i
    let := HasHomotopyCofiber.hasBinaryBiproduct φ i j hi
    let := HasHomotopyCofiber.hasBinaryBiproduct a (e.f i) (e.f j) (e.rel hi)
    let z := XIsoBiprod a (e.f i) (e.f j) (e.rel hi) ≪≫
      biprod.mapIso (F.extendXIso e (i := j) rfl) (G.extendXIso e (i := i) rfl) ≪≫
      (XIsoBiprod φ i j hi).symm ≪≫ s.symm
    suffices (toExtend φ e).f (e.f i) = z.hom by rw [this]; infer_instance
    apply ext_from_X a (e.f j) (e.f i) (e.rel hi)
    · simpa [z, s] using inlX_toExtend_f φ e hi
    · simpa [z, s] using inrX_toExtend_f φ e i
  · let j' := e.f i + 1
    have h' : (ComplexShape.up ℤ).Rel (e.f i) j' := rfl
    have hzero : IsZero ((F.extend e).X j') := F.isZero_extend_X e j' fun j h ↦ by
      have hj : c.Rel i j := (e.rel_iff i j).1 (h ▸ h')
      exact hi ((c.next_eq' hj).symm ▸ hj)
    let := HasHomotopyCofiber.hasBinaryBiproduct a (e.f i) j' h'
    let b : (G.extend e).X (e.f i) ≅ (homotopyCofiber a).X (e.f i) :=
      isoZeroBiprod hzero ≪≫ (XIsoBiprod a (e.f i) j' h').symm
    have hb : b.hom = inrX (extendMap φ e) (e.f i) := by simp [b, a]
    let r : G.X i ≅ (homotopyCofiber φ).X i :=
      ⟨inrX φ i, sndX φ i, inrX_sndX φ i, sndX_inrX φ i hi⟩
    let z := b.symm ≪≫ G.extendXIso e (i := i) rfl ≪≫ r ≪≫ s.symm
    suffices (toExtend φ e).f (e.f i) = z.hom by rw [this]; infer_instance
    apply ext_from_X a j' (e.f i) h'
    · exact hzero.eq_of_src _ _
    · simpa only [z, s, a, r, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hb,
        Iso.hom_inv_id_assoc] using inrX_toExtend_f φ e i

/-- Extension by zero along a predecessor-closed embedding into integer cochain degrees
commutes with homotopy cofibers. -/
def extendIso :
    homotopyCofiber (extendMap φ e) ≅ (homotopyCofiber φ).extend e := by
  have (i' : ℤ) : IsIso ((toExtend φ e).f i') := by
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi
      exact isIso_toExtend_at_image φ e i
    · have hG := G.isZero_extend_X e i' (by simpa using hi)
      refine IsZero.isIso (isZero_X (extendMap φ e) i' hG ?_)
        ((homotopyCofiber φ).isZero_extend_X e i' (by simpa using hi)) _
      intro j' hj'
      exact F.isZero_extend_X e j' fun j h ↦ hi (e.mem_prev (h ▸ hj'))
  exact @asIso _ _ _ _ (toExtend φ e) (Hom.isIso_of_components _)

/-- The comparison identifies the right inclusion with the extension of the right inclusion. -/
@[reassoc (attr := simp)]
lemma inr_extendIso_hom :
    inr (extendMap φ e) ≫ (extendIso φ e).hom = extendMap (inr φ) e :=
  inr_desc _ _ _

/-- At degrees related in the source shape, the cofiber comparison carries the left
summand inclusion to the original left summand inclusion under the extension isomorphisms. -/
@[reassoc (attr := simp)]
lemma inlX_extendIso_hom_f {i j : ι} (h : c.Rel i j) :
    inlX (extendMap φ e) (e.f j) (e.f i) (e.rel h) ≫ (extendIso φ e).hom.f (e.f i) =
      (F.extendXIso e rfl).hom ≫ inlX φ j i h ≫ ((homotopyCofiber φ).extendXIso e rfl).inv :=
  inlX_toExtend_f φ e h

end HomologicalComplex.homotopyCofiber
