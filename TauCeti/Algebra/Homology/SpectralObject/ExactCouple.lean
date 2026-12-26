/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Hom

/-!
# The exact couple of a spectral object

The long exact sequences for the triples `⊥ ≤ q ≤ q + 1` of an `EInt`-indexed spectral object
assemble into an exact couple. In the native bidegrees of Mathlib's cohomological spectral
sequence, its terms are `D(p,q) = H^(p+q)(⊥ ≤ q+1)` and `E(p,q) = H^(p+q)(q ≤ q+1)`.
The connecting map has degree `(2,-1)`. The construction is functorial in the spectral object,
and the first page of the exact couple is canonically isomorphic to page 2 of Mathlib's
cohomological spectral sequence.

## References

* The Stacks Project, *Homological Algebra*, §§21 and 23 (tags 011Q and 012B).
-/

public noncomputable section

namespace CategoryTheory.Abelian.SpectralObject

open Category ComposableArrows Limits TauCeti

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

-- Transport the connecting morphism to the common filtration index and target degree used by i.
private theorem δ_comp_eqToHom {q q' n m m' : ℤ} (hq : q = q') (hm : m = m')
    (hn : n + 1 = m) :
    X.δ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑q))
      (homOfLE (coreE₂Cohomological.le₁₂ (0, q))) n m hn ≫
      eqToHom (by rw [hq, hm]) =
    eqToHom (by rw [hq]) ≫
      X.δ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑q'))
        (homOfLE (coreE₂Cohomological.le₁₂ (0, q'))) n m' (hn.trans hm) := by
  subst hq
  subst hm
  simp

/-- The bigraded exact couple of an `EInt`-indexed spectral object in native bidegrees. -/
def exactCouple : ExactCouple C ((-1, 1) : ℤ × ℤ) 0 (2, -1) where
  D pq := (X.H (pq.1 + pq.2)).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑(pq.2 + 1))))
  E pq := (X.H (pq.1 + pq.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, pq.2))))
  i {x y} h := by
    have hq : x.2 + 1 = y.2 := congrArg (fun z : ℤ × ℤ ↦ z.2) h
    have hn : x.1 + x.2 = y.1 + y.2 := by
      have hp : x.1 + -1 = y.1 := congrArg (fun z : ℤ × ℤ ↦ z.1) h
      omega
    exact eqToHom (by rw [hn, hq]) ≫ (X.H (y.1 + y.2)).map
      (twoδ₂Toδ₁' (⊥ : EInt) ↑y.2 ↑(y.2 + 1) bot_le
        (coreE₂Cohomological.le₁₂ (0, y.2)))
  j {x y} h := by
    have hxy : x = y := by simpa using h
    subst hxy
    exact (X.H (x.1 + x.2)).map
      (twoδ₁Toδ₀' (⊥ : EInt) ↑x.2 ↑(x.2 + 1) bot_le
        (coreE₂Cohomological.le₁₂ (0, x.2)))
  k {x y} h := by
    have hq : x.2 = y.2 + 1 := by
      have hq' : x.2 + -1 = y.2 := congrArg (fun z : ℤ × ℤ ↦ z.2) h
      omega
    have hn : x.1 + x.2 + 1 = y.1 + y.2 := by
      have hp : x.1 + 2 = y.1 := congrArg (fun z : ℤ × ℤ ↦ z.1) h
      omega
    exact X.δ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑x.2))
      (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2))) _ _ hn ≫ eqToHom (by rw [← hq])
  i_comp_j {x y z} h₁ h₂ := by
    have hyz : y = z := by simpa using h₂
    subst hyz
    dsimp
    rw [Category.assoc, X.zero₂ _ _ _ (Subsingleton.elim _ _) _, comp_zero]
  j_comp_k {x y z} h₁ h₂ := by
    have hxy : x = y := by simpa using h₁
    subst hxy
    dsimp
    rw [← Category.assoc, X.zero₃ _ _ _ (Subsingleton.elim _ _) _ _ _, zero_comp]
  k_comp_i {x y z} h₁ h₂ := by
    have hq : x.2 = z.2 := by
      have hy : x.2 + -1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h₁
      have hz : y.2 + 1 = z.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h₂
      omega
    have hn : y.1 + y.2 = z.1 + z.2 := by
      have hp : y.1 + -1 = z.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h₂
      have hz : y.2 + 1 = z.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h₂
      omega
    dsimp
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [← Category.assoc, X.δ_comp_eqToHom hq hn,
      Category.assoc, X.zero₁ _ _ _ (Subsingleton.elim _ _) _ _ _, comp_zero]
  exact_ij {x y z} h₁ h₂ := by
    have hyz : y = z := by simpa using h₂
    subst hyz
    have hq : x.2 + 1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h₁
    have hp : x.1 + -1 = y.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h₁
    have hn : x.1 + x.2 = y.1 + y.2 := by omega
    dsimp
    refine ShortComplex.exact_of_iso
      (S₁ := X.sc₂ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑y.2))
        (homOfLE (coreE₂Cohomological.le₁₂ (0, y.2)))
        (homOfLE bot_le) (Subsingleton.elim _ _) (y.1 + y.2))
      (ShortComplex.isoMk (eqToIso (by dsimp [sc₂]; rw [hn, hq])).symm
        (Iso.refl _) (Iso.refl _) ?_ ?_)
      (X.exact₂ _ _ _ _ _)
    · simp [eqToHom_trans_assoc]
    · simp
  exact_jk {x y z} h₁ h₂ := by
    have hxy : x = y := by simpa using h₁
    subst hxy
    dsimp
    have hn : x.1 + x.2 + 1 = z.1 + z.2 := by
      have hp : x.1 + 2 = z.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h₂
      have hq : x.2 + -1 = z.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h₂
      omega
    have hq : x.2 = z.2 + 1 := by
      have h := congrArg (fun w : ℤ × ℤ ↦ w.2) h₂
      dsimp at h
      omega
    refine ShortComplex.exact_of_iso
      (S₁ := X.sc₃ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑x.2))
        (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2)))
        (homOfLE bot_le) (Subsingleton.elim _ _) (x.1 + x.2) (z.1 + z.2) hn)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso (by dsimp [sc₃]; rw [hq])) ?_ ?_)
      (X.exact₃ _ _ _ _ _ _ _)
    · simp
    · simp
  exact_ki {x y z} h₁ h₂ := by
    have hy : x.2 + -1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h₁
    have hz : y.2 + 1 = z.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h₂
    have hp : x.1 + 2 = y.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h₁
    have hp' : y.1 + -1 = z.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h₂
    have hq : x.2 = z.2 := by omega
    have hm : y.1 + y.2 = z.1 + z.2 := by omega
    have hn : x.1 + x.2 + 1 = y.1 + y.2 := by omega
    dsimp
    refine ShortComplex.exact_of_iso
      (S₁ := X.sc₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑z.2))
        (homOfLE (coreE₂Cohomological.le₁₂ (0, z.2)))
        (homOfLE bot_le) (Subsingleton.elim _ _) (x.1 + x.2) (z.1 + z.2) (hn.trans hm))
      (ShortComplex.isoMk (eqToIso (by dsimp [sc₁]; rw [hq])).symm
        (eqToIso (by dsimp [sc₁]; rw [hm, hz])).symm
        (Iso.refl _) ?_ ?_) (X.exact₁ _ _ _ _ _ _ _)
    · have hD : (X.H (y.1 + y.2)).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑(y.2 + 1)))) =
          (X.H (z.1 + z.2)).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑z.2))) := by
        rw [hm, hz]
      apply (cancel_mono (eqToHom hD)).1
      simp only [sc₁_f, Iso.symm_hom, eqToIso.inv, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
      have hE : (X.H (x.1 + x.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, z.2)))) =
          (X.H (x.1 + x.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2)))) := by
        exact congrArg (fun q ↦
          (X.H (x.1 + x.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, q))))) hq.symm
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using
        congrArg (fun f ↦ eqToHom hE ≫ f) (X.δ_comp_eqToHom hq hm hn)
    · simp [eqToHom_trans_assoc]

/-- The `D`-term at `(p,q)` is the cohomology of the interval from bottom to `q+1`. -/
@[simp]
lemma exactCouple_D (x : ℤ × ℤ) :
    X.exactCouple.D x =
      (X.H (x.1 + x.2)).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑(x.2 + 1)))) :=
  (rfl)

/-- The `E`-term at `(p,q)` is the cohomology of the interval from `q` to `q+1`. -/
@[simp]
lemma exactCouple_E (x : ℤ × ℤ) :
    X.exactCouple.E x =
      (X.H (x.1 + x.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2)))) :=
  (rfl)

/-- The transition of the exact couple is induced by extending the upper endpoint of
`⊥ ≤ x.2 + 1`. -/
@[reassoc]
lemma exactCouple_i {x y : ℤ × ℤ} (h : x + (-1, 1) = y) :
    X.exactCouple.i h ≫ eqToHom (X.exactCouple_D y) =
      eqToHom (by
        have hq : x.2 + 1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h
        have hp : x.1 + -1 = y.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h
        have hn : x.1 + x.2 = y.1 + y.2 := by omega
        rw [exactCouple_D, hn]
        exact congrArg (fun q : ℤ ↦ (X.H (y.1 + y.2)).obj
          (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑q)))) hq) ≫ (X.H (y.1 + y.2)).map
        (twoδ₂Toδ₁' (⊥ : EInt) ↑y.2 ↑(y.2 + 1) bot_le
          (coreE₂Cohomological.le₁₂ (0, y.2))) := by
  dsimp [exactCouple]
  simp

/-- At a fixed bidegree, the map from `D` to `E` is induced by the quotient arrow. -/
@[reassoc]
lemma exactCouple_j (x : ℤ × ℤ) :
    X.exactCouple.j (add_zero x) ≫ eqToHom (X.exactCouple_E x) =
      eqToHom (X.exactCouple_D x) ≫
        (X.H (x.1 + x.2)).map (twoδ₁Toδ₀' (⊥ : EInt) ↑x.2 ↑(x.2 + 1) bot_le
          (coreE₂Cohomological.le₁₂ (0, x.2))) := by
  dsimp [exactCouple]
  erw [eqToHom_refl, id_comp, comp_id]

/-- The map from `E` to `D` is the connecting morphism of the triple starting at `⊥`. -/
@[reassoc]
lemma exactCouple_k {x y : ℤ × ℤ} (h : x + (2, -1) = y) :
    X.exactCouple.k h ≫ eqToHom (X.exactCouple_D y) =
      eqToHom (X.exactCouple_E x) ≫
        X.δ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑x.2))
          (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2))) (x.1 + x.2) (y.1 + y.2) (by
            have hp : x.1 + 2 = y.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h
            have hq : x.2 + -1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h
            omega) ≫ eqToHom (by
              have hs : x.2 + -1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h
              have hq : x.2 = y.2 + 1 := by omega
              rw [hq]) := by
  dsimp [exactCouple]
  erw [eqToHom_refl, id_comp, comp_id]

/-- Taking the exact couple of a spectral object is functorial. -/
def exactCoupleFunctor :
    SpectralObject C EInt ⥤ ExactCouple C ((-1, 1) : ℤ × ℤ) 0 (2, -1) where
  obj X := X.exactCouple
  map {X Y} φ :=
    { homD x := (φ.hom (x.1 + x.2)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑(x.2 + 1))))
      homE x := (φ.hom (x.1 + x.2)).app (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2))))
      comm_i {x y} h := by
        have hq : x.2 + 1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h
        have hp : x.1 + -1 = y.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h
        have hn : x.1 + x.2 = y.1 + y.2 := by omega
        dsimp [exactCouple]
        have e : (x.1 + x.2, x.2 + 1) = (y.1 + y.2, y.2) := Prod.ext hn hq
        have hcast := eqToHom_naturality (fun t : ℤ × ℤ ↦
          (φ.hom t.1).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑t.2)))) e
        simp only [Category.assoc]
        rw [← Category.assoc, hcast, Category.assoc, ← (φ.hom _).naturality]
      comm_j {x y} h := by
        have hxy : x = y := by simpa using h
        subst hxy
        dsimp [exactCouple]
        exact ((φ.hom _).naturality _).symm
      comm_k {x y} h := by
        have hq' : x.2 + -1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h
        have hq : x.2 = y.2 + 1 := by omega
        dsimp [exactCouple]
        have hcast := eqToHom_naturality (fun q : ℤ ↦
          (φ.hom (y.1 + y.2)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑q)))) hq
        rw [Category.assoc, ← hcast, ← Category.assoc, φ.comm_assoc, Category.assoc] }
  map_id _ := ExactCouple.hom_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  map_comp _ _ := ExactCouple.hom_ext (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The object part of the exact-couple functor. -/
@[simp]
lemma exactCoupleFunctor_obj (X : SpectralObject C EInt) :
    (exactCoupleFunctor (C := C)).obj X = X.exactCouple :=
  (rfl)

/-- On `D` the functor is given by the spectral-object map on `⊥ ≤ x.2 + 1`. -/
@[reassoc]
lemma exactCoupleFunctor_map_homD {X Y : SpectralObject C EInt} (φ : X ⟶ Y) (x : ℤ × ℤ) :
    (exactCoupleFunctor.map φ).homD x ≫
      eqToHom ((congrArg (·.D x) (exactCoupleFunctor_obj Y)).trans (Y.exactCouple_D x)) =
      eqToHom ((congrArg (·.D x) (exactCoupleFunctor_obj X)).trans (X.exactCouple_D x)) ≫
        (φ.hom (x.1 + x.2)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑(x.2 + 1)))) := by
  dsimp [exactCoupleFunctor]
  erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]

/-- On `E` the functor is given by the spectral-object map on `x.2 ≤ x.2 + 1`. -/
@[reassoc]
lemma exactCoupleFunctor_map_homE {X Y : SpectralObject C EInt} (φ : X ⟶ Y) (x : ℤ × ℤ) :
    (exactCoupleFunctor.map φ).homE x ≫
      eqToHom ((congrArg (·.E x) (exactCoupleFunctor_obj Y)).trans (Y.exactCouple_E x)) =
      eqToHom ((congrArg (·.E x) (exactCoupleFunctor_obj X)).trans (X.exactCouple_E x)) ≫
        (φ.hom (x.1 + x.2)).app (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2)))) := by
  dsimp [exactCoupleFunctor]
  erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]

/-- Mathlib's first page (page 2) identifies with the `E`-terms of the exact couple. -/
def spectralSequenceFirstPageXIsoExactCouple (x : ℤ × ℤ) :
    (X.E₂SpectralSequence.page 2).X x ≅ X.exactCouple.E x :=
  X.spectralSequenceFirstPageXIso coreE₂Cohomological x _ _ rfl rfl _ rfl ≪≫
    eqToIso (X.exactCouple_E x).symm

/-- After identifying the exact couple's `E`-term with cohomology of the graded interval, the
comparison is Mathlib's first-page isomorphism. -/
@[reassoc (attr := simp)]
lemma spectralSequenceFirstPageXIsoExactCouple_hom (x : ℤ × ℤ) :
    (X.spectralSequenceFirstPageXIsoExactCouple x).hom ≫ eqToHom (X.exactCouple_E x) =
      (X.spectralSequenceFirstPageXIso coreE₂Cohomological x _ _ rfl rfl _ rfl).hom := by
  simp [spectralSequenceFirstPageXIsoExactCouple]

-- This is the naturality square for the connecting morphisms of the triples
-- `⊥ ≤ q ≤ q+1` and `q' ≤ q ≤ q+1`, with the endpoint of `q' ≤ q` written as `q'+1`.
private lemma δ_comp_gradedProjection (q q' n m : ℤ) (hq : q = q' + 1) (hn : n + 1 = m) :
    X.δ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑q))
      (homOfLE (coreE₂Cohomological.le₁₂ (0, q))) n m hn ≫
        eqToHom (by rw [hq]) ≫ (X.H m).map
          (twoδ₁Toδ₀' (⊥ : EInt) ↑q' ↑(q' + 1) bot_le
            (coreE₂Cohomological.le₁₂ (0, q'))) ≫ eqToHom (by subst hq; rfl) =
      X.δ (homOfLE (by rw [hq]; exact coreE₂Cohomological.le₁₂ (0, q') :
        (q' : EInt) ≤ ↑q)) (homOfLE (coreE₂Cohomological.le₁₂ (0, q))) n m hn := by
  subst hq
  simpa only [eqToHom_refl, comp_id, id_comp, Functor.map_id] using
    (X.δ_naturality (homOfLE bot_le) (homOfLE (coreE₂Cohomological.le₁₂ (0, q' + 1)))
      (homOfLE (coreE₂Cohomological.le₁₂ (0, q'))) _
      (twoδ₁Toδ₀' (⊥ : EInt) ↑q' ↑(q' + 1) bot_le
        (coreE₂Cohomological.le₁₂ (0, q')))
      (𝟙 _) n m (Subsingleton.elim _ _) hn).symm

-- The first-page isomorphism with an upper endpoint written by an equal expression.
private lemma firstPageIso_hom_eqToHom (y : ℤ × ℤ) (j : EInt)
    (hj : j = coreE₂Cohomological.i₂ y) :
    (X.spectralSequenceFirstPageXIso coreE₂Cohomological y _ _ rfl rfl _ rfl).hom ≫
      eqToHom (by subst hj; rfl) =
      (X.spectralSequenceFirstPageXIso coreE₂Cohomological y _ j rfl hj _ rfl).hom := by
  subst hj
  simp

/-- Under the first-page identifications, Mathlib's page-2 differential is the composite
`k ≫ j` of the exact couple. -/
@[reassoc]
lemma spectralSequence_page_two_d_comp_spectralSequenceFirstPageXIsoExactCouple_hom
    {x y : ℤ × ℤ} (h : x + (2, -1) = y) :
    (X.E₂SpectralSequence.page 2).d x y ≫ (X.spectralSequenceFirstPageXIsoExactCouple y).hom =
      (X.spectralSequenceFirstPageXIsoExactCouple x).hom ≫
        X.exactCouple.d (by simpa only [add_zero] using h) := by
  have hp : x.1 + 2 = y.1 := congrArg (fun w : ℤ × ℤ ↦ w.1) h
  have hq' : x.2 + -1 = y.2 := congrArg (fun w : ℤ × ℤ ↦ w.2) h
  have hq : x.2 = y.2 + 1 := by omega
  have hn : x.1 + x.2 + 1 = y.1 + y.2 := by omega
  have hj : coreE₂Cohomological.i₁ x = coreE₂Cohomological.i₂ y :=
    congrArg (fun q : ℤ ↦ (q : EInt)) hq
  have hpq : (ComplexShape.up' ((2, -1) : ℤ × ℤ)).Rel x y := h
  have e : (X.H (y.1 + y.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, y.2)))) =
      (X.H (y.1 + y.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂' y rfl hj))) :=
    congrArg ((X.H (y.1 + y.2)).obj) (ComposableArrows.ext₁ rfl hj.symm (Subsingleton.elim _ _))
  apply (cancel_mono (eqToHom (X.exactCouple_E y) ≫ eqToHom e)).1
  simp only [Category.assoc, spectralSequenceFirstPageXIsoExactCouple_hom_assoc,
    X.firstPageIso_hom_eqToHom y _ hj]
  rw [X.spectralSequence_first_page_d_eq coreE₂Cohomological x y hpq _ _ _ rfl rfl rfl _
    (coreE₂Cohomological.deg y) rfl hn]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, comp_id]
  rw [X.exactCouple.d_eq _ h (add_zero y)]
  simp only [Category.assoc, exactCouple_j_assoc]
  rw [← Category.assoc (X.exactCouple.k h), X.exactCouple_k h]
  simp only [Category.assoc, spectralSequenceFirstPageXIsoExactCouple_hom_assoc]
  rw [X.δ_comp_gradedProjection _ _ _ _ hq hn]
  rfl

/-- The first page of the exact couple is canonically isomorphic as a complex to page 2
of the spectral object's cohomological spectral sequence. -/
def spectralSequencePageTwoIsoExactCouplePageOne :
    X.E₂SpectralSequence.page 2 ≅ X.exactCouple.spectralSequence.page 1 :=
  HomologicalComplex.Hom.isoOfComponents (X.spectralSequenceFirstPageXIsoExactCouple ·)
    (fun x y h ↦ by
      have hxy : x + ((2, -1) : ℤ × ℤ) = y := h
      rw [X.exactCouple.spectralSequence_page_one_d (by simpa only [add_zero] using hxy)]
      symm
      exact X.spectralSequence_page_two_d_comp_spectralSequenceFirstPageXIsoExactCouple_hom hxy)

/-- The components of the page comparison are the first-page identifications. -/
@[simp]
lemma spectralSequencePageTwoIsoExactCouplePageOne_hom_f (x : ℤ × ℤ) :
    X.spectralSequencePageTwoIsoExactCouplePageOne.hom.f x =
      (X.spectralSequenceFirstPageXIsoExactCouple x).hom :=
  (rfl)

end CategoryTheory.Abelian.SpectralObject
