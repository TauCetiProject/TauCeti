/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Basic
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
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

-- The shift of i increases the filtration index and preserves total degree.
private lemma exactCouple_i_indices {x y : ℤ × ℤ} (h : x + (-1, 1) = y) :
    x.2 + 1 = y.2 ∧ x.1 + x.2 = y.1 + y.2 := by
  have hp : x.1 + -1 = y.1 := congrArg (fun z : ℤ × ℤ ↦ z.1) h
  have hq : x.2 + 1 = y.2 := congrArg (fun z : ℤ × ℤ ↦ z.2) h
  exact ⟨hq, by omega⟩

-- The shift of k decreases the filtration index and increases the total degree.
private lemma exactCouple_k_indices {x y : ℤ × ℤ} (h : x + (2, -1) = y) :
    x.2 = y.2 + 1 ∧ x.1 + x.2 + 1 = y.1 + y.2 := by
  have hp : x.1 + 2 = y.1 := congrArg (fun z : ℤ × ℤ ↦ z.1) h
  have hq : x.2 + -1 = y.2 := congrArg (fun z : ℤ × ℤ ↦ z.2) h
  exact ⟨by omega, by omega⟩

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
    obtain ⟨hq, hn⟩ := exactCouple_i_indices h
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
    obtain ⟨hq, hn⟩ := exactCouple_k_indices h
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
    have hq := (exactCouple_k_indices h₁).1.trans (exactCouple_i_indices h₂).1
    have hn := (exactCouple_i_indices h₂).2
    dsimp
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [← Category.assoc, X.δ_comp_eqToHom hq hn,
      Category.assoc, X.zero₁ _ _ _ (Subsingleton.elim _ _) _ _ _, comp_zero]
  exact_ij {x y z} h₁ h₂ := by
    have hyz : y = z := by simpa using h₂
    subst hyz
    obtain ⟨hq, hn⟩ := exactCouple_i_indices h₁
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
    obtain ⟨hq, hn⟩ := exactCouple_k_indices h₂
    refine ShortComplex.exact_of_iso
      (S₁ := X.sc₃ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑x.2))
        (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2)))
        (homOfLE bot_le) (Subsingleton.elim _ _) (x.1 + x.2) (z.1 + z.2) hn)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso (by dsimp [sc₃]; rw [hq])) ?_ ?_)
      (X.exact₃ _ _ _ _ _ _ _)
    · simp
    · simp
  exact_ki {x y z} h₁ h₂ := by
    obtain ⟨hy, hn⟩ := exactCouple_k_indices h₁
    obtain ⟨hz, hm⟩ := exactCouple_i_indices h₂
    have hq := hy.trans hz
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
@[reassoc (attr := simp)]
lemma exactCouple_i {x y : ℤ × ℤ} (h : x + (-1, 1) = y) :
    X.exactCouple.i h ≫ eqToHom (X.exactCouple_D y) =
      eqToHom (by
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
        rw [exactCouple_D, show x.1 + x.2 = y.1 + y.2 by omega]
        exact congrArg (fun q : ℤ ↦ (X.H (y.1 + y.2)).obj
          (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑q)))) h.2) ≫ (X.H (y.1 + y.2)).map
        (twoδ₂Toδ₁' (⊥ : EInt) ↑y.2 ↑(y.2 + 1) bot_le
          (coreE₂Cohomological.le₁₂ (0, y.2))) := by
  dsimp [exactCouple]
  simp

/-- The map from `D` to `E` is induced by the quotient arrow at the common bidegree. -/
@[reassoc (attr := simp)]
lemma exactCouple_j {x y : ℤ × ℤ} (h : x + 0 = y) :
    X.exactCouple.j h ≫ eqToHom (X.exactCouple_E y) =
      eqToHom (by
        obtain rfl : x = y := by simpa using h
        exact X.exactCouple_D x) ≫
        (X.H (y.1 + y.2)).map (twoδ₁Toδ₀' (⊥ : EInt) ↑y.2 ↑(y.2 + 1) bot_le
          (coreE₂Cohomological.le₁₂ (0, y.2))) := by
  obtain rfl : x = y := by simpa using h
  dsimp [exactCouple]
  -- Matching eqToHom_refl unfolds the D and E terms to the cohomology of
  -- ⊥ ≤ x.2 + 1 and x.2 ≤ x.2 + 1, respectively.
  erw [eqToHom_refl, id_comp, comp_id]

/-- The map from `E` to `D` is the connecting morphism of the triple starting at `⊥`. -/
@[reassoc (attr := simp)]
lemma exactCouple_k {x y : ℤ × ℤ} (h : x + (2, -1) = y) :
    X.exactCouple.k h ≫ eqToHom (X.exactCouple_D y) =
      eqToHom (X.exactCouple_E x) ≫
        X.δ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑x.2))
          (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2))) (x.1 + x.2) (y.1 + y.2)
            (by
              simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
              omega) ≫ eqToHom (by
                have hq : x.2 + -1 = y.2 := congrArg (fun z : ℤ × ℤ ↦ z.2) h
                rw [show x.2 = y.2 + 1 by omega]) := by
  dsimp [exactCouple]
  -- Matching the source cast with eqToHom_refl unfolds the E term to H(x.1 + x.2)
  -- of x.2 ≤ x.2 + 1.
  erw [eqToHom_refl, id_comp, comp_id]

/-- A morphism of spectral objects induces a morphism of their exact couples. -/
def exactCoupleMap {X Y : SpectralObject C EInt} (φ : X ⟶ Y) :
    X.exactCouple ⟶ Y.exactCouple where
  homD x := (φ.hom (x.1 + x.2)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑(x.2 + 1))))
  homE x := (φ.hom (x.1 + x.2)).app (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2))))
  comm_i {x y} h := by
    obtain ⟨hq, hn⟩ := exactCouple_i_indices h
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
    have hq := (exactCouple_k_indices h).1
    dsimp [exactCouple]
    have hcast := eqToHom_naturality (fun q : ℤ ↦
      (φ.hom (y.1 + y.2)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑q)))) hq
    rw [Category.assoc, ← hcast, ← Category.assoc, φ.comm_assoc, Category.assoc]

/-- On `D` the induced morphism is given by the spectral-object map on `⊥ ≤ x.2 + 1`. -/
@[reassoc (attr := simp)]
lemma exactCoupleMap_homD {X Y : SpectralObject C EInt} (φ : X ⟶ Y) (x : ℤ × ℤ) :
    (exactCoupleMap φ).homD x ≫ eqToHom (Y.exactCouple_D x) =
      eqToHom (X.exactCouple_D x) ≫
        (φ.hom (x.1 + x.2)).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ↑(x.2 + 1)))) := by
  dsimp [exactCoupleMap]
  -- Matching eqToHom_refl unfolds the D terms to H(x.1 + x.2) of ⊥ ≤ x.2 + 1.
  erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]

/-- On `E` the induced morphism is given by the spectral-object map on `x.2 ≤ x.2 + 1`. -/
@[reassoc (attr := simp)]
lemma exactCoupleMap_homE {X Y : SpectralObject C EInt} (φ : X ⟶ Y) (x : ℤ × ℤ) :
    (exactCoupleMap φ).homE x ≫ eqToHom (Y.exactCouple_E x) =
      eqToHom (X.exactCouple_E x) ≫
        (φ.hom (x.1 + x.2)).app (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2)))) := by
  dsimp [exactCoupleMap]
  -- Matching eqToHom_refl unfolds the E terms to H(x.1 + x.2) of x.2 ≤ x.2 + 1.
  erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]

/-- The induced exact-couple map preserves identities. -/
@[simp]
lemma exactCoupleMap_id (X : SpectralObject C EInt) :
    exactCoupleMap (𝟙 X) = 𝟙 X.exactCouple :=
  ExactCouple.hom_ext (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The induced exact-couple map preserves composition. -/
@[simp]
lemma exactCoupleMap_comp {X Y Z : SpectralObject C EInt} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    exactCoupleMap (φ ≫ ψ) = exactCoupleMap φ ≫ exactCoupleMap ψ :=
  ExactCouple.hom_ext (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Taking the exact couple of a spectral object is functorial. -/
@[expose, simps obj map]
def exactCoupleFunctor :
    SpectralObject C EInt ⥤ ExactCouple C ((-1, 1) : ℤ × ℤ) 0 (2, -1) where
  obj X := X.exactCouple
  map := exactCoupleMap
  map_id := exactCoupleMap_id
  map_comp := exactCoupleMap_comp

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

/-- On cohomology of the graded interval, the inverse comparison is the inverse of Mathlib's
first-page isomorphism. -/
@[reassoc (attr := simp)]
lemma spectralSequenceFirstPageXIsoExactCouple_inv (x : ℤ × ℤ) :
    eqToHom (X.exactCouple_E x).symm ≫ (X.spectralSequenceFirstPageXIsoExactCouple x).inv =
      (X.spectralSequenceFirstPageXIso coreE₂Cohomological x _ _ rfl rfl _ rfl).inv := by
  simp [spectralSequenceFirstPageXIsoExactCouple]

/-- The first-page comparison with the exact couple commutes with maps of spectral objects
in each bidegree. -/
@[reassoc]
lemma spectralSequencePageXMap_comp_spectralSequenceFirstPageXIsoExactCouple_hom
    {X Y : SpectralObject C EInt} (φ : X ⟶ Y) (x : ℤ × ℤ) :
    spectralSequencePageXMap coreE₂Cohomological φ 2 le_rfl x ≫
        (Y.spectralSequenceFirstPageXIsoExactCouple x).hom =
      (X.spectralSequenceFirstPageXIsoExactCouple x).hom ≫ (exactCoupleMap φ).homE x := by
  apply (cancel_mono (eqToHom (Y.exactCouple_E x))).1
  simp only [Category.assoc, exactCoupleMap_homE,
    spectralSequenceFirstPageXIsoExactCouple_hom_assoc,
    spectralSequenceFirstPageXIsoExactCouple_hom]
  exact spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom
    coreE₂Cohomological φ x _ _ rfl rfl _ rfl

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
  simpa only [eqToHom_refl, comp_id, id_comp] using
    X.δ_comp_H_map_twoδ₁Toδ₀' n m hn (bot_le : (⊥ : EInt) ≤ ↑q')
      (coreE₂Cohomological.le₁₂ (0, q')) (coreE₂Cohomological.le₁₂ (0, q' + 1))

/-- The exact-couple differential is the connecting morphism of
`y.2 ≤ x.2 ≤ x.2 + 1`, with its target identified using `x.2 = y.2 + 1`. -/
@[reassoc (attr := simp)]
lemma exactCouple_d {x y : ℤ × ℤ} (h : x + (2, -1) + 0 = y) :
    X.exactCouple.d h ≫ eqToHom (X.exactCouple_E y) =
      eqToHom (X.exactCouple_E x) ≫
        X.δ (homOfLE (by
          have hk : x + (2, -1) = y := by simpa only [add_zero] using h
          rw [(exactCouple_k_indices hk).1]
          exact coreE₂Cohomological.le₁₂ (0, y.2) : (y.2 : EInt) ≤ ↑x.2))
          (homOfLE (coreE₂Cohomological.le₁₂ (0, x.2))) (x.1 + x.2) (y.1 + y.2)
            (by
              have hk : x + (2, -1) = y := by simpa only [add_zero] using h
              exact (exactCouple_k_indices hk).2) ≫
          eqToHom (by
            have hk : x + (2, -1) = y := by simpa only [add_zero] using h
            exact congrArg ((X.H (y.1 + y.2)).obj) (ComposableArrows.ext₁ rfl
              (congrArg (fun q : ℤ ↦ (q : EInt)) (exactCouple_k_indices hk).1)
              (Subsingleton.elim _ _))) := by
  have hk : x + (2, -1) = y := by simpa only [add_zero] using h
  obtain ⟨hq, hn⟩ := exactCouple_k_indices hk
  rw [X.exactCouple.d_eq h hk (add_zero y)]
  simp only [Category.assoc, X.exactCouple_j (add_zero y)]
  rw [← Category.assoc (X.exactCouple.k hk), X.exactCouple_k hk]
  simp only [Category.assoc]
  have e : (X.H (y.1 + y.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, y.2)))) =
      (X.H (y.1 + y.2)).obj (mk₁ (homOfLE
        (by rw [hq]; exact coreE₂Cohomological.le₁₂ (0, y.2) : (y.2 : EInt) ≤ ↑x.2))) :=
    congrArg ((X.H (y.1 + y.2)).obj)
      (ComposableArrows.ext₁ rfl (congrArg (fun q : ℤ ↦ (q : EInt)) hq.symm)
        (Subsingleton.elim _ _))
  apply (cancel_mono (eqToHom e)).1
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [X.δ_comp_gradedProjection _ _ _ _ hq hn]

/-- Under the first-page identifications, Mathlib's page-2 differential is the composite
`k ≫ j` of the exact couple. -/
@[reassoc]
lemma spectralSequence_page_two_d_comp_spectralSequenceFirstPageXIsoExactCouple_hom
    {x y : ℤ × ℤ} (h : x + (2, -1) = y) :
    (X.E₂SpectralSequence.page 2).d x y ≫ (X.spectralSequenceFirstPageXIsoExactCouple y).hom =
      (X.spectralSequenceFirstPageXIsoExactCouple x).hom ≫
        X.exactCouple.d (by simpa only [add_zero] using h) := by
  obtain ⟨hq, hn⟩ := exactCouple_k_indices h
  have hj : coreE₂Cohomological.i₁ x = coreE₂Cohomological.i₂ y :=
    congrArg (fun q : ℤ ↦ (q : EInt)) hq
  have hpq : (ComplexShape.up' ((2, -1) : ℤ × ℤ)).Rel x y := h
  have e : (X.H (y.1 + y.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂ (0, y.2)))) =
      (X.H (y.1 + y.2)).obj (mk₁ (homOfLE (coreE₂Cohomological.le₁₂' y rfl hj))) :=
    congrArg ((X.H (y.1 + y.2)).obj) (ComposableArrows.ext₁ rfl hj.symm (Subsingleton.elim _ _))
  apply (cancel_mono (eqToHom (X.exactCouple_E y) ≫ eqToHom e)).1
  simp only [Category.assoc, spectralSequenceFirstPageXIsoExactCouple_hom_assoc,
    X.spectralSequenceFirstPageXIso_hom_comp_eqToHom coreE₂Cohomological y _ _ rfl hj _ rfl]
  rw [X.spectralSequence_first_page_d_eq coreE₂Cohomological x y hpq
    (y.2 : EInt) (x.2 : EInt) ((x.2 + 1 : ℤ) : EInt) rfl rfl rfl (x.1 + x.2)
    (y.1 + y.2) rfl hn]
  simp only [Category.assoc, coreE₂Cohomological_i₁, coreE₂Cohomological_deg,
    Iso.inv_hom_id, comp_id]
  rw [X.exactCouple_d_assoc]
  simp only [spectralSequenceFirstPageXIsoExactCouple_hom_assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  -- The source interval of the connecting morphism is x.2 ≤ x.2 + 1 in total degree x.1 + x.2.
  simp only [coreE₂Cohomological_i₁, coreE₂Cohomological_i₂, coreE₂Cohomological_deg]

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

/-- The components of the inverse page comparison are the inverse first-page identifications. -/
@[simp]
lemma spectralSequencePageTwoIsoExactCouplePageOne_inv_f (x : ℤ × ℤ) :
    X.spectralSequencePageTwoIsoExactCouplePageOne.inv.f x =
      (X.spectralSequenceFirstPageXIsoExactCouple x).inv :=
  (rfl)

/-- The comparison of Mathlib's page 2 with the first page of the exact couple commutes with
maps of spectral objects. -/
@[reassoc]
lemma spectralSequencePageMap_comp_spectralSequencePageTwoIsoExactCouplePageOne_hom
    {X Y : SpectralObject C EInt} (φ : X ⟶ Y) :
    spectralSequencePageMap coreE₂Cohomological φ 2 le_rfl ≫
        Y.spectralSequencePageTwoIsoExactCouplePageOne.hom =
      X.spectralSequencePageTwoIsoExactCouplePageOne.hom ≫
        (ExactCouple.spectralSequenceMap (exactCoupleMap φ)).hom 1 := by
  ext x
  simpa only [HomologicalComplex.comp_f, spectralSequencePageMap_f,
    spectralSequencePageTwoIsoExactCouplePageOne_hom_f, ExactCouple.spectralSequence_page_one_X,
    ExactCouple.spectralSequenceMap_hom_one_f] using
    spectralSequencePageXMap_comp_spectralSequenceFirstPageXIsoExactCouple_hom φ x

end CategoryTheory.Abelian.SpectralObject
