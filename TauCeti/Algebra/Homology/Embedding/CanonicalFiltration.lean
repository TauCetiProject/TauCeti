/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Graded pieces of the canonical filtration

The canonical truncations of a cochain complex form an increasing filtration. At degree
`n`, its successive quotient has the cycles in degree `n` and the boundaries in degree
`n - 1`, with the inclusion as differential. Sending a cycle to its class gives a natural
quasi-isomorphism to the single complex with value `Hⁿ` in degree `n`. This is the
comparison used to compute the terms of the conjugate spectral sequence.

* `CochainComplex.truncLETransition` is the inclusion of truncations, dual to
  `CochainComplex.truncGETransition`.
* `CochainComplex.truncLEToSingle` sends cycles in the top degree to their cohomology classes.
* `CochainComplex.truncLEGradedToSingle` is the induced quasi-isomorphism on the quotient.

## References

* P. Deligne, *Théorie de Hodge II*, (1.4.6).
* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, (2.2.2.1).
-/

public section

open CategoryTheory Limits

namespace CochainComplex

noncomputable section

section Transition

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : CochainComplex C ℤ) [∀ i, K.HasHomology i]

instance (a : ℤ) : Mono (K.ιTruncLE a) :=
  inferInstanceAs (Mono (HomologicalComplex.ιTruncLE K (ComplexShape.embeddingUpIntLE a)))

/-- The inclusion of canonical truncations for two ordered upper bounds. -/
def truncLETransition (a b : ℤ) (hab : a ≤ b) : K.truncLE a ⟶ K.truncLE b :=
  have : (K.truncLE a).IsStrictlyLE b := (K.truncLE a).isStrictlyLE_of_le a b hab
  inv ((K.truncLE a).ιTruncLE b) ≫ truncLEMap (K.ιTruncLE a) b

/-- The transition is characterized by compatibility with the inclusions into `K`. -/
@[reassoc (attr := simp)]
lemma truncLETransition_ιTruncLE (a b : ℤ) (hab : a ≤ b) :
    K.truncLETransition a b hab ≫ K.ιTruncLE b = K.ιTruncLE a := by
  have : (K.truncLE a).IsStrictlyLE b := (K.truncLE a).isStrictlyLE_of_le a b hab
  rw [truncLETransition, Category.assoc, ιTruncLE_naturality, IsIso.inv_hom_id_assoc]

instance (a b : ℤ) (hab : a ≤ b) : Mono (K.truncLETransition a b hab) :=
  mono_of_mono_fac (K.truncLETransition_ιTruncLE a b hab)

/-- The transition at equal bounds is the identity. -/
@[simp]
lemma truncLETransition_self (a : ℤ) : K.truncLETransition a a le_rfl = 𝟙 _ := by
  simp [← cancel_mono (K.ιTruncLE a)]

/-- Successive inclusions of truncations compose to the direct inclusion. -/
@[reassoc (attr := simp)]
lemma truncLETransition_comp (a b d : ℤ) (hab : a ≤ b) (hbd : b ≤ d) :
    K.truncLETransition a b hab ≫ K.truncLETransition b d hbd =
      K.truncLETransition a d (hab.trans hbd) := by
  simp [← cancel_mono (K.ιTruncLE d)]

/-- Every cochain map preserves the canonical filtration. -/
@[reassoc]
lemma truncLETransition_naturality {L : CochainComplex C ℤ} [∀ i, L.HasHomology i]
    (f : K ⟶ L) (a b : ℤ) (hab : a ≤ b) :
    K.truncLETransition a b hab ≫ truncLEMap f b =
      truncLEMap f a ≫ L.truncLETransition a b hab := by
  simp [← cancel_mono (L.ιTruncLE b)]

/-- Truncating the inclusion `τ≤b K ⟶ K` at an earlier degree gives an isomorphism.
Thus the earlier stage can also be formed inside the later stage. -/
lemma isIso_truncLEMap_ιTruncLE (a b : ℤ) (hab : a ≤ b) :
    IsIso (truncLEMap (K.ιTruncLE b) a) := by
  let g := inv ((K.truncLE a).ιTruncLE a) ≫ truncLEMap (K.truncLETransition a b hab) a
  have hg : g ≫ (K.truncLE b).ιTruncLE a = K.truncLETransition a b hab := by
    simp [g]
  refine ⟨g, ?_, ?_⟩
  · rw [← cancel_mono ((K.truncLE b).ιTruncLE a), ← cancel_mono (K.ιTruncLE b)]
    simp [hg]
  · simp [← cancel_mono (K.ιTruncLE a), ← Category.assoc g, hg]

end Transition

section Projection

open HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : CochainComplex C ℤ) [∀ i, K.HasHomology i]

/-- Projection from the upper truncation to the single complex of its top cohomology. -/
def truncLEToSingle (n : ℤ) : K.truncLE n ⟶ (single C (.up ℤ) n).obj (K.homology n) :=
  mkHomToSingle (inv ((K.truncLE n).iCycles n) ≫ (K.truncLE n).homologyπ n ≫
    homologyMap (K.ιTruncLE n) n) fun i _ ↦ by
      rw [← (K.truncLE n).toCycles_i i n, Category.assoc, IsIso.hom_inv_id_assoc,
        toCycles_comp_homologyπ_assoc, zero_comp]

/-- In the top degree the projection sends a cycle to its class in the original complex. -/
@[reassoc (attr := simp)]
lemma iCycles_truncLEToSingle_f (n : ℤ) :
    (K.truncLE n).iCycles n ≫ (K.truncLEToSingle n).f n =
      (K.truncLE n).homologyπ n ≫ homologyMap (K.ιTruncLE n) n ≫
        (singleObjXSelf _ n _).inv := by
  simp only [truncLEToSingle, mkHomToSingle_f, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The top cohomology map of the projection agrees with that of the inclusion. -/
@[reassoc (attr := simp)]
lemma homologyMap_truncLEToSingle_singleObjHomologySelfIso_hom (n : ℤ) :
    homologyMap (K.truncLEToSingle n) n ≫ (singleObjHomologySelfIso _ n _).hom =
      homologyMap (K.ιTruncLE n) n := by
  rw [← cancel_epi ((K.truncLE n).homologyπ n), homologyπ_naturality_assoc,
    homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom, cyclesMap_i_assoc]
  simp

instance (n : ℤ) : QuasiIsoAt (K.truncLEToSingle n) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact IsIso.of_isIso_fac_right
    (K.homologyMap_truncLEToSingle_singleObjHomologySelfIso_hom n)

/-- The projection to top cohomology is natural in the complex. -/
@[reassoc]
lemma truncLEToSingle_naturality {L : CochainComplex C ℤ} [∀ i, L.HasHomology i]
    (f : K ⟶ L) (n : ℤ) :
    truncLEMap f n ≫ L.truncLEToSingle n =
      K.truncLEToSingle n ≫ (single C (.up ℤ) n).map (homologyMap f n) := by
  apply to_single_hom_ext
  rw [comp_f, comp_f, ← cancel_epi ((K.truncLE n).iCycles n), ← cyclesMap_i_assoc]
  simp only [iCycles_truncLEToSingle_f, iCycles_truncLEToSingle_f_assoc,
    ← homologyπ_naturality_assoc, single_map_f_self, Iso.inv_hom_id_assoc]
  simp [← homologyMap_comp_assoc]

/-- Projection to top cohomology vanishes on every earlier truncation. -/
@[reassoc (attr := simp)]
lemma truncLETransition_truncLEToSingle (a b : ℤ) (hab : a < b) :
    K.truncLETransition a b hab.le ≫ K.truncLEToSingle b = 0 := by
  apply to_single_hom_ext
  exact ((K.truncLE a).isZero_of_isStrictlyLE a b hab).eq_of_src _ _

end Projection

section Graded

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- The graded piece `τ≤n K / τ≤(n-1) K` of the canonical filtration. -/
abbrev truncLEGraded (n : ℤ) : CochainComplex C ℤ :=
  cokernel (K.truncLETransition (n - 1) n (by omega))

/-- The canonical map from the graded piece to `Hⁿ(K)[-n]`. -/
def truncLEGradedToSingle (n : ℤ) :
    K.truncLEGraded n ⟶ (single C (.up ℤ) n).obj (K.homology n) :=
  cokernel.desc _ (K.truncLEToSingle n) (K.truncLETransition_truncLEToSingle _ _ (by omega))

/-- The graded comparison is induced by projection to top cohomology. -/
@[reassoc (attr := simp)]
lemma π_truncLEGradedToSingle (n : ℤ) :
    cokernel.π (K.truncLETransition (n - 1) n (by omega)) ≫ K.truncLEGradedToSingle n =
      K.truncLEToSingle n :=
  cokernel.π_desc _ _ _

/-- Computing the earlier truncation inside the later one gives the same quotient. -/
def cokernelTruncLETransitionIso (a b : ℤ) (hab : a ≤ b) :
    cokernel (K.truncLETransition a b hab) ≅ ((K.truncLE b).shortComplexTruncLE a).X₃ :=
  have := K.isIso_truncLEMap_ιTruncLE a b hab
  (cokernel.mapIso ((K.truncLE b).ιTruncLE a) (K.truncLETransition a b hab)
    (asIso (truncLEMap (K.ιTruncLE b) a)) (Iso.refl _) (by
      rw [← cancel_mono (K.ιTruncLE b)]
      simp)).symm

/-- Both quotient projections agree under `cokernelTruncLETransitionIso`. -/
@[reassoc (attr := simp)]
lemma g_cokernelTruncLETransitionIso_inv (a b : ℤ) (hab : a ≤ b) :
    ((K.truncLE b).shortComplexTruncLE a).g ≫ (K.cokernelTruncLETransitionIso a b hab).inv =
      cokernel.π (K.truncLETransition a b hab) := by
  rw [cokernelTruncLETransitionIso, Iso.symm_inv, cokernel.mapIso_hom]
  exact (cokernel.π_desc _ _ _).trans (Category.id_comp _)

/-- **The graded piece of the canonical filtration is quasi-isomorphic to cohomology
in its own degree.** No boundedness assumption on the complex is needed. -/
instance (n : ℤ) : QuasiIso (K.truncLEGradedToSingle n) := by
  -- Work with the cokernel of the truncation inside the upper stage, so that Mathlib's
  -- homology comparison for the cokernel projection applies.
  let S := (K.truncLE n).shortComplexTruncLE (n - 1)
  let e := K.cokernelTruncLETransitionIso (n - 1) n (by omega)
  rw [← quasiIso_iff_comp_left e.inv, quasiIso_iff]
  intro i
  obtain hi | rfl | hi := lt_trichotomy i n
  · rw [quasiIsoAt_iff_exactAt' _ _ (exactAt_single_obj _ _ _ _ hi.ne)]
    exact S.X₃.exactAt_of_isGE (n - 1 + 1) i
  · have : QuasiIsoAt S.g i :=
      (K.truncLE i).quasiIsoAt_shortComplexTruncLE_g _ i (by simp; omega)
    rw [← quasiIsoAt_iff_comp_left S.g, ← Category.assoc,
      g_cokernelTruncLETransitionIso_inv, π_truncLEGradedToSingle]
    infer_instance
  · rw [quasiIsoAt_iff_exactAt' _ _ (exactAt_single_obj _ _ _ _ hi.ne')]
    exact S.X₃.exactAt_of_isLE n i

variable {K} {L M : CochainComplex C ℤ}

/-- The map induced by a cochain map on the graded pieces of the canonical filtration. -/
def truncLEGradedMap (f : K ⟶ L) (n : ℤ) : K.truncLEGraded n ⟶ L.truncLEGraded n :=
  cokernel.map _ _ (truncLEMap f (n - 1)) (truncLEMap f n)
    (K.truncLETransition_naturality f _ _ (by omega)).symm

/-- The projection to the graded piece is natural in the complex. -/
@[reassoc (attr := simp)]
lemma π_truncLEGradedMap (f : K ⟶ L) (n : ℤ) :
    cokernel.π (K.truncLETransition (n - 1) n (by omega)) ≫ truncLEGradedMap f n =
      truncLEMap f n ≫ cokernel.π (L.truncLETransition (n - 1) n (by omega)) :=
  cokernel.π_desc _ _ _

/-- The identity induces the identity on each graded piece. -/
@[simp]
lemma truncLEGradedMap_id (K : CochainComplex C ℤ) (n : ℤ) :
    truncLEGradedMap (𝟙 K) n = 𝟙 _ := by
  rw [← cancel_epi (cokernel.π (K.truncLETransition (n - 1) n (by omega)))]
  simp [truncLEMap]

/-- Passing to a graded piece preserves composition. -/
@[simp]
lemma truncLEGradedMap_comp (f : K ⟶ L) (g : L ⟶ M) (n : ℤ) :
    truncLEGradedMap (f ≫ g) n = truncLEGradedMap f n ≫ truncLEGradedMap g n := by
  rw [← cancel_epi (cokernel.π (K.truncLETransition (n - 1) n (by omega)))]
  simp [truncLEMap, HomologicalComplex.truncLEMap_comp]

/-- Naturality of the graded comparison with respect to arbitrary cochain maps. -/
@[reassoc]
lemma truncLEGradedToSingle_naturality (f : K ⟶ L) (n : ℤ) :
    truncLEGradedMap f n ≫ L.truncLEGradedToSingle n =
      K.truncLEGradedToSingle n ≫ (single C (.up ℤ) n).map (homologyMap f n) := by
  rw [← cancel_epi (cokernel.π (K.truncLETransition (n - 1) n (by omega)))]
  simp [truncLEToSingle_naturality]

/-- A map is a quasi-isomorphism on the `n`-th graded piece precisely when it induces
an isomorphism on cohomology in degree `n`. -/
lemma quasiIso_truncLEGradedMap_iff (f : K ⟶ L) (n : ℤ) :
    QuasiIso (truncLEGradedMap f n) ↔ QuasiIsoAt f n := by
  rw [← quasiIso_iff_comp_right _ (L.truncLEGradedToSingle n),
    truncLEGradedToSingle_naturality, quasiIso_iff_comp_left, quasiIsoAt_iff_isIso_homologyMap]
  constructor
  · intro h
    have := singleObjHomologySelfIso_hom_naturality (.up ℤ) n (homologyMap f n)
    exact IsIso.of_isIso_fac_left this.symm
  · intro h
    infer_instance

/-- An isomorphism on cohomology in degree `n` suffices for the comparison at that stage. -/
instance (f : K ⟶ L) (n : ℤ) [QuasiIsoAt f n] : QuasiIso (truncLEGradedMap f n) :=
  (quasiIso_truncLEGradedMap_iff f n).2 inferInstance

end Graded

end

end CochainComplex
