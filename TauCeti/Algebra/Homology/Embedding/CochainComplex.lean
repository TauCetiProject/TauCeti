/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Data.Int.Interval

/-!
# Bounded cochain complexes and their canonical truncations

Mathlib records the boundedness of a cochain complex indexed by `ℤ` in the classes
`CochainComplex.IsStrictlyGE` and `CochainComplex.IsStrictlyLE`, and converts them into vanishing
statements one strict inequality at a time. An argument that runs over the degrees of a bounded
complex instead wants the two bounds packaged as a single finite interval `Finset.Icc a b`, so
that membership in the summation range is the only case distinction left.

This file records the resulting two statements: outside `Finset.Icc a b`, the terms of a strictly
bounded complex vanish, while its cohomology vanishes under the corresponding cohomological
bounds. They are the finiteness input to alternating-sum (Euler characteristic) computations over
a bounded complex. It also records that a strict upper bound passes along a morphism which is an
epimorphism in each degree, that the differentials of a complex strictly bounded above by `n` vanish
out of degrees `≥ n`, and that the canonical truncation `K.truncGE a` keeps an upper bound
of `K`. It describes the canonical truncation `τ_{≤ n} K` of a complex strictly bounded below by
`n`, and the cokernel sequence `K.shortComplexTruncLE n` of the inclusion `K.truncLE n ⟶ K`: the
inclusion is a quasi-isomorphism when `K` is exact in degrees `> n`, and the cokernel is exact in
degrees at most `n` and keeps the strict bounds of `K`. We also construct the canonical maps
between lower truncations and between upper truncations at different bounds. In the lowest
degree `n` of a complex strictly bounded below by `n`, the cohomology is the kernel of the
differential.

## Main results

* `CochainComplex.isZero_X_of_notMem_Icc`: the terms vanish outside the bounding interval.
* `CochainComplex.finite_setOf_not_isZero_X`: a strictly bounded complex has only finitely many
  nonzero terms.
* `CochainComplex.isZero_or_isZero_of_notMem_Icc`,
  `CochainComplex.finite_setOf_not_isZero_and_not_isZero`: for `P` strictly bounded above and `J`
  strictly bounded below, only finitely many degrees `p` have both `P.X p` and `J.X (p + m)`
  nonzero.
* `CochainComplex.isZero_homology_of_notMem_Icc`: the cohomology vanishes outside the
  bounding interval.
* `CochainComplex.isStrictlyLE_of_epi`: a strict upper bound passes along a morphism which is an
  epimorphism in each degree.
* `CochainComplex.isStrictlyLE_extend_embeddingUpNat`: the extension by zero to `ℤ` of a complex
  indexed by `ℕ` that is zero above degree `n` is strictly bounded above by `n`;
  `CochainComplex.isZero_extend_embeddingUpNat_X`: its terms outside `0, …, n` are zero.
* `CochainComplex.isStrictlyGE_double`, `CochainComplex.isStrictlyLE_double`: a two-term complex in
  the degrees `i` and `j = i + 1` is strictly bounded by them.
* `CochainComplex.d_eq_zero_of_isStrictlyLE`: the differentials of a complex strictly bounded
  above by `n` vanish out of degrees `≥ n`, so that the cycles in these degrees are the whole terms
  (`CochainComplex.isIso_iCycles_of_isStrictlyLE`).
* `CochainComplex.isStrictlyLE_truncGE`: the truncation `K.truncGE a` is strictly bounded above
  by any strict upper bound of `K`.
* `CochainComplex.isZero_truncLE_X_of_ne`, `CochainComplex.truncLEXIsoHomology`: if `K` is
  strictly bounded below by `n`, then `K.truncLE n` is concentrated in degree `n`, where it is
  the cohomology `K.homology n`, naturally in `K`.
* `CochainComplex.truncGETruncLEXIsoHomologyNatIso`: for any complex `K`, the degree `n` term of
  `τ^{≤ n} τ^{≥ n} K` is the cohomology `K.homology n`, naturally in `K`;
  `CochainComplex.truncGETruncLEXIsoHomologyNatIso_hom_app_homologyMap_πTruncGE` describes its
  components.
* `CochainComplex.isGE_shortComplexTruncLE_X₃`,
  `CochainComplex.isStrictlyGE_shortComplexTruncLE_X₃`: the cokernel of `K.truncLE n ⟶ K` is
  exact in degrees at most `n` and keeps the strict lower bounds of `K`.
* `CochainComplex.quasiIso_shortComplexTruncLE_f`,
  `CochainComplex.isStrictlyLE_shortComplexTruncLE_X₃`: the inclusion `K.truncLE n ⟶ K` is a
  quasi-isomorphism when `K` is exact in degrees `> n`, and its cokernel keeps the strict upper
  bounds of `K`.
* `CochainComplex.truncGETransition`: canonical maps between lower truncations at different bounds.
* `CochainComplex.truncLETransition` is the inclusion of upper truncations, dual to
  `CochainComplex.truncGETransition`.
* `CochainComplex.homologyIsoKernel`: the cohomology of a complex strictly bounded below by `n`
  in degree `n` is the kernel of its differential out of degree `n`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

/-- A strictly bounded cochain complex is zero outside any interval supplied by its bounds. -/
theorem isZero_X_of_notMem_Icc (K : CochainComplex A ℤ) (a b : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] {n : ℤ} (hn : n ∉ Finset.Icc a b) : IsZero (K.X n) := by
  obtain h | h : n < a ∨ b < n := by simp only [Finset.mem_Icc] at hn; omega
  exacts [K.isZero_of_isStrictlyGE a n h, K.isZero_of_isStrictlyLE b n h]

/-- A strictly bounded cochain complex has only finitely many nonzero terms. -/
theorem finite_setOf_not_isZero_X (K : CochainComplex A ℤ) (a b : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] : {n | ¬IsZero (K.X n)}.Finite :=
  (Finset.Icc a b).finite_toSet.subset fun _ hn ↦ by
    by_contra h
    exact hn (K.isZero_X_of_notMem_Icc a b h)

/-- When `P` lies in degrees `≤ b` and `J` in degrees `≥ a`, then for `p + m = q` the term `P.X p`
or the term `J.X q` is zero unless `p` lies in the window `[a - m, b]`. -/
theorem isZero_or_isZero_of_notMem_Icc (P J : CochainComplex A ℤ) (a b m : ℤ) [P.IsStrictlyLE b]
    [J.IsStrictlyGE a] {p q : ℤ} (hpq : p + m = q) (hp : p ∉ Set.Icc (a - m) b) :
    IsZero (P.X p) ∨ IsZero (J.X q) := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
  rcases hp with hp | hp
  · exact .inr (J.isZero_of_isStrictlyGE a q (by lia))
  · exact .inl (P.isZero_of_isStrictlyLE b p hp)

/-- When `P` lies in degrees `≤ b` and `J` in degrees `≥ a`, only finitely many `p` have both
`P.X p` and `J.X (p + m)` nonzero. -/
theorem finite_setOf_not_isZero_and_not_isZero (P J : CochainComplex A ℤ) (a b m : ℤ)
    [P.IsStrictlyLE b] [J.IsStrictlyGE a] :
    {p : ℤ | ¬ IsZero (P.X p) ∧ ¬ IsZero (J.X (p + m))}.Finite :=
  (Set.finite_Icc (a - m) b).subset fun p hp ↦ by
    by_contra h
    rcases P.isZero_or_isZero_of_notMem_Icc J a b m rfl h with h' | h'
    exacts [hp.1 h', hp.2 h']

/-- The homology of a cochain complex is zero outside any interval supplied by its cohomological
bounds. -/
theorem isZero_homology_of_notMem_Icc (K : CochainComplex A ℤ) (a b : ℤ) [K.IsGE a]
    [K.IsLE b] {n : ℤ} [K.HasHomology n] (hn : n ∉ Finset.Icc a b) :
    IsZero (K.homology n) := by
  obtain h | h : n < a ∨ b < n := by simp only [Finset.mem_Icc] at hn; omega
  exacts [K.isZero_of_isGE a n h, K.isZero_of_isLE b n h]

/-- A cochain complex receiving a morphism that is an epimorphism in each degree from a complex
strictly bounded above by `n` is strictly bounded above by `n`. -/
theorem isStrictlyLE_of_epi {K L : CochainComplex A ℤ} (f : K ⟶ L) [∀ i, Epi (f.f i)] (n : ℤ)
    [K.IsStrictlyLE n] : L.IsStrictlyLE n :=
  (L.isStrictlyLE_iff n).2 fun i hi ↦ (K.isZero_of_isStrictlyLE n i hi).of_epi (f.f i)

section Double

variable [HasZeroObject A] {X₀ X₁ : A} (g : X₀ ⟶ X₁) {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j)

/-- The two-term complex `X₀ ⟶ X₁` in the degrees `i` and `j = i + 1` is strictly bounded below by
`i`. -/
instance isStrictlyGE_double : IsStrictlyGE (HomologicalComplex.double g hij) i :=
  have : i + 1 = j := hij
  (isStrictlyGE_iff _ _).2 fun _ _ ↦ HomologicalComplex.isZero_double_X _ _ _ (by lia) (by lia)

/-- The two-term complex `X₀ ⟶ X₁` in the degrees `i` and `j = i + 1` is strictly bounded above by
`j`. -/
instance isStrictlyLE_double : IsStrictlyLE (HomologicalComplex.double g hij) j :=
  have : i + 1 = j := hij
  (isStrictlyLE_iff _ _).2 fun _ _ ↦ HomologicalComplex.isZero_double_X _ _ _ (by lia) (by lia)

end Double

/-- The extension by zero to `ℤ` of a cochain complex that is zero above degree `n` is strictly
bounded above by `n`. -/
theorem isStrictlyLE_extend_embeddingUpNat [HasZeroObject A] {K : CochainComplex A ℕ} {n : ℕ}
    (hK : ∀ i, n < i → IsZero (K.X i)) :
    IsStrictlyLE (K.extend ComplexShape.embeddingUpNat) n := by
  refine (isStrictlyLE_iff _ _).2 fun i hi ↦ ?_
  lift i to ℕ using by omega
  exact (hK i (by omega)).of_iso (K.extendXIso ComplexShape.embeddingUpNat rfl)

/-- The extension by zero to `ℤ` of a cochain complex that is zero above degree `n` is zero in the
negative degrees and in the degrees above `n`. -/
theorem isZero_extend_embeddingUpNat_X [HasZeroObject A] {K : CochainComplex A ℕ} {n : ℕ}
    (hK : ∀ i, n < i → IsZero (K.X i)) {m : ℤ} (hm : m < 0 ∨ n < m) :
    IsZero ((K.extend ComplexShape.embeddingUpNat).X m) :=
  have := isStrictlyLE_extend_embeddingUpNat hK
  isZero_X_of_notMem_Icc (K.extend ComplexShape.embeddingUpNat) 0 n
    (by rw [Finset.mem_Icc]; omega)

/-- The differentials of a cochain complex strictly bounded above by `n` vanish out of every
degree `i ≥ n`, since their target is zero or they are zero by the shape of the complex. -/
lemma d_eq_zero_of_isStrictlyLE (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyLE n] {i : ℤ}
    (hi : n ≤ i) (j : ℤ) : K.d i j = 0 := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · exact (K.isZero_of_isStrictlyLE n j (by simp at hij; omega)).eq_of_tgt _ _
  · exact K.shape _ _ hij

/-- In degrees `i ≥ n`, the cycles of a cochain complex strictly bounded above by `n` are the whole
term. -/
lemma isIso_iCycles_of_isStrictlyLE (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyLE n] {i : ℤ}
    [K.HasHomology i] (hi : n ≤ i) : IsIso (K.iCycles i) :=
  K.isIso_iCycles i (i + 1) (by simp) (K.d_eq_zero_of_isStrictlyLE n hi _)

/-- The canonical truncation `K.truncGE a` of a complex strictly bounded above by `b` is still
strictly bounded above by `b`: its terms are those of `K` in degrees `> a`, a quotient of `K.X a`
in degree `a`, and zero below. -/
instance isStrictlyLE_truncGE [HasZeroObject A] (K : CochainComplex A ℤ) [∀ i, K.HasHomology i]
    (a b : ℤ) [K.IsStrictlyLE b] : (K.truncGE a).IsStrictlyLE b := by
  rw [isStrictlyLE_iff]
  intro i hi
  rcases lt_trichotomy a i with h | rfl | h
  · exact (K.isZero_of_isStrictlyLE b i).of_iso (K.truncGEXIso a i)
  · exact ((K.isZero_of_isStrictlyLE b a).of_epi (K.pOpcycles a)).of_iso
      (K.truncGEXIsoOpcycles a)
  · exact (K.truncGE a).isZero_of_isStrictlyGE a i

section HomologyIsoKernel

variable (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyGE n] [K.HasHomology n]
  [HasKernel (K.d n (n + 1))]

/-- The cohomology in degree `n` of a cochain complex strictly bounded below by `n` is the kernel
of its differential `K.d n (n + 1)`, as no differential enters degree `n`. -/
noncomputable def homologyIsoKernel : K.homology n ≅ kernel (K.d n (n + 1)) :=
  (K.isoHomologyπ (n - 1) n (by simp)
      ((K.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src _ _)).symm ≪≫
    (K.cyclesIsKernel n (n + 1) (by simp)).conePointUniqueUpToIso
      (t := KernelFork.ofι _ (kernel.condition _)) (kernelIsKernel _)

/-- Under `CochainComplex.homologyIsoKernel`, the projection of the cycles onto the cohomology in
degree `n` is the identification of the cycles with the kernel of `K.d n (n + 1)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_homologyIsoKernel_hom :
    K.homologyπ n ≫ (K.homologyIsoKernel n).hom =
      kernel.lift (K.d n (n + 1)) (K.iCycles n) (by simp) := by
  refine (cancel_mono (kernel.ι (K.d n (n + 1)))).1 ?_
  simp only [homologyIsoKernel, Iso.trans_hom, Iso.symm_hom, Category.assoc, kernel.lift_ι]
  have h := IsLimit.conePointUniqueUpToIso_hom_comp (K.cyclesIsKernel n (n + 1) (by simp))
    (kernelIsKernel (K.d n (n + 1))) WalkingParallelPair.zero
  simp only [Fork.ofι_π_app] at h
  simp [h]

end HomologyIsoKernel

section Truncation

variable [HasZeroObject A] (K : CochainComplex A ℤ) [∀ i, K.HasHomology i]

/-- The canonical truncation `K.truncLE n` of a complex strictly bounded below by `n` is
concentrated in degree `n`. -/
lemma isZero_truncLE_X_of_ne (n : ℤ) [K.IsStrictlyGE n] (i : ℤ) (hi : i ≠ n) :
    IsZero ((K.truncLE n).X i) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact (K.truncLE n).isZero_of_isStrictlyGE n i hi
  · exact (K.truncLE n).isZero_of_isStrictlyLE n i hi

/-- The cycles of the canonical truncation `K.truncLE n` in degree `n` are its whole degree `n`
term, since its degree `n + 1` term vanishes. -/
instance isIso_truncLE_iCycles (n : ℤ) : IsIso ((K.truncLE n).iCycles n) :=
  (K.truncLE n).isIso_iCycles n (n + 1) (by simp)
    (((K.truncLE n).isZero_of_isStrictlyLE n (n + 1) (by omega)).eq_of_tgt _ _)

/-- The degree `n` term of the canonical truncation `K.truncLE n` of a complex strictly bounded
below by `n` is the cohomology `K.homology n`: it is concentrated in degree `n`, and the
truncation does not change the cohomology in degree `n`. -/
noncomputable def truncLEXIsoHomology (n : ℤ) [K.IsStrictlyGE n] :
    (K.truncLE n).X n ≅ K.homology n :=
  have := (K.truncLE n).isIso_homologyπ (n - 1) n (by simp)
    ((K.isZero_truncLE_X_of_ne n (n - 1) (by omega)).eq_of_src _ _)
  (asIso ((K.truncLE n).iCycles n)).symm ≪≫ asIso ((K.truncLE n).homologyπ n) ≪≫
    asIso (HomologicalComplex.homologyMap (K.ιTruncLE n) n)

/-- On cycles, `CochainComplex.truncLEXIsoHomology` is the projection to cohomology followed by
the map induced on cohomology by the truncation morphism `K.ιTruncLE n`. -/
@[reassoc (attr := simp)]
lemma iCycles_truncLEXIsoHomology_hom (n : ℤ) [K.IsStrictlyGE n] :
    (K.truncLE n).iCycles n ≫ (K.truncLEXIsoHomology n).hom =
      (K.truncLE n).homologyπ n ≫ HomologicalComplex.homologyMap (K.ιTruncLE n) n := by
  simp [truncLEXIsoHomology]

/-- The isomorphism `CochainComplex.truncLEXIsoHomology` is natural. -/
@[reassoc]
lemma truncLEXIsoHomology_hom_naturality {L : CochainComplex A ℤ} [∀ i, L.HasHomology i]
    (φ : K ⟶ L) (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n] :
    (truncLEMap φ n).f n ≫ (L.truncLEXIsoHomology n).hom =
      (K.truncLEXIsoHomology n).hom ≫ HomologicalComplex.homologyMap φ n := by
  rw [← cancel_epi ((K.truncLE n).iCycles n)]
  simp [← HomologicalComplex.cyclesMap_i_assoc, ← HomologicalComplex.cyclesMap_comp_assoc]

end Truncation

section TruncGETruncLE

variable (A) [HasZeroObject A] [CategoryWithHomology A]

/-- The degree `n` term of the canonical truncation `τ^{≤ n} τ^{≥ n} K` is the cohomology
`K.homology n`, naturally in `K`: `K.truncGE n` is strictly bounded below by `n`, so this is
`CochainComplex.truncLEXIsoHomology` for `K.truncGE n`, followed by the inverse of the map
induced on cohomology in degree `n` by the projection `K ⟶ K.truncGE n`. -/
noncomputable def truncGETruncLEXIsoHomologyNatIso (n : ℤ) :
    (ComplexShape.embeddingUpIntGE n).truncGEFunctor A ⋙
        (ComplexShape.embeddingUpIntLE n).truncLEFunctor A ⋙
          HomologicalComplex.eval A (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n :=
  have (K : CochainComplex A ℤ) : IsIso (HomologicalComplex.homologyMap (K.πTruncGE n) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (K.quasiIsoAt_πTruncGE n n le_rfl)
  NatIso.ofComponents
    (fun (K : CochainComplex A ℤ) ↦ (K.truncGE n).truncLEXIsoHomology n ≪≫
      (asIso (HomologicalComplex.homologyMap (K.πTruncGE n) n)).symm)
    fun {K L : CochainComplex A ℤ} f ↦ by
      dsimp
      rw [reassoc_of% truncLEXIsoHomology_hom_naturality (K.truncGE n) (L := L.truncGE n)
        (truncGEMap f n) n, Category.assoc]
      refine (cancel_epi ((K.truncGE n).truncLEXIsoHomology n).hom).2 ?_
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp,
        ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      congr 1
      exact πTruncGE_naturality f n

/-- Followed by the map induced on cohomology by the projection `K ⟶ K.truncGE n`, the component
of `CochainComplex.truncGETruncLEXIsoHomologyNatIso` at `K` is
`CochainComplex.truncLEXIsoHomology` for `K.truncGE n`. -/
@[reassoc (attr := simp)]
lemma truncGETruncLEXIsoHomologyNatIso_hom_app_homologyMap_πTruncGE (n : ℤ)
    (K : CochainComplex A ℤ) :
    (truncGETruncLEXIsoHomologyNatIso A n).hom.app K ≫
        HomologicalComplex.homologyMap (K.πTruncGE n) n =
      ((K.truncGE n).truncLEXIsoHomology n).hom := by
  simp [truncGETruncLEXIsoHomologyNatIso]

end TruncGETruncLE

section Abelian

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- The cokernel of `K.truncLE n ⟶ K` is exact in degrees at most `n`. -/
instance isGE_shortComplexTruncLE_X₃ (n : ℤ) : (K.shortComplexTruncLE n).X₃.IsGE (n + 1) :=
  ((ComplexShape.Embedding.embeddingUpInt_areComplementary n (n + 1) rfl).isSupportedOutside₁_iff
    _).1 (K.shortComplexTruncLE_X₃_isSupportedOutside _)

/-- The cokernel of `K.truncLE n ⟶ K`, a quotient of `K` in each degree, is strictly bounded
below by any strict lower bound of `K`. -/
instance isStrictlyGE_shortComplexTruncLE_X₃ (m n : ℤ) [K.IsStrictlyGE m] :
    (K.shortComplexTruncLE n).X₃.IsStrictlyGE m := by
  rw [isStrictlyGE_iff]
  intro i hi
  have := ((K.shortComplexTruncLE_shortExact n).map_of_exact
    (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).epi_g
  exact IsZero.of_epi ((K.shortComplexTruncLE n).g.f i) (K.isZero_of_isStrictlyGE m i hi)

/-- The inclusion `K.truncLE n ⟶ K` of the canonical truncation, the first map of
`K.shortComplexTruncLE n`, is a quasi-isomorphism when `K` is exact in degrees `> n`. -/
instance quasiIso_shortComplexTruncLE_f (n : ℤ) [K.IsLE n] :
    QuasiIso (K.shortComplexTruncLE n).f := by
  dsimp [HomologicalComplex.shortComplexTruncLE]
  exact (K.quasiIso_ιTruncLE_iff n).2 inferInstance

/-- The cokernel of the inclusion `K.truncLE n ⟶ K` is a quotient of `K`, so it is strictly
bounded above by any strict upper bound of `K`. -/
instance isStrictlyLE_shortComplexTruncLE_X₃ (n b : ℤ) [K.IsStrictlyLE b] :
    (K.shortComplexTruncLE n).X₃.IsStrictlyLE b :=
  isStrictlyLE_of_epi (K := K) (K.shortComplexTruncLE n).g b

end Abelian

/-- The canonical transition from a lower truncation bound to a higher one. -/
noncomputable def truncGETransition [HasZeroObject A] (K : CochainComplex A ℤ)
    [∀ i, K.HasHomology i] (a b : ℤ) (hab : a ≤ b) : K.truncGE a ⟶ K.truncGE b :=
  have : (K.truncGE b).IsStrictlyGE a := (K.truncGE b).isStrictlyGE_of_ge a b hab
  truncGEMap (K.πTruncGE b) a ≫ inv ((K.truncGE b).πTruncGE a)

/-- The truncation projections commute with the transition between truncation bounds. -/
@[reassoc (attr := simp)]
lemma πTruncGE_truncGETransition [HasZeroObject A] (K : CochainComplex A ℤ)
    [∀ i, K.HasHomology i] (a b : ℤ) (hab : a ≤ b) :
    K.πTruncGE a ≫ K.truncGETransition a b hab = K.πTruncGE b := by
  have : (K.truncGE b).IsStrictlyGE a := (K.truncGE b).isStrictlyGE_of_ge a b hab
  rw [truncGETransition, ← Category.assoc, πTruncGE_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

section TruncGETransition

variable [HasZeroObject A] (K : CochainComplex A ℤ) [∀ i, K.HasHomology i]

instance (a : ℤ) : Epi (K.πTruncGE a) :=
  inferInstanceAs (Epi (HomologicalComplex.πTruncGE K (ComplexShape.embeddingUpIntGE a)))

/-- Transitioning between equal truncation bounds is the identity. -/
@[simp]
lemma truncGETransition_self (a : ℤ) : K.truncGETransition a a le_rfl = 𝟙 _ := by
  apply (cancel_epi (K.πTruncGE a)).1
  simp

/-- Transitions between truncation bounds compose. -/
@[reassoc (attr := simp)]
lemma truncGETransition_comp (a b d : ℤ) (hab : a ≤ b) (hbd : b ≤ d) :
    K.truncGETransition a b hab ≫ K.truncGETransition b d hbd =
      K.truncGETransition a d (hab.trans hbd) := by
  apply (cancel_epi (K.πTruncGE a)).1
  simp

/-- Transitions between truncation bounds are natural in the complex. -/
@[reassoc]
lemma truncGETransition_naturality {L : CochainComplex A ℤ} [∀ i, L.HasHomology i]
    (f : K ⟶ L) (a b : ℤ) (hab : a ≤ b) :
    K.truncGETransition a b hab ≫ truncGEMap f b =
      truncGEMap f a ≫ L.truncGETransition a b hab := by
  apply (cancel_epi (K.πTruncGE a)).1
  simp only [πTruncGE_truncGETransition_assoc, πTruncGE_naturality_assoc,
    πTruncGE_naturality, πTruncGE_truncGETransition]

end TruncGETransition

section TruncLETransition

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : CochainComplex C ℤ) [∀ i, K.HasHomology i]

instance (a : ℤ) : Mono (K.ιTruncLE a) :=
  inferInstanceAs (Mono (HomologicalComplex.ιTruncLE K (ComplexShape.embeddingUpIntLE a)))

/-- The inclusion of canonical truncations for two ordered upper bounds. -/
noncomputable def truncLETransition (a b : ℤ) (hab : a ≤ b) : K.truncLE a ⟶ K.truncLE b :=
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

end TruncLETransition

end CochainComplex
