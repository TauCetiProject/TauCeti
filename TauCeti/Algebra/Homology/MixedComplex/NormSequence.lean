/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.HomologySequence
public import TauCeti.Algebra.Homology.MixedComplex.Periodic.Periodicity
public import TauCeti.Algebra.Homology.MixedComplex.SBI
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The norm sequence for cyclic homology

Let `M` be a mixed complex. Negative cyclic chains `CC⁻(M) = M⟦u⟧` are the power series among the
Laurent series `CP(M) = M((u))`. The quotient is formed by the principal parts
`∑_{i ≥ 0} x_i u ^ (-(i + 1))`, which are the chains of `CC(M) = M[u⁻¹]` divided by `u`. In a
preadditive category with the countable products, colimits and coproducts involved, this gives a
sequence of chain complexes

* `0 ⟶ CC⁻(M) ⟶ CP(M) ⟶ CC(M)[2] ⟶ 0`

which is split in each degree, where `CC(M)[2]` is `CC(M)_{n - 2}` in degree `n`. In an abelian
category it is short exact, and its long exact sequence is the norm sequence

* `⋯ ⟶ HC_{n - 1}(M) ⟶ HC⁻_n(M) ⟶ HP_n(M) ⟶ HC_{n - 2}(M) ⟶ HC⁻_{n - 1}(M) ⟶ ⋯`,

indexed by all `n ∈ ℤ`. No boundedness of `M` and no exactness of countable products or colimits is
needed.

The connecting map, called the norm map, is induced by Connes' operator: it sends the class of a
cycle `z` to the class of `B z_0` in the coefficient of `u ^ 0`, where `z_0` is the
`u ^ 0`-component of `z`. It factors both maps called `B`: composing it with `I : HH ⟶ HC` gives the
connecting map `HH_{n - 1}(M) ⟶ HC⁻_n(M)`, and composing it with the projection `HC⁻ ⟶ HH` gives the
map `HC_{n - 2}(M) ⟶ HH_{n - 1}(M)` of Connes' `SBI` sequence. All maps of the norm sequence commute
with multiplication by `u`, which acts on `HC(M)` as `S`.

## Main definitions

* `TauCeti.MixedComplex.periodicCyclicPrincipalPart`: the principal part `CP(M) ⟶ CC(M)[2]`, and
  `TauCeti.MixedComplex.periodicCyclicHomologyPrincipalPart`, the induced map
  `HP_n(M) ⟶ HC_{n - 2}(M)`.
* `TauCeti.MixedComplex.periodicCyclicRegularPart`: the regular part `CP(M)_n ⟶ CC⁻(M)_n`, a
  retraction of the canonical map in each degree.
* `TauCeti.MixedComplex.normShortComplex`: the short complex `CC⁻(M) ⟶ CP(M) ⟶ CC(M)[2]`, and
  `TauCeti.MixedComplex.normShortComplexSplitting`, its splitting in each degree into regular part
  and principal part.
* `TauCeti.MixedComplex.cyclicHomologyNorm`: the norm map `HC_m(M) ⟶ HC⁻_n(M)`, where `n = m + 1`.

## Main results

* `TauCeti.MixedComplex.normShortComplexSplitting_s_d`: the section of the splitting commutes with
  the differentials up to `B` applied to the `u ^ 0`-component.
* `TauCeti.MixedComplex.normShortComplex_shortExact`: the short exact sequence of chain complexes.
* `TauCeti.MixedComplex.exact_homologyMap_negativeCyclicToPeriodicCyclic_principalPart`,
  `TauCeti.MixedComplex.exact_periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm`,
  `TauCeti.MixedComplex.exact_cyclicHomologyNorm_homologyMap_negativeCyclicToPeriodicCyclic`: the
  exactness of the norm sequence.
* `TauCeti.MixedComplex.cyclicHomologyNorm_eq_δ`: the norm map is the connecting map of the short
  exact sequence.
* `TauCeti.MixedComplex.liftCycles_homologyπ_cyclicHomologyNorm`: the norm map on the class of a
  cycle.
* `TauCeti.MixedComplex.homologyMap_toCyclic_cyclicHomologyNorm`,
  `TauCeti.MixedComplex.cyclicHomologyNorm_homologyMap_fromNegativeCyclic`: the norm map factors
  the maps `B`.
* `TauCeti.MixedComplex.periodicCyclicHomologyU_principalPart`,
  `TauCeti.MixedComplex.cyclicHomologyS_cyclicHomologyNorm`: compatibility with `u`.
* `TauCeti.MixedComplex.isIso_homologyMap_negativeCyclicToPeriodicCyclic_of_isZero`,
  `TauCeti.MixedComplex.isIso_periodicCyclicHomologyPrincipalPart_of_isZero`: for `M` vanishing in
  degrees below `a` `HC⁻_n(M) ≅ HP_n(M)` for `n ≤ a`, and for `M` vanishing in degrees above `N`
  `HP_n(M) ≅ HC_{n - 2}(M)` for `n ≥ N + 2`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568, and Theorem 1.6, p. 570.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasProductsOfShape ℕ C]

section Coefficients

variable [HasCoproductsOfShape ℕ C] (M : MixedComplex C)

/-- For a cycle `z` of `CC(M)_m`, the family with `u ^ 0`-coefficient `B z_0` and all other
coefficients zero is a cycle of `CC⁻(M)_n`. Only `n = m + 1` is of interest, as `B z_0 = 0`
otherwise. -/
lemma comp_cyclicπZero_B_negativeCyclicιZero_d_eq_zero {m : ℤ} (n : ℤ) {A : C}
    (z : A ⟶ M.cyclic.X m) (hz : z ≫ M.cyclic.d m (m - 1) = 0) :
    (z ≫ M.cyclicπZero m ≫ M.B m n ≫ M.negativeCyclicιZero n) ≫
      M.negativeCyclic.d n (n - 1) = 0 := by
  by_cases h : m + 1 = n
  swap
  · simp [M.shape_B m n h]
  obtain ⟨k, rfl⟩ : ∃ k, m = k - 2 := ⟨m + 2, by omega⟩
  obtain rfl : n = k - 1 := by omega
  have hb := M.comp_cyclicπZero_B_d_eq_zero z (by rwa [show k - 3 = k - 2 - 1 by omega])
  have hb' : z ≫ M.cyclicπZero (k - 2) ≫ M.B (k - 2) (k - 1) ≫ M.complex.d (k - 1) (k - 1 - 1) =
      0 := by
    rw [show k - 1 - 1 = k - 2 by omega]
    simpa only [Category.assoc] using hb
  simp [negativeCyclicιZero_d, reassoc_of% hb', B_B_assoc]

end Coefficients

section Stages

variable [HasCoproductsOfShape ℕ C] (M : MixedComplex C)

/-- The principal part in degree `n` on the stage `u ^ (-r) CC⁻(M)`, by recursion on `r`: the
coefficient of `u ^ (-(r + 1))` goes to the column of `u ^ (-r)`. -/
private noncomputable def stagePrincipalPartf (n : ℤ) :
    (r : ℕ) → ((M.periodicCyclicStage r).X n ⟶ M.cyclic.X (n - 2))
  | 0 => 0
  | r + 1 => M.periodicCyclicStageTail r n ≫ stagePrincipalPartf n r +
      M.periodicCyclicStageπ (r + 1) n 0 ≫ (M.complex.XIsoOfEq (by push_cast; omega)).hom ≫
        M.cyclicι (n - 2) r

private lemma stagePrincipalPartf_zero (n : ℤ) : M.stagePrincipalPartf n 0 = 0 := by
  rw [stagePrincipalPartf]

private lemma stagePrincipalPartf_succ (n : ℤ) (r : ℕ) :
    M.stagePrincipalPartf n (r + 1) =
      M.periodicCyclicStageTail r n ≫ M.stagePrincipalPartf n r +
        M.periodicCyclicStageπ (r + 1) n 0 ≫ (M.complex.XIsoOfEq (by push_cast; omega)).hom ≫
          M.cyclicι (n - 2) r := by
  rw [stagePrincipalPartf]

private lemma ιZero_stagePrincipalPartf_succ (n : ℤ) (r : ℕ) :
    M.periodicCyclicStageιZero (r + 1) n ≫ M.stagePrincipalPartf n (r + 1) =
      (M.complex.XIsoOfEq (by push_cast; omega)).hom ≫ M.cyclicι (n - 2) r := by
  simp [stagePrincipalPartf_succ]

private lemma stageInclusion_stagePrincipalPartf (n : ℤ) (r : ℕ) :
    (M.periodicCyclicStageInclusion r).f n ≫ M.stagePrincipalPartf n (r + 1) =
      M.stagePrincipalPartf n r := by
  simp [stagePrincipalPartf_succ]

private lemma stagePrincipalPartf_d (n m : ℤ) (r : ℕ) :
    M.stagePrincipalPartf n r ≫ M.cyclic.d (n - 2) (m - 2) =
      (M.periodicCyclicStage r).d n m ≫ M.stagePrincipalPartf m r := by
  induction r with
  | zero => simp [stagePrincipalPartf]
  | succ r ih =>
    rw [stagePrincipalPartf_succ, stagePrincipalPartf_succ, Preadditive.add_comp, Category.assoc,
      ih, Preadditive.comp_add, periodicCyclicStage_d_tail_assoc]
    rcases r with _ | r
    · simp only [stagePrincipalPartf, comp_zero, zero_add, Category.assoc, cyclicι_d_zero,
        periodicCyclicStage_d_π_zero_assoc, HomologicalComplex.XIsoOfEq_hom_comp_d_assoc,
        HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, cyclicι_d_succ,
        ιZero_stagePrincipalPartf_succ, periodicCyclicStage_d_π_zero_assoc,
        HomologicalComplex.XIsoOfEq_hom_comp_d_assoc, HomologicalComplex.d_comp_XIsoOfEq_hom_assoc,
        XIsoOfEq_hom_comp_B_assoc, B_comp_XIsoOfEq_hom_assoc]
      abel

variable {M} in
private lemma stagePrincipalPartf_naturality {N : MixedComplex C} (f : M ⟶ N) (n : ℤ) (r : ℕ) :
    (periodicCyclicStageMap f r).f n ≫ N.stagePrincipalPartf n r =
      M.stagePrincipalPartf n r ≫ (cyclicMap f).f (n - 2) := by
  induction r with
  | zero => simp [stagePrincipalPartf]
  | succ r ih =>
    simp [stagePrincipalPartf_succ, periodicCyclicStageMap_f_tail_assoc, ih,
      HomologicalComplex.XIsoOfEq_hom_naturality_assoc]

/-- Multiplication by `u` on the principal parts is the map `S`. -/
private lemma stageU_f_stagePrincipalPartf (n : ℤ) (r : ℕ) :
    (M.periodicCyclicStageU r).f n ≫ M.stagePrincipalPartf n r =
      M.stagePrincipalPartf (n + 2) r ≫ (M.cyclic.XIsoOfEq (by omega)).hom ≫ M.cyclicS.f n := by
  induction r with
  | zero => simp [stagePrincipalPartf]
  | succ r ih =>
    have h (i : ℕ) : M.cyclicι (n + 2 - 2) i ≫ (M.cyclic.XIsoOfEq (by omega)).hom =
        (M.complex.XIsoOfEq (by omega)).hom ≫ M.cyclicι n i :=
      M.cyclicι_XIsoOfEq_hom (by omega) i
    rw [stagePrincipalPartf_succ, stagePrincipalPartf_succ, Preadditive.comp_add,
      Preadditive.add_comp, periodicCyclicStageU_f_tail_assoc, Preadditive.add_comp,
      periodicCyclicStageU_f_π_zero_assoc, zero_comp, add_zero]
    simp only [Category.assoc, ih, reassoc_of% h]
    rcases r with _ | r <;> simp [stagePrincipalPartf]

/-- The principal part of the elements of the stage `u ^ (-r) CC⁻(M)`. -/
noncomputable def periodicCyclicStagePrincipalPart (r : ℕ) :
    M.periodicCyclicStage r ⟶ M.cyclicShiftTwo where
  f n := M.stagePrincipalPartf n r
  comm' n m _ := M.stagePrincipalPartf_d n m r

private lemma periodicCyclicStagePrincipalPart_f (r : ℕ) (n : ℤ) :
    (M.periodicCyclicStagePrincipalPart r).f n = M.stagePrincipalPartf n r := by
  rw [periodicCyclicStagePrincipalPart]

/-- The elements of the stage `0`, that is of `CC⁻(M)`, have no principal part. -/
@[simp]
lemma periodicCyclicStagePrincipalPart_zero : M.periodicCyclicStagePrincipalPart 0 = 0 := by
  ext n : 1
  rw [periodicCyclicStagePrincipalPart_f, stagePrincipalPartf_zero, HomologicalComplex.zero_f]

/-- The lowest coefficient of the stage `r + 1`, that of `u ^ (-(r + 1))`, goes to the column of
`u ^ (-r)`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageιZero_principalPart_f (r : ℕ) (n : ℤ) :
    M.periodicCyclicStageιZero (r + 1) n ≫ (M.periodicCyclicStagePrincipalPart (r + 1)).f n =
      (M.complex.XIsoOfEq (by push_cast; omega)).hom ≫ M.cyclicι (n - 2) r := by
  rw [periodicCyclicStagePrincipalPart_f, ιZero_stagePrincipalPartf_succ]

/-- The principal parts on the stages are compatible with the stage inclusions. -/
@[reassoc (attr := simp)]
lemma periodicCyclicStageInclusion_principalPart (r : ℕ) :
    M.periodicCyclicStageInclusion r ≫ M.periodicCyclicStagePrincipalPart (r + 1) =
      M.periodicCyclicStagePrincipalPart r := by
  ext n : 1
  rw [HomologicalComplex.comp_f, periodicCyclicStagePrincipalPart_f,
    periodicCyclicStagePrincipalPart_f, stageInclusion_stagePrincipalPartf]

variable {M} {N : MixedComplex C}

/-- The principal part on the stages is natural in the mixed complex. -/
@[reassoc]
lemma periodicCyclicStagePrincipalPart_naturality (f : M ⟶ N) (r : ℕ) :
    periodicCyclicStageMap f r ≫ N.periodicCyclicStagePrincipalPart r =
      M.periodicCyclicStagePrincipalPart r ≫
        HomologicalComplex.restrictionMap (cyclicMap f) _ := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, periodicCyclicStagePrincipalPart_f,
    periodicCyclicStagePrincipalPart_f]
  -- the restriction of `CC(f)` in degree `n` is `CC(f)` in degree `n + -2`, which is `n - 2` by
  -- definition
  exact stagePrincipalPartf_naturality f n r

end Stages

variable (M : MixedComplex C)

/-- The regular part of the elements of the stage `r` in degree `n`, dropping one coefficient of a
negative power of `u` at a time. -/
private noncomputable def stageRegularPart (n : ℤ) :
    (r : ℕ) → ((M.periodicCyclicStage r).X n ⟶ M.negativeCyclic.X n)
  | 0 => M.periodicCyclicStageZeroIso.hom.f n
  | r + 1 => M.periodicCyclicStageTail r n ≫ stageRegularPart n r

private lemma stageRegularPart_π (n : ℤ) (r i : ℕ) :
    M.stageRegularPart n r ≫ M.negativeCyclicπ n i =
      M.periodicCyclicStageπ r n (i + r) ≫
        (M.complex.XIsoOfEq (by push_cast; omega)).hom := by
  induction r with
  | zero => simp [stageRegularPart]
  | succ r ih =>
    simp only [stageRegularPart, Category.assoc, ih, periodicCyclicStageTail_π_assoc,
      HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]
    -- the indices `i + r + 1` and `i + (r + 1)` agree by definition
    rfl

variable [HasColimitsOfShape ℕ C]

/-- The regular part `CP(M)_n ⟶ CC⁻(M)_n` of a Laurent series, a retraction of the canonical map
`CC⁻(M)_n ⟶ CP(M)_n`: it forgets the coefficients of `u ^ i` for `i < 0`. It need not commute
with the differentials. -/
noncomputable def periodicCyclicRegularPart (n : ℤ) :
    M.periodicCyclic.X n ⟶ M.negativeCyclic.X n :=
  M.periodicCyclicXDesc (M.stageRegularPart n) fun r ↦ by simp [stageRegularPart]

/-- The coefficient of `u ^ i` of the regular part is, on the stage `r`, the coefficient of `u ^ i`
there, which has index `i + r`. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_f_periodicCyclicRegularPart_π (r : ℕ) (n : ℤ) (i : ℕ) :
    (M.toPeriodicCyclic r).f n ≫ M.periodicCyclicRegularPart n ≫ M.negativeCyclicπ n i =
      M.periodicCyclicStageπ r n (i + r) ≫
        (M.complex.XIsoOfEq (by push_cast; omega)).hom := by
  rw [periodicCyclicRegularPart, toPeriodicCyclic_f_periodicCyclicXDesc_assoc]
  exact M.stageRegularPart_π n r i

/-- The regular part of a power series is the power series itself. -/
@[reassoc (attr := simp)]
lemma negativeCyclicToPeriodicCyclic_f_periodicCyclicRegularPart (n : ℤ) :
    M.negativeCyclicToPeriodicCyclic.f n ≫ M.periodicCyclicRegularPart n = 𝟙 _ := by
  rw [negativeCyclicToPeriodicCyclic_def, HomologicalComplex.comp_f, Category.assoc,
    periodicCyclicRegularPart, toPeriodicCyclic_f_periodicCyclicXDesc, stageRegularPart,
    HomologicalComplex.inv_hom_id_f]

variable [HasCoproductsOfShape ℕ C]

/-- The principal part `CP(M) ⟶ CC(M)[2]`: it forgets the coefficients of `u ^ i` for `i ≥ 0` and
sends the coefficient of `u ^ (-(i + 1))` to the column of `u ^ (-i)`. -/
noncomputable def periodicCyclicPrincipalPart : M.periodicCyclic ⟶ M.cyclicShiftTwo :=
  M.periodicCyclicDesc M.periodicCyclicStagePrincipalPart
    M.periodicCyclicStageInclusion_principalPart

/-- The principal part restricts to that on each stage. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_periodicCyclicPrincipalPart (r : ℕ) :
    M.toPeriodicCyclic r ≫ M.periodicCyclicPrincipalPart =
      M.periodicCyclicStagePrincipalPart r :=
  M.toPeriodicCyclic_periodicCyclicDesc _ _ r

/-- In each degree, the principal part restricts to that on each stage. -/
@[reassoc (attr := simp)]
lemma toPeriodicCyclic_f_periodicCyclicPrincipalPart_f (r : ℕ) (n : ℤ) :
    (M.toPeriodicCyclic r).f n ≫ M.periodicCyclicPrincipalPart.f n =
      (M.periodicCyclicStagePrincipalPart r).f n :=
  HomologicalComplex.congr_hom (M.toPeriodicCyclic_periodicCyclicPrincipalPart r) n

variable {M} in
/-- The principal part is natural in `M`. -/
@[reassoc]
lemma periodicCyclicPrincipalPart_naturality {N : MixedComplex C} (f : M ⟶ N) :
    periodicCyclicMap f ≫ N.periodicCyclicPrincipalPart =
      M.periodicCyclicPrincipalPart ≫ HomologicalComplex.restrictionMap (cyclicMap f) _ := by
  ext r : 1
  simp [periodicCyclicStagePrincipalPart_naturality]

/-- Power series have no principal part. -/
@[reassoc (attr := simp)]
lemma negativeCyclicToPeriodicCyclic_principalPart :
    M.negativeCyclicToPeriodicCyclic ≫ M.periodicCyclicPrincipalPart = 0 := by
  simp [negativeCyclicToPeriodicCyclic_def]

/-- Multiplication by `u` on `CP(M)` induces the map `S` on principal parts. -/
@[reassoc]
lemma periodicCyclicU_f_periodicCyclicPrincipalPart_f (n : ℤ) :
    M.periodicCyclicU.f n ≫ M.periodicCyclicPrincipalPart.f n =
      M.periodicCyclicPrincipalPart.f (n + 2) ≫
        (M.cyclic.XIsoOfEq (by omega : n + 2 - 2 = n)).hom ≫ M.cyclicS.f n :=
  M.periodicCyclicX_hom_ext (n := n + 2) fun r ↦ by
    have h : (M.toPeriodicCyclic r).f (n + 2) ≫ M.periodicCyclicU.f n =
        (M.periodicCyclicStageU r).f n ≫ (M.toPeriodicCyclic r).f n :=
      HomologicalComplex.congr_hom (M.toPeriodicCyclicShiftTwo_periodicCyclicU r) n
    rw [reassoc_of% h, toPeriodicCyclic_f_periodicCyclicPrincipalPart_f,
      toPeriodicCyclic_f_periodicCyclicPrincipalPart_f_assoc, periodicCyclicStagePrincipalPart_f,
      periodicCyclicStagePrincipalPart_f]
    exact M.stageU_f_stagePrincipalPartf n r

/-- The short complex `CC⁻(M) ⟶ CP(M) ⟶ CC(M)[2]`. -/
noncomputable abbrev normShortComplex : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk M.negativeCyclicToPeriodicCyclic M.periodicCyclicPrincipalPart
    M.negativeCyclicToPeriodicCyclic_principalPart

/-- The inclusion `CC(M)_{n - 2} ⟶ CP(M)_n` of principal parts in Laurent series, moving the column
of `u ^ (-i)` to the coefficient of `u ^ (-(i + 1))`. It does not commute with the
differentials. -/
private noncomputable def principalPartι (n : ℤ) : M.cyclic.X (n - 2) ⟶ M.periodicCyclic.X n :=
  M.cyclicDesc (n - 2) fun i ↦ (M.complex.XIsoOfEq (by push_cast; omega)).hom ≫
    M.periodicCyclicStageιZero (i + 1) n ≫ (M.toPeriodicCyclic (i + 1)).f n

@[reassoc (attr := simp)]
private lemma cyclicι_principalPartι (n : ℤ) (i : ℕ) :
    M.cyclicι (n - 2) i ≫ M.principalPartι n =
      (M.complex.XIsoOfEq (by push_cast; omega)).hom ≫
        M.periodicCyclicStageιZero (i + 1) n ≫ (M.toPeriodicCyclic (i + 1)).f n :=
  M.cyclicι_cyclicDesc _ _ _

@[reassoc (attr := simp)]
private lemma principalPartι_principalPart (n : ℤ) :
    M.principalPartι n ≫ M.periodicCyclicPrincipalPart.f n = 𝟙 _ := by
  refine M.cyclic_hom_ext (n := n - 2) fun i ↦ ?_
  rw [cyclicι_principalPartι_assoc, toPeriodicCyclic_f_periodicCyclicPrincipalPart_f,
    periodicCyclicStageιZero_principalPart_f]
  simp

private lemma stageRegularPart_add_principalPart (n : ℤ) (r : ℕ) :
    M.stageRegularPart n r ≫ M.negativeCyclicToPeriodicCyclic.f n +
      M.stagePrincipalPartf n r ≫ M.principalPartι n =
        (M.toPeriodicCyclic r).f n := by
  induction r with
  | zero => simp [stageRegularPart, stagePrincipalPartf, ← HomologicalComplex.comp_f]
  | succ r ih =>
    rw [stagePrincipalPartf_succ, stageRegularPart, Preadditive.add_comp,
      Category.assoc, Category.assoc, ← add_assoc, ← Preadditive.comp_add, ih,
      ← M.periodicCyclicStageInclusion_comp_toPeriodicCyclic r, HomologicalComplex.comp_f]
    conv_rhs => rw [← Category.id_comp ((M.toPeriodicCyclic (r + 1)).f n),
      ← periodicCyclicStageTail_inclusion_add_π_ιZero]
    simp

/-- In each degree, the short complex `CC⁻(M) ⟶ CP(M) ⟶ CC(M)[2]` is split: a Laurent series is the
sum of its regular part and its principal part. The two maps of the splitting need not
commute with the differentials. -/
noncomputable def normShortComplexSplitting (n : ℤ) :
    (M.normShortComplex.map (HomologicalComplex.eval C _ n)).Splitting where
  r := M.periodicCyclicRegularPart n
  s := M.principalPartι n
  f_r := M.negativeCyclicToPeriodicCyclic_f_periodicCyclicRegularPart n
  s_g := M.principalPartι_principalPart n
  id := M.periodicCyclicX_hom_ext fun r ↦ by
    simp only [ShortComplex.map_X₂, ShortComplex.map_f, ShortComplex.map_g,
      HomologicalComplex.eval_obj, HomologicalComplex.eval_map]
    rw [Preadditive.comp_add, periodicCyclicRegularPart,
      toPeriodicCyclic_f_periodicCyclicXDesc_assoc,
      toPeriodicCyclic_f_periodicCyclicPrincipalPart_f_assoc, Category.comp_id,
      periodicCyclicStagePrincipalPart_f, stageRegularPart_add_principalPart]

/-- The retraction of the splitting is the regular part. -/
@[simp]
lemma normShortComplexSplitting_r (n : ℤ) :
    (M.normShortComplexSplitting n).r = M.periodicCyclicRegularPart n := by
  rw [normShortComplexSplitting]

private lemma normShortComplexSplitting_s (n : ℤ) :
    (M.normShortComplexSplitting n).s = M.principalPartι n := by
  rw [normShortComplexSplitting]

/-- The section `CC(M)_{n - 2} ⟶ CP(M)_n` of the splitting sends the column of `u ^ (-i)` to the
coefficient of `u ^ (-(i + 1))`, the lowest one of the stage `i + 1`. -/
@[reassoc (attr := simp)]
lemma cyclicι_normShortComplexSplitting_s (n : ℤ) (i : ℕ) :
    M.cyclicι (n - 2) i ≫ (M.normShortComplexSplitting n).s =
      (M.complex.XIsoOfEq (by push_cast; omega)).hom ≫
        M.periodicCyclicStageιZero (i + 1) n ≫ (M.toPeriodicCyclic (i + 1)).f n := by
  rw [normShortComplexSplitting_s, cyclicι_principalPartι]

/-- The differential of a principal part, regarded as a Laurent series by the section of the
splitting, is the differential of `CC(M)` up to `B` applied to the coefficient of `u ^ (-1)`, which
lands in the coefficient of `u ^ 0`. -/
@[reassoc]
lemma normShortComplexSplitting_s_d (n m : ℤ) :
    (M.normShortComplexSplitting n).s ≫ M.periodicCyclic.d n m =
      (M.cyclic.d (n - 2) (m - 2) ≫ (M.normShortComplexSplitting m).s :
          M.cyclic.X (n - 2) ⟶ M.periodicCyclic.X m) +
        M.cyclicπZero (n - 2) ≫ M.B (n - 2) m ≫ M.negativeCyclicιZero m ≫
          M.negativeCyclicToPeriodicCyclic.f m := by
  rw [normShortComplexSplitting_s, normShortComplexSplitting_s]
  refine M.cyclic_hom_ext (n := n - 2) fun i ↦ ?_
  have h (r : ℕ) : (M.periodicCyclicStageInclusion r).f m ≫ (M.toPeriodicCyclic (r + 1)).f m =
      (M.toPeriodicCyclic r).f m :=
    HomologicalComplex.congr_hom (M.periodicCyclicStageInclusion_comp_toPeriodicCyclic r) m
  rw [cyclicι_principalPartι_assoc, HomologicalComplex.Hom.comm,
    periodicCyclicStageιZero_d_assoc, Preadditive.comp_add,
    negativeCyclicιZero_negativeCyclicToPeriodicCyclic_f]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, h]
  rcases i with _ | i
  · simp only [cyclicι_d_zero_assoc, cyclicι_principalPartι, cyclicι_cyclicπZero_zero_assoc,
      HomologicalComplex.XIsoOfEq_hom_comp_d_assoc, HomologicalComplex.d_comp_XIsoOfEq_hom_assoc,
      XIsoOfEq_hom_comp_B_assoc, B_comp_XIsoOfEq_hom_assoc]
  · simp only [cyclicι_d_succ_assoc, cyclicι_principalPartι, cyclicι_cyclicπZero_succ_assoc,
      Preadditive.add_comp, Category.assoc, zero_comp, add_zero,
      HomologicalComplex.XIsoOfEq_hom_comp_d_assoc, HomologicalComplex.d_comp_XIsoOfEq_hom_assoc,
      XIsoOfEq_hom_comp_B_assoc, B_comp_XIsoOfEq_hom_assoc]

/-- A cycle of `CC(M)_{n - 2}`, regarded as a principal part in `CP(M)_n`, has boundary `B z_0` in
the coefficient of `u ^ 0`. -/
private lemma comp_principalPartι_d {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X (n - 2))
    (hz : z ≫ M.cyclic.d (n - 2) (n - 2 - 1) = 0) :
    (z ≫ M.principalPartι n) ≫ M.periodicCyclic.d n (n - 1) =
      (z ≫ M.cyclicπZero (n - 2) ≫ M.B (n - 2) (n - 1) ≫ M.negativeCyclicιZero (n - 1)) ≫
        M.negativeCyclicToPeriodicCyclic.f (n - 1) := by
  have hz' : z ≫ M.cyclic.d (n - 2) (n - 1 - 2) = 0 := by
    rwa [show n - 1 - 2 = n - 2 - 1 by omega]
  rw [← normShortComplexSplitting_s, Category.assoc, normShortComplexSplitting_s_d,
    Preadditive.comp_add, reassoc_of% hz', zero_comp, zero_add]
  simp only [Category.assoc]

/-- For a cycle `z` of `CP(M)_n`, its principal part is a cycle of `CC(M)_{n - 2}`. -/
lemma comp_periodicCyclicPrincipalPart_f_d_eq_zero {n : ℤ} {A : C}
    (z : A ⟶ M.periodicCyclic.X n) (hz : z ≫ M.periodicCyclic.d n (n - 1) = 0) :
    (z ≫ M.periodicCyclicPrincipalPart.f n) ≫ M.cyclic.d (n - 2) (n - 3) = 0 :=
  M.comp_f_cyclicShiftTwo_d_eq_zero M.periodicCyclicPrincipalPart z hz

end Preadditive

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [HasProductsOfShape ℕ C] [HasColimitsOfShape ℕ C] [HasCoproductsOfShape ℕ C]
  (M : MixedComplex C)

/-- The map `HP_n(M) ⟶ HC_{n - 2}(M)` induced by the principal part of Laurent series, through the
identification of the homology of `CC(M)[2]` in degree `n` with `HC_{n - 2}(M)`. -/
noncomputable def periodicCyclicHomologyPrincipalPart (n : ℤ) :
    M.periodicCyclic.homology n ⟶ M.cyclic.homology (n - 2) :=
  HomologicalComplex.homologyMap M.periodicCyclicPrincipalPart n ≫
    (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm).hom

/-- The map `HP_n(M) ⟶ HC_{n - 2}(M)` is the map induced by the principal part on homology,
followed by the identification of the homology of `CC(M)[2]` in degree `n` with `HC_{n - 2}(M)`. -/
lemma periodicCyclicHomologyPrincipalPart_def (n : ℤ) :
    M.periodicCyclicHomologyPrincipalPart n =
      HomologicalComplex.homologyMap M.periodicCyclicPrincipalPart n ≫
        (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm).hom := by
  rw [periodicCyclicHomologyPrincipalPart]

@[reassoc (attr := simp)]
lemma homologyMap_negativeCyclicToPeriodicCyclic_principalPart (n : ℤ) :
    HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n ≫
      M.periodicCyclicHomologyPrincipalPart n = 0 := by
  simp [periodicCyclicHomologyPrincipalPart, ← HomologicalComplex.homologyMap_comp_assoc]

/-- The map `HP_n(M) ⟶ HC_{n - 2}(M)` sends the class of a cycle to the class of its principal
part. -/
@[reassoc]
theorem liftCycles_homologyπ_periodicCyclicHomologyPrincipalPart {n : ℤ} {A : C}
    (z : A ⟶ M.periodicCyclic.X n) (hz : z ≫ M.periodicCyclic.d n (n - 1) = 0) :
    M.periodicCyclic.liftCycles z (n - 1) (by simp) hz ≫ M.periodicCyclic.homologyπ n ≫
        M.periodicCyclicHomologyPrincipalPart n =
      M.cyclic.liftCycles (z ≫ M.periodicCyclicPrincipalPart.f n) (n - 3) (by simp; omega)
          (M.comp_periodicCyclicPrincipalPart_f_d_eq_zero z hz) ≫
        M.cyclic.homologyπ (n - 2) := by
  rw [periodicCyclicHomologyPrincipalPart, liftCycles_homologyπ_homologyMap_cyclicShiftTwo]

/-- The map `HP_n(M) ⟶ HC_{n - 2}(M)` takes multiplication by `u` to the map `S` of Connes' `SBI`
sequence. -/
@[reassoc]
theorem periodicCyclicHomologyU_principalPart (n : ℤ) :
    M.periodicCyclicHomologyU n ≫ M.periodicCyclicHomologyPrincipalPart (n - 2) =
      M.periodicCyclicHomologyPrincipalPart n ≫ M.cyclicHomologyS (n - 2) := by
  refine HomologicalComplex.homology_hom_ext_liftCycles (j := n - 1) (by simp) fun z hz ↦ ?_
  have h {m : ℤ} (hm : n = m) (h' : m - 2 = n - 2) :
      (M.periodicCyclic.XIsoOfEq hm).hom ≫ M.periodicCyclicPrincipalPart.f m ≫
        (M.cyclic.XIsoOfEq h').hom = M.periodicCyclicPrincipalPart.f n := by
    subst hm
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    -- the terms `CC(M)[2]_n` and `CC(M)_{n - 2}` agree by definition, and so do their identities
    exact Category.comp_id (M.periodicCyclicPrincipalPart.f n)
  rw [liftCycles_homologyπ_periodicCyclicHomologyU_assoc,
    liftCycles_homologyπ_periodicCyclicHomologyPrincipalPart_assoc,
    HomologicalComplex.liftCycles_eq_liftCycles (K := M.periodicCyclic) (j' := n - 2 - 1) rfl _
      (by simp),
    liftCycles_homologyπ_periodicCyclicHomologyPrincipalPart,
    HomologicalComplex.liftCycles_eq_liftCycles (K := M.cyclic) (i := n - 2) (j' := n - 2 - 1) rfl _
      (by simp),
    liftCycles_homologyπ_cyclicHomologyS]
  congr 2
  simp [periodicCyclicU_f_periodicCyclicPrincipalPart_f, reassoc_of% h]

variable {M} {N : MixedComplex C}

/-- The map `HP_n(M) ⟶ HC_{n - 2}(M)` is natural in `M`. -/
@[reassoc]
theorem periodicCyclicHomologyPrincipalPart_naturality (f : M ⟶ N) (n : ℤ) :
    M.periodicCyclicHomologyPrincipalPart n ≫
        HomologicalComplex.homologyMap (cyclicMap f) (n - 2) =
      HomologicalComplex.homologyMap (periodicCyclicMap f) n ≫
        N.periodicCyclicHomologyPrincipalPart n := by
  rw [periodicCyclicHomologyPrincipalPart, periodicCyclicHomologyPrincipalPart, Category.assoc,
    ← ChainComplex.homologyMap_restrictionMap_restrictionAddHomologyIso_hom,
    ← HomologicalComplex.homologyMap_comp_assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    periodicCyclicPrincipalPart_naturality]

end Homology

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProductsOfShape ℕ C]
  [HasColimitsOfShape ℕ C] [HasCoproductsOfShape ℕ C] (M : MixedComplex C)

/-- The short complex `0 ⟶ CC⁻(M) ⟶ CP(M) ⟶ CC(M)[2] ⟶ 0` is short exact. -/
lemma normShortComplex_shortExact : M.normShortComplex.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (M.normShortComplexSplitting n).shortExact

/-- The **norm map** `HC_m(M) ⟶ HC⁻_n(M)` for `n = m + 1`. -/
noncomputable def cyclicHomologyNorm (m n : ℤ) (h : m + 1 = n) :
    M.cyclic.homology m ⟶ M.negativeCyclic.homology n :=
  (M.cyclic.restrictionAddHomologyIso (-2) (m + 2) m (by omega)).inv ≫
    M.normShortComplex_shortExact.δ (m + 2) n (by simp; omega)

/-- The norm map is the connecting map of the short exact sequence
`0 ⟶ CC⁻(M) ⟶ CP(M) ⟶ CC(M)[2] ⟶ 0` out of degree `k = m + 2`, through the identification of
`HC_m(M)` with the homology of `CC(M)[2]` in that degree. -/
lemma cyclicHomologyNorm_eq_δ {m n k : ℤ} (h : m + 1 = n) (hk : k + -2 = m) :
    M.cyclicHomologyNorm m n h =
      (M.cyclic.restrictionAddHomologyIso (-2) k m hk).inv ≫
        M.normShortComplex_shortExact.δ k n (by simp; omega) := by
  obtain rfl : k = m + 2 := by omega
  rw [cyclicHomologyNorm]

@[reassoc (attr := simp)]
lemma periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm (n : ℤ) :
    M.periodicCyclicHomologyPrincipalPart n ≫
      M.cyclicHomologyNorm (n - 2) (n - 1) (by omega) = 0 := by
  rw [M.cyclicHomologyNorm_eq_δ _ (sub_eq_add_neg n 2).symm, periodicCyclicHomologyPrincipalPart,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact M.normShortComplex_shortExact.comp_δ n (n - 1) (by simp)

@[reassoc (attr := simp)]
lemma cyclicHomologyNorm_homologyMap_negativeCyclicToPeriodicCyclic (m n : ℤ) (h : m + 1 = n) :
    M.cyclicHomologyNorm m n h ≫
      HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n = 0 := by
  rw [cyclicHomologyNorm, Category.assoc, M.normShortComplex_shortExact.δ_comp, comp_zero]

/-- Exactness of the norm sequence at `HP_n(M)`: `HC⁻_n(M) ⟶ HP_n(M) ⟶ HC_{n - 2}(M)`. -/
lemma exact_homologyMap_negativeCyclicToPeriodicCyclic_principalPart (n : ℤ) :
    (ShortComplex.mk _ _
      (M.homologyMap_negativeCyclicToPeriodicCyclic_principalPart n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (M.normShortComplex_shortExact.homology_exact₂ n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm) (by simp)
    (by simp [periodicCyclicHomologyPrincipalPart])

/-- Exactness of the norm sequence at `HC_{n - 2}(M)`:
`HP_n(M) ⟶ HC_{n - 2}(M) ⟶ HC⁻_{n - 1}(M)`. -/
lemma exact_periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm (n : ℤ) :
    (ShortComplex.mk _ _
      (M.periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.normShortComplex_shortExact.homology_exact₃ n (n - 1) (by simp))
  exact ShortComplex.isoMk (Iso.refl _)
    (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm) (Iso.refl _)
    (by simp [periodicCyclicHomologyPrincipalPart])
    (by simp [M.cyclicHomologyNorm_eq_δ _ (sub_eq_add_neg n 2).symm])

/-- Exactness of the norm sequence at `HC⁻_n(M)`: `HC_m(M) ⟶ HC⁻_n(M) ⟶ HP_n(M)`, where
`n = m + 1`. -/
lemma exact_cyclicHomologyNorm_homologyMap_negativeCyclicToPeriodicCyclic (m n : ℤ)
    (h : m + 1 = n) :
    (ShortComplex.mk _ _
      (M.cyclicHomologyNorm_homologyMap_negativeCyclicToPeriodicCyclic m n h)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.normShortComplex_shortExact.homology_exact₁ (m + 2) n (by simp; omega))
  exact ShortComplex.isoMk
    (M.cyclic.restrictionAddHomologyIso (-2) (m + 2) m (by omega)) (Iso.refl _) (Iso.refl _)
    (by simp [cyclicHomologyNorm]) (by simp)

/-- The norm map `HC_m(M) ⟶ HC⁻_n(M)` is induced by Connes' operator: it sends the class of a cycle
`z` of `CC(M)_m` to the class of the family with `u ^ 0`-coefficient `B z_0` and all other
coefficients zero, where `z_0` is the `u ^ 0`-component of `z`. -/
@[reassoc]
theorem liftCycles_homologyπ_cyclicHomologyNorm {m n : ℤ} (h : m + 1 = n) {A : C}
    (z : A ⟶ M.cyclic.X m) (hz : z ≫ M.cyclic.d m (m - 1) = 0) :
    M.cyclic.liftCycles z (m - 1) (by simp) hz ≫ M.cyclic.homologyπ m ≫
        M.cyclicHomologyNorm m n h =
      M.negativeCyclic.liftCycles (z ≫ M.cyclicπZero m ≫ M.B m n ≫ M.negativeCyclicιZero n)
          (n - 1) (by simp) (M.comp_cyclicπZero_B_negativeCyclicιZero_d_eq_zero n z hz) ≫
        M.negativeCyclic.homologyπ n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k - 2 := ⟨m + 2, by omega⟩
  obtain rfl : n = k - 1 := by omega
  -- `z`, regarded as a principal part, lifts `z` to `CP(M)`, and its boundary is `B z_0` in the
  -- coefficient of `u ^ 0`
  rw [M.cyclicHomologyNorm_eq_δ h (sub_eq_add_neg k 2).symm,
    ChainComplex.liftCycles_homologyπ_restrictionAddHomologyIso_inv_assoc
      _ _ _ z (k - 1) (k - 2 - 1) (by simp) (by simp) hz]
  -- the degree `k` term of `CC(M)[2]` is `CC(M)_{k - 2}` by definition, so the transport between
  -- them is the identity
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact M.normShortComplex_shortExact.δ_eq k (k - 1) (by simp) z _ (z ≫ M.principalPartι k)
    (by simp) _ (M.comp_principalPartι_d z hz).symm (k - 1 - 1) (by simp)

/-- The composite `HH_{n - 1}(M) ⟶ HC_{n - 1}(M) ⟶ HC⁻_n(M)` of the map `I` of Connes' `SBI`
sequence and the norm map is the connecting map `B` of the sequence for negative cyclic
homology. -/
@[reassoc]
theorem homologyMap_toCyclic_cyclicHomologyNorm (n : ℤ) :
    HomologicalComplex.homologyMap M.toCyclic (n - 1) ≫
      M.cyclicHomologyNorm (n - 1) n (by omega) = M.negativeCyclicHomologyB n := by
  refine HomologicalComplex.homology_hom_ext_liftCycles (j := n - 2) (by simp; omega) fun x hx ↦ ?_
  rw [liftCycles_homologyπ_negativeCyclicHomologyB, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    HomologicalComplex.liftCycles_eq_liftCycles rfl _ (by simp : _ = n - 1 - 1),
    liftCycles_homologyπ_cyclicHomologyNorm]
  congr 2
  simp

/-- The composite `HC_{n - 2}(M) ⟶ HC⁻_{n - 1}(M) ⟶ HH_{n - 1}(M)` of the norm map and the
projection onto the `u ^ 0`-coefficient is the map `B` of Connes' `SBI` sequence. -/
@[reassoc]
theorem cyclicHomologyNorm_homologyMap_fromNegativeCyclic (n : ℤ) :
    M.cyclicHomologyNorm (n - 2) (n - 1) (by omega) ≫
      HomologicalComplex.homologyMap M.fromNegativeCyclic (n - 1) = M.cyclicHomologyB n := by
  refine HomologicalComplex.homology_hom_ext_liftCycles (j := n - 3) (by simp; omega) fun z hz ↦ ?_
  rw [liftCycles_homologyπ_cyclicHomologyB,
    HomologicalComplex.liftCycles_eq_liftCycles rfl _ (by simp : _ = n - 2 - 1),
    liftCycles_homologyπ_cyclicHomologyNorm_assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    HomologicalComplex.liftCycles_eq_liftCycles _ _ (by simp; omega : _ = n - 2)]
  simp

/-- The norm map takes the map `S` of Connes' `SBI` sequence to multiplication by `u`. -/
@[reassoc]
theorem cyclicHomologyS_cyclicHomologyNorm (m n : ℤ) (h : m + 1 = n) :
    M.cyclicHomologyS m ≫ M.cyclicHomologyNorm (m - 2) (n - 2) (by omega) =
      M.cyclicHomologyNorm m n h ≫ M.negativeCyclicHomologyU n := by
  refine HomologicalComplex.homology_hom_ext_liftCycles (j := m - 1) (by simp) fun z hz ↦ ?_
  -- the two cycles differ by the boundary of the `u ^ 0`-component of `z`, in the coefficient of
  -- `u ^ 0`
  have hz' : z ≫ M.cyclicπZero m ≫ M.complex.d m (n - 2) +
      z ≫ M.cyclicS.f m ≫ M.cyclicπZero (m - 2) ≫ M.B (m - 2) (n - 2) = 0 := by
    rw [← Preadditive.comp_add, ← cyclic_d_cyclicπZero, show n - 2 = m - 1 by omega,
      reassoc_of% hz, zero_comp]
  have hb := eq_neg_of_add_eq_zero_left hz'
  rw [liftCycles_homologyπ_cyclicHomologyS_assoc,
    HomologicalComplex.liftCycles_eq_liftCycles (K := M.cyclic) (i := m - 2) (j' := m - 2 - 1) rfl _
      (by simp),
    liftCycles_homologyπ_cyclicHomologyNorm, liftCycles_homologyπ_cyclicHomologyNorm_assoc,
    liftCycles_homologyπ_negativeCyclicHomologyU]
  refine (HomologicalComplex.liftCycles_homologyπ_eq_of_eq_add
    (z ≫ M.cyclicπZero m ≫ M.negativeCyclicιZero m) ?_ _ _ _ _).symm
  simp only [Category.assoc, negativeCyclicιZero_d, Preadditive.comp_add,
    negativeCyclicιZero_XIsoOfEq_hom_assoc, B_comp_XIsoOfEq_hom_assoc, reassoc_of% hb,
    Preadditive.neg_comp]
  abel

variable {M} {N : MixedComplex C}

/-- The norm map is natural in `M`. -/
@[reassoc]
theorem cyclicHomologyNorm_naturality (f : M ⟶ N) (m n : ℤ) (h : m + 1 = n) :
    M.cyclicHomologyNorm m n h ≫ HomologicalComplex.homologyMap (negativeCyclicMap f) n =
      HomologicalComplex.homologyMap (cyclicMap f) m ≫ N.cyclicHomologyNorm m n h := by
  have h' := HomologicalComplex.HomologySequence.δ_naturality
    (ShortComplex.homMk (S₁ := M.normShortComplex) (S₂ := N.normShortComplex)
      (negativeCyclicMap f) (periodicCyclicMap f)
      (HomologicalComplex.restrictionMap (cyclicMap f) _)
      (negativeCyclicToPeriodicCyclic_naturality f) (periodicCyclicPrincipalPart_naturality f))
    M.normShortComplex_shortExact N.normShortComplex_shortExact (m + 2) n (by simp; omega)
  rw [ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃] at h'
  rw [cyclicHomologyNorm, cyclicHomologyNorm, Category.assoc, h',
    ChainComplex.homologyMap_restrictionAddHomologyIso_inv_assoc]

variable (M)

/-- If `HC_{n - 1}(M)` and `HC_{n - 2}(M)` vanish, the canonical map `HC⁻_n(M) ⟶ HP_n(M)` is an
isomorphism. -/
lemma isIso_homologyMap_negativeCyclicToPeriodicCyclic {n : ℤ}
    (h₁ : IsZero (M.cyclic.homology (n - 1))) (h₂ : IsZero (M.cyclic.homology (n - 2))) :
    IsIso (HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n) :=
  have := (M.exact_cyclicHomologyNorm_homologyMap_negativeCyclicToPeriodicCyclic (n - 1) n
    (by omega)).mono_g (h₁.eq_of_src _ _)
  have := (M.exact_homologyMap_negativeCyclicToPeriodicCyclic_principalPart n).epi_f
    (h₂.eq_of_tgt _ _)
  isIso_of_mono_of_epi _

/-- If `M` vanishes in degrees below `a`, the canonical map `HC⁻_n(M) ⟶ HP_n(M)` is an isomorphism
for `n ≤ a`. -/
lemma isIso_homologyMap_negativeCyclicToPeriodicCyclic_of_isZero {a : ℤ}
    (hM : ∀ i < a, IsZero (M.complex.X i)) {n : ℤ} (hn : n ≤ a) :
    IsIso (HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n) :=
  M.isIso_homologyMap_negativeCyclicToPeriodicCyclic
    (ShortComplex.isZero_homology_of_isZero_X₂ _ (M.isZero_cyclic_X fun _ ↦ hM _ (by omega)))
    (ShortComplex.isZero_homology_of_isZero_X₂ _ (M.isZero_cyclic_X fun _ ↦ hM _ (by omega)))

/-- If `HC⁻_n(M)` and `HC⁻_{n - 1}(M)` vanish, the map `HP_n(M) ⟶ HC_{n - 2}(M)` is an
isomorphism. -/
lemma isIso_periodicCyclicHomologyPrincipalPart {n : ℤ}
    (h₁ : IsZero (M.negativeCyclic.homology n))
    (h₂ : IsZero (M.negativeCyclic.homology (n - 1))) :
    IsIso (M.periodicCyclicHomologyPrincipalPart n) :=
  have := (M.exact_homologyMap_negativeCyclicToPeriodicCyclic_principalPart n).mono_g
    (h₁.eq_of_src _ _)
  have := (M.exact_periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm n).epi_f
    (h₂.eq_of_tgt _ _)
  isIso_of_mono_of_epi _

/-- If `M` vanishes in degrees above `N`, the map `HP_n(M) ⟶ HC_{n - 2}(M)` is an isomorphism for
`n ≥ N + 2`. -/
lemma isIso_periodicCyclicHomologyPrincipalPart_of_isZero {N : ℤ}
    (hM : ∀ i > N, IsZero (M.complex.X i)) {n : ℤ} (hn : N + 2 ≤ n) :
    IsIso (M.periodicCyclicHomologyPrincipalPart n) :=
  M.isIso_periodicCyclicHomologyPrincipalPart
    (ShortComplex.isZero_homology_of_isZero_X₂ _
      (M.isZero_negativeCyclic_X fun i ↦ hM _ (by omega)))
    (ShortComplex.isZero_homology_of_isZero_X₂ _
      (M.isZero_negativeCyclic_X fun i ↦ hM _ (by omega)))

/-- If `HP_{m + 2}(M)` and `HP_n(M)` vanish, where `n = m + 1`, the norm map
`HC_m(M) ⟶ HC⁻_n(M)` is an isomorphism. -/
lemma isIso_cyclicHomologyNorm {m n : ℤ} (h : m + 1 = n)
    (h₁ : IsZero (M.periodicCyclic.homology (m + 2)))
    (h₂ : IsZero (M.periodicCyclic.homology n)) :
    IsIso (M.cyclicHomologyNorm m n h) := by
  have := M.normShortComplex_shortExact.isIso_δ (m + 2) n (by simp; omega) h₁ h₂
  rw [cyclicHomologyNorm]
  infer_instance

end Abelian

end MixedComplex

end TauCeti
