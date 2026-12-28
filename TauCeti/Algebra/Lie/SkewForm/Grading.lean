/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Span
public import TauCeti.Algebra.Lie.Graded.Ray.Abelian
public import TauCeti.Algebra.Lie.Graded.Subalgebra
public import TauCeti.Algebra.Lie.Graded.Supported
public import TauCeti.Algebra.Lie.SkewForm.Basic

/-!
# Positive gradings and abelian rays of skew Lie algebras

The skew Lie algebra has one homogeneous generator in each exponent degree.
Restricting to the nonzero degrees of a positive monoid gives a positively graded
Lie algebra via `TauCeti.supportedLieSubalgebra` and `LieSubalgebra.gradedLieAlgebra`.
Its supported-ray subalgebras are abelian (`TauCeti.IsAbelianRays`), including when
the ambient primitive vector lies outside the positive monoid.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1, arXiv:1411.1394v2.
* M. Kontsevich and Y. Soibelman, *Stability structures, motivic Donaldson–Thomas invariants
  and cluster transformations*, arXiv:0811.2435v2; *Wall-crossing structures in Donaldson–Thomas
  invariants, integrable systems and mirror symmetry*, arXiv:1303.3253v2.

Adapted from `Mei/Algebra/Lie/Skew/Grading.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

namespace TauCeti.SkewLieAlgebra

variable {R Γ : Type*} [CommRing R] [AddCommGroup Γ]
  (β : Γ →ₗ[ℤ] Γ →ₗ[ℤ] R) (hβ : β.IsAlt)

/-- The exponent-`n` piece of the skew Lie algebra. -/
def grading (n : Γ) : Submodule R (SkewLieAlgebra β hβ) :=
  LinearMap.range (single β hβ n)

/-- Each exponent piece is the range of its homogeneous inclusion. -/
theorem grading_def : grading β hβ = fun n => LinearMap.range (single β hβ n) := (rfl)

/-- Homogeneous elements are scalar multiples of the corresponding generator. -/
theorem mem_grading_iff (n : Γ) (x : SkewLieAlgebra β hβ) :
    x ∈ grading β hβ n ↔ ∃ r, single β hβ n r = x := Iff.rfl

/-- Every homogeneous skew generator belongs to its exponent piece. -/
@[simp]
theorem single_mem_grading (n : Γ) (r : R) : single β hβ n r ∈ grading β hβ n :=
  ⟨r, rfl⟩

instance : SetLike.GradedBracket (grading β hβ) (grading β hβ) where
  bracket_mem := by
    rintro n m x y ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨_, (single_lie_single β hβ n m r s).symm⟩

/-- The skew generators give an internal exponent grading compatible with the bracket. -/
instance [DecidableEq Γ] : GradedLieAlgebra (grading β hβ) where
  toDecomposition := by
    apply DirectSum.IsInternal.chooseDecomposition
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · simpa only [grading_def, single_def, LinearMap.range_comp] using
        ((toFinsupp β hβ).symm.toLinearMap.iSupIndep_map
          (toFinsupp β hβ).symm.injective (iSupIndep_range_lsingle Γ R R))
    · simp only [grading_def, single_def, LinearMap.range_comp, ← Submodule.map_iSup,
        Finsupp.iSup_lsingle_range]
      simp [LinearMap.range_eq_top.mpr (toFinsupp β hβ).symm.surjective]
  toGradedBracket := inferInstance

/-- Homogeneous projection extracts the exponent coefficient. -/
@[simp]
theorem decompose_grading [DecidableEq Γ] (x : SkewLieAlgebra β hβ) (n : Γ) :
    (DirectSum.decompose (grading β hβ) x n : SkewLieAlgebra β hβ) =
      single β hβ n (toFinsupp β hβ x n) := by
  induction x using induction_on β hβ with
  | h0 => simp
  | hs m r =>
    have hm : single β hβ m r ∈ grading β hβ m := ⟨r, rfl⟩
    by_cases h : m = n
    · subst m; simp [DirectSum.decompose_of_mem_same _ hm]
    · simp [DirectSum.decompose_of_mem_ne _ hm h, Finsupp.single_eq_of_ne (Ne.symm h)]
  | ha x y hx hy => simp [hx, hy]

variable (d : PositiveDegrees Γ)

/-- Every supported ray of the skew Lie algebra is abelian. -/
instance : IsAbelianRays d (grading β hβ) := by
  apply (isAbelianRays_iff (ℒ := grading β hβ)).mpr
  intro w n m hn hm x hx y hy
  obtain ⟨_, a, _, rfl⟩ := SupportedRay.mem_rayDegrees.mp hn
  obtain ⟨_, b, _, rfl⟩ := SupportedRay.mem_rayDegrees.mp hm
  obtain ⟨r, rfl⟩ := (mem_grading_iff β hβ _ x).mp hx
  obtain ⟨s, rfl⟩ := (mem_grading_iff β hβ _ y).mp hy
  exact single_zsmul_lie_single_zsmul β hβ w.generator a b r s

/-- The skew Lie algebra supported on the nonzero degrees of a positive monoid. -/
def positiveLieAlgebra : LieSubalgebra R (SkewLieAlgebra β hβ) :=
  supportedLieSubalgebra (grading β hβ) (d.positiveSupport)

/-- The positive skew algebra is supported on the nonzero allowed degrees. -/
theorem positiveLieAlgebra_def : positiveLieAlgebra β hβ d =
    supportedLieSubalgebra (grading β hβ) (d.positiveSupport) := (rfl)

/-- Positive support is exactly the vanishing of coefficients at zero and outside
the chosen monoid. -/
@[simp]
theorem mem_positiveLieAlgebra_iff (x : SkewLieAlgebra β hβ) :
    x ∈ positiveLieAlgebra β hβ d ↔
      ∀ n, n ∉ d.monoid ∨ n = 0 → toFinsupp β hβ x n = 0 := by
  classical
  rw [positiveLieAlgebra, mem_supportedLieSubalgebra_iff]
  simp only [decompose_grading, PositiveDegrees.mem_positiveSupport, not_and_or,
    not_not, single_eq_zero]

/-- A homogeneous generator of nonzero allowed degree lies in the positive skew Lie algebra. -/
theorem single_mem_positiveLieAlgebra {n : Γ} (hn : n ∈ d.monoid) (hn0 : n ≠ 0) (r : R) :
    single β hβ n r ∈ positiveLieAlgebra β hβ d := by
  refine le_supportedLieSubalgebra (grading β hβ) ?_ (single_mem_grading β hβ n r)
  exact (d.mem_positiveSupport).mpr ⟨hn, hn0⟩

/-- Positive support is preserved by homogeneous projection. -/
theorem isHomogeneous_positiveLieAlgebra [DecidableEq Γ] :
    DirectSum.SetLike.IsHomogeneous (grading β hβ) (positiveLieAlgebra β hβ d) := by
  unfold positiveLieAlgebra
  exact isHomogeneous_supportedLieSubalgebra (grading β hβ) _

/-- The positive skew algebra inherits the exponent pieces by inclusion. -/
def positiveGrading (n : Γ) : Submodule R (positiveLieAlgebra β hβ d) :=
  (grading β hβ n).comap (positiveLieAlgebra β hβ d).incl.toLinearMap

/-- The positive pieces are the preimages of the ambient exponent pieces. -/
theorem positiveGrading_def : positiveGrading β hβ d = fun n =>
    (grading β hβ n).comap (positiveLieAlgebra β hβ d).incl.toLinearMap := (rfl)

/-- Homogeneous membership in the positive skew algebra is ambient homogeneous membership. -/
@[simp]
theorem mem_positiveGrading_iff (n : Γ) (x : positiveLieAlgebra β hβ d) :
    x ∈ positiveGrading β hβ d n ↔ x.val ∈ grading β hβ n := Iff.rfl

instance : SetLike.GradedBracket (positiveGrading β hβ d) (positiveGrading β hβ d) :=
  inferInstanceAs (SetLike.GradedBracket
    (fun n => (grading β hβ n).comap (positiveLieAlgebra β hβ d).incl.toLinearMap)
    (fun n => (grading β hβ n).comap (positiveLieAlgebra β hβ d).incl.toLinearMap))

/-- Restriction to positive support retains the internal direct-sum decomposition. -/
instance [DecidableEq Γ] : GradedLieAlgebra (positiveGrading β hβ d) :=
  letI := (positiveLieAlgebra β hβ d).gradedLieAlgebra (grading β hβ)
    (isHomogeneous_positiveLieAlgebra β hβ d)
  inferInstanceAs (GradedLieAlgebra
    (fun n => (grading β hβ n).comap (positiveLieAlgebra β hβ d).incl.toLinearMap))

/-- The restricted pieces vanish at zero and outside the positive monoid. -/
instance : IsPositiveGrading d (positiveGrading β hβ d) where
  eq_bot n hn := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨r, hr⟩ := (mem_grading_iff β hβ n x.val).mp
      ((mem_positiveGrading_iff β hβ d n x).mp hx)
    have hc := (mem_positiveLieAlgebra_iff β hβ d x.val).mp x.property n hn
    have hr0 : r = 0 := by simpa [← hr] using hc
    apply Subtype.ext
    simp [← hr, hr0]

/-- Restricting to the positive algebra preserves the abelian-ray property. -/
instance : IsAbelianRays d (positiveGrading β hβ d) := by
  apply (isAbelianRays_iff (ℒ := positiveGrading β hβ d)).mpr
  intro w n m hn hm x hx y hy
  apply Subtype.ext
  exact (isAbelianRays_iff (ℒ := grading β hβ)).mp inferInstance w n m hn hm
    x.val ((mem_positiveGrading_iff β hβ d n x).mp hx)
    y.val ((mem_positiveGrading_iff β hβ d m y).mp hy)

end TauCeti.SkewLieAlgebra
