/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Arrangement
public import TauCeti.Geometry.ScatteringDiagram.KS.Basic
public import TauCeti.Algebra.Lie.Graded.Sign.Refinement

/-!
# Middle-factor labels on KS arrangements

At finite order the retained degrees determine a hyperplane arrangement. On the relative interior
of a wall, the signs of those degrees are constant. The middle BCH factor there gives a label
whose logarithm is orthogonal to the entire closed wall. Each coorienting degree is chosen from the
retained degrees defining the wall's hyperplane.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §§3.2 and 3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/Basic.lean` and
  `Mei/Geometry/ScatteringDiagram/KS/Sign.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open Set SignType

namespace TauCeti

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {k l : ℕ}

local notation "G" => BCHGroup (d.truncatedLie ℒ k)

namespace KSSpace

/-- A point of a KS space extracts three factors of a truncated group element
using the signs of its evaluation character. -/
def signFactor (g : G) (x : V) (t : SignType) : G :=
  (d.signFactorizationEquiv ℒ (s.evaluation x) k).symm g t

/-- The factor at a point is computed by sign factorization for its evaluation character. -/
theorem signFactor_def (g : G) (x : V) (t : SignType) :
    s.signFactor d ℒ g x t = ((d.signFactorizationEquiv ℒ (s.evaluation x) k).symm g t : G) :=
  (rfl)

/-- The factor at a point belongs to the subgroup for its sign and evaluation character. -/
theorem signFactor_mem (g : G) (x : V) (t : SignType) :
    s.signFactor d ℒ g x t ∈ d.truncatedSignSubgroup ℒ (s.evaluation x) k t := by
  rw [signFactor_def]
  exact ((d.signFactorizationEquiv ℒ (s.evaluation x) k).symm g t).property

/-- Multiplying the positive, zero and negative factors in that order recovers the element. -/
@[simp]
theorem signFactor_pos_mul_zero_mul_neg (g : G) (x : V) :
    s.signFactor d ℒ g x 1 * s.signFactor d ℒ g x 0 * s.signFactor d ℒ g x (-1) = g := by
  simpa only [signFactor_def, d.signFactorizationEquiv_apply, pos_eq_one, zero_eq_zero,
    neg_eq_neg_one] using
    (d.signFactorizationEquiv ℒ (s.evaluation x) k).apply_symm_apply g

/-- Extracting a factor of the identity gives the identity. -/
@[simp]
theorem signFactor_one (x : V) (t : SignType) : s.signFactor d ℒ (1 : G) x t = 1 := by
  simp [signFactor_def]

/-- Lowering the degree cutoff commutes with taking a factor at a fixed point. -/
@[simp]
theorem truncationMap_signFactor (hkl : k ≤ l) (g : BCHGroup (d.truncatedLie ℒ l))
    (x : V) (t : SignType) :
    BCHGroup.truncationMap d ℒ hkl (s.signFactor d ℒ g x t) =
      s.signFactor d ℒ (BCHGroup.truncationMap d ℒ hkl g) x t := by
  simp [signFactor_def]

/-- The three factors at a point depend only on the signs of the retained degrees. -/
theorem signFactor_eq_of_sign_eq (g : G) {x y : V}
    (hxy : ∀ n ∈ d.cutoff k \ {0}, sign (s.evaluation x n) = sign (s.evaluation y n))
    (t : SignType) : s.signFactor d ℒ g x t = s.signFactor d ℒ g y t :=
  d.signFactorizationEquiv_symm_eq_of_sign_eq ℒ g hxy t

/-- A cell's relative-interior points all give the same three factors. -/
theorem signFactor_eq_of_mem_intrinsicInterior {P : Set V}
    (hP : P ∈ (d.arrangementComplex h k).cells) {x y : V}
    (hx : x ∈ intrinsicInterior ℝ P) (hy : y ∈ intrinsicInterior ℝ P)
    (g : G) (t : SignType) :
    s.signFactor d ℒ g x t = s.signFactor d ℒ g y t := by
  apply s.signFactor_eq_of_sign_eq d ℒ g _ t
  intro n hn
  simpa only [s.evaluation_apply_eq_realCharacter] using
    d.sign_eq_of_mem_intrinsicInterior_arrangementComplex h hP hx hy hn

/-- The middle factor at a relative interior point labels the whole closed cell. -/
theorem signFactor_zero_mem_labelSubgroup {P : Set V}
    (hP : P ∈ (d.arrangementComplex h k).cells) {x : V}
    (hx : x ∈ intrinsicInterior ℝ P) (g : G) :
    s.signFactor d ℒ g x .zero ∈ s.labelSubgroup d ℒ P k := by
  apply (s.mem_labelSubgroup_iff d ℒ).mpr
  intro y hy n hny
  by_cases hn : d.truncatedGrading ℒ k n = ⊥
  · have hc := (DirectSum.decompose (d.truncatedGrading ℒ k)
      (BCHGroup.log (s.signFactor d ℒ g x .zero)) n).property
    exact (Submodule.mem_bot R).mp (le_of_eq hn hc)
  have hn' := d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒ hn
  have hxzero : s.evaluation x n ≠ 0 := by
    intro hz
    have hsub := (d.realCharacter_eq_zero_iff_subset_ker_of_mem_intrinsicInterior_arrangementComplex
      h hP hx hn').mp (by simpa only [s.evaluation_apply_eq_realCharacter] using hz)
    exact hny (by simpa only [s.evaluation_apply_eq_realCharacter] using
      LinearMap.mem_ker.mp (hsub hy))
  have hm := s.signFactor_mem d ℒ g x .zero
  rw [d.mem_truncatedSignSubgroup, mem_signSubalgebra_iff] at hm
  exact hm n (by simpa only [ne_eq, SignType.zero_eq_zero, sign_eq_zero_iff] using hxzero)

/-- At a point where every retained degree has sign `t`, the `t`-factor is the full element
and all other factors are identities. -/
theorem signFactor_of_forall_sign_eq (g : G) {x : V} {t : SignType}
    (hx : ∀ n ∈ d.cutoff k \ {0}, sign (s.evaluation x n) = t) (u : SignType) :
    s.signFactor d ℒ g x u = if u = t then g else 1 := by
  rw [KSSpace.signFactor_def]
  apply d.signFactorizationEquiv_symm_of_mem
  apply (d.mem_truncatedSignSubgroup ℒ (s.evaluation x)).mpr
  rw [signSubalgebra_eq_top_of_sign_eq _ _ _
    (fun n hn => hx n (d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒ hn))]
  exact LieSubalgebra.mem_top _

/-- At the origin every degree vanishes, so the middle sign factor is the full element and the
positive and negative factors are trivial. -/
theorem signFactor_zero_apply (a : G) (t : SignType) :
    s.signFactor d ℒ a 0 t = if t = 0 then a else 1 :=
  s.signFactor_of_forall_sign_eq d ℒ a (t := 0) (fun _ _ => by simp) t

/-- At the origin the middle sign factor is the entire element. -/
@[simp] theorem signFactor_zero_zero (a : G) : s.signFactor d ℒ a 0 0 = a := by
  simp [signFactor_zero_apply]

/-- At the origin the positive sign factor is trivial. -/
@[simp] theorem signFactor_zero_pos (a : G) : s.signFactor d ℒ a 0 1 = 1 := by
  simp [signFactor_zero_apply]

/-- At the origin the negative sign factor is trivial. -/
@[simp] theorem signFactor_zero_neg (a : G) : s.signFactor d ℒ a 0 (-1) = 1 := by
  simp [signFactor_zero_apply]

end KSSpace

namespace PositiveDegrees

variable (h) in
omit [DecidableEq N] in
private def arrangementWallDegree (P : (d.arrangementComplex h k).walls) :
    {n // n ∈ d.cutoff k \ {0}} :=
  ⟨(d.exists_subset_ker_of_mem_arrangementComplex_walls h P.property).choose,
    (d.exists_subset_ker_of_mem_arrangementComplex_walls h P.property).choose_spec.1⟩

omit [DecidableEq N] in
private theorem arrangementWall_subset_ker (P : (d.arrangementComplex h k).walls) :
    (P : Set V) ⊆ (s.normal (d.arrangementWallDegree h P)).ker := by
  rw [s.normal_eq_realCharacter]
  exact (d.exists_subset_ker_of_mem_arrangementComplex_walls h P.property).choose_spec.2

omit [DecidableEq N] in
private theorem arrangementWall_intrinsicInterior_nonempty
    (P : (d.arrangementComplex h k).walls) : (intrinsicInterior ℝ (P : Set V)).Nonempty := by
  let := h.finiteDimensional
  have hP := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1
  exact (intrinsicInterior_nonempty ((d.arrangementComplex h k).isConvexPolyhedron hP).convex).mpr
    ((d.arrangementComplex h k).nonempty P hP)

/-- The finite KS complex with the middle sign factor as the label of each arrangement wall. -/
def reconstructFinite (g : G) : KSComplex s d ℒ (d.arrangementComplex h k) k where
  isConical := d.isConical_arrangementComplex h k
  degree P := ⟨d.arrangementWallDegree h P,
    (d.mem_cutoff.mp (d.arrangementWallDegree h P).property.1).1,
    (d.arrangementWallDegree h P).property.2⟩
  normal_eq_zero P _ hx := LinearMap.mem_ker.mp (d.arrangementWall_subset_ker s P hx)
  label P := s.signFactor d ℒ g (d.arrangementWall_intrinsicInterior_nonempty P).choose .zero
  label_mem P := s.signFactor_zero_mem_labelSubgroup d ℒ
    (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1
    (d.arrangementWall_intrinsicInterior_nonempty P).choose_spec g

/-- The coorienting degree of each reconstructed wall is retained at the reconstruction cutoff. -/
theorem reconstructFinite_degree_mem_cutoff (g : G) (P : (d.arrangementComplex h k).walls) :
    ((d.reconstructFinite s ℒ g).degree P : N) ∈ d.cutoff k \ {0} :=
  (d.arrangementWallDegree h P).property

/-- Reconstruction uses the same coorienting degrees for every group element. -/
theorem reconstructFinite_degree_eq (g g' : G) :
    (d.reconstructFinite s ℒ g).degree = (d.reconstructFinite s ℒ g').degree :=
  (rfl)

/-- Any relative interior point of a reconstructed wall computes its label. -/
theorem reconstructFinite_label (g : G) (P : (d.arrangementComplex h k).walls)
    {x : V} (hx : x ∈ intrinsicInterior ℝ (P : Set V)) :
    (d.reconstructFinite s ℒ g).label P = s.signFactor d ℒ g x .zero :=
  s.signFactor_eq_of_mem_intrinsicInterior d ℒ
    (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1
    (d.arrangementWall_intrinsicInterior_nonempty P).choose_spec hx g .zero

/-- Reconstructing the identity gives identity labels. -/
@[simp]
theorem reconstructFinite_label_one (P : (d.arrangementComplex h k).walls) :
    (d.reconstructFinite s ℒ (1 : G)).label P = 1 := by
  obtain ⟨x, hx⟩ := d.arrangementWall_intrinsicInterior_nonempty P
  simp [d.reconstructFinite_label s ℒ 1 P hx]

/-- Projection preserves the labels of reconstructed walls whose relative interiors meet. -/
theorem truncationMap_reconstructFinite_label (hkl : k ≤ l)
    (g : BCHGroup (d.truncatedLie ℒ l))
    (P : (d.arrangementComplex h k).walls) (Q : (d.arrangementComplex h l).walls)
    {x : V} (hxP : x ∈ intrinsicInterior ℝ (P : Set V))
    (hxQ : x ∈ intrinsicInterior ℝ (Q : Set V)) :
    BCHGroup.truncationMap d ℒ hkl ((d.reconstructFinite s ℒ g).label Q) =
      (d.reconstructFinite s ℒ (BCHGroup.truncationMap d ℒ hkl g)).label P := by
  simp [d.reconstructFinite_label s ℒ _ Q hxQ, d.reconstructFinite_label s ℒ _ P hxP]

end PositiveDegrees

end TauCeti
