/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Grading
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Completion
import TauCeti.Geometry.ScatteringDiagram.KS.Transport

/-!
# Rank-one reconstruction is a single labelled wall

At any cutoff, the bounded-degree arrangement of positive degree data has walls precisely when
some nonzero allowed degree survives the cutoff; in particular, order zero has no walls. When the
ambient real dual space is one-dimensional, every wall is the origin `{0}`, so the arrangement has
at most one wall.

At the origin every degree evaluates to zero, so the middle sign factor of any truncated BCH group
element is the entire element and the positive and negative factors are trivial. Consequently, in
dimension one, middle-factor reconstruction assigns the full truncated element to `{0}` at each
finite order, and the completed reconstruction assigns `CompletedGroup.projection k g` to `{0}` at
cutoff `k`. A cutoff therefore has a nontrivial wall if and only if the corresponding projection
of `g` is nontrivial.

Specializing to the rank-one lattice `N = ℤ`, the one-dimensional hypothesis follows automatically
from `Toric.IsIntegralLattice.finrank_eq`. For `PositiveDegrees.nonnegIntegers`, `{0}` is the
unique wall at every positive cutoff and there are no walls at order zero. Applying this to the
positively graded Heisenberg Lie algebra (`TauCeti.heisenbergGrading`) gives a nonabelian check:
`exp X * exp Y ≠ exp Y * exp X` in the completed BCH group over any nontrivial `ℚ`-algebra, their
reconstructions are inequivalent single-wall diagrams, and `exp Z` has its first nontrivial wall at
order two even though `{0}` is already a wall at order one.

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §§3.2–3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/RankOne.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

open Set SignType
open TauCeti.CompletedGroup (projection)

namespace TauCeti

/-! ### Cutoff arrangement walls in arbitrary dimension and dimension one -/

namespace PositiveDegrees

section Walls

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (N →+ ℤ) →+ V} (d : PositiveDegrees N) (h : Toric.IsIntegralLattice i)

/-- The cutoff arrangement has a wall precisely when a nonzero allowed degree survives the
cutoff, characterizing the first cutoff with a wall even when the monoid is nonsaturated. -/
theorem nonempty_arrangementComplex_walls_iff {k : ℕ} :
    Nonempty (d.arrangementComplex h k).walls ↔ ∃ n ∈ d.monoid, n ≠ 0 ∧ d.degree n ≤ k := by
  constructor
  · rintro ⟨⟨P, hP⟩⟩
    obtain ⟨n, hn, _⟩ := d.exists_subset_ker_of_mem_arrangementComplex_walls h hP
    exact ⟨n, (d.mem_cutoff.mp hn.1).1, hn.2, (d.mem_cutoff.mp hn.1).2⟩
  · rintro ⟨n, hn, hn0, hdeg⟩
    have hn' : n ∈ d.cutoff k \ {0} := ⟨d.mem_cutoff.mpr ⟨hn, hdeg⟩, hn0⟩
    obtain ⟨P, hP, _, _⟩ :=
      d.exists_mem_arrangementComplex_walls_subset_ker h hn' (x := 0) (by simp)
    exact ⟨⟨P, hP⟩⟩

/-- At order zero the arrangement has no walls. -/
theorem arrangementComplex_walls_zero : (d.arrangementComplex h 0).walls = ∅ := by
  ext P
  simp only [Finset.notMem_empty, iff_false]
  intro hP
  obtain ⟨n, hn, _⟩ := d.exists_subset_ker_of_mem_arrangementComplex_walls h hP
  simp at hn

/-- The type of order-zero arrangement walls is empty. -/
theorem isEmpty_arrangementComplex_walls_zero : IsEmpty (d.arrangementComplex h 0).walls :=
  ⟨fun P => Finset.notMem_empty P.val (d.arrangementComplex_walls_zero h ▸ P.property)⟩

/-- In a one-dimensional ambient space, every arrangement wall is the origin `{0}`. -/
theorem eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one
    (hdim : Module.finrank ℝ V = 1) {k : ℕ} {P : Set V}
    (hP : P ∈ (d.arrangementComplex h k).walls) : P = {0} :=
  ((d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim).mp hP).1

/-- In a one-dimensional ambient space, `{0}` is a wall precisely when a nonzero degree survives
the cutoff. -/
theorem singleton_zero_mem_arrangementComplex_walls_iff_of_finrank_eq_one
    (hdim : Module.finrank ℝ V = 1) {k : ℕ} :
    ({0} : Set V) ∈ (d.arrangementComplex h k).walls ↔ (d.cutoff k \ {0}).Nonempty := by
  simp [d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim]

/-- In a one-dimensional ambient space, once a nonzero degree survives the cutoff, `{0}` is the
unique wall. -/
theorem walls_arrangementComplex_eq_singleton_of_finrank_eq_one
    (hdim : Module.finrank ℝ V = 1) {k : ℕ} (hne : (d.cutoff k \ {0}).Nonempty) :
    (d.arrangementComplex h k).walls = {{0}} := by
  ext P; simp [d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim, hne]

/-- In a one-dimensional ambient space, a cutoff arrangement has at most one wall. -/
theorem subsingleton_arrangementComplex_walls_of_finrank_eq_one
    (hdim : Module.finrank ℝ V = 1) (k : ℕ) :
    Subsingleton (d.arrangementComplex h k).walls :=
  ⟨fun P Q => Subtype.ext <|
    (d.eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one h hdim P.property).trans
      (d.eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one h hdim
        Q.property).symm⟩

end Walls

end PositiveDegrees

/-! ### Sign factors at the origin and one-dimensional reconstruction -/

section Reconstruction

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {k : ℕ}

local notation "G" => BCHGroup (d.truncatedLie ℒ k)

namespace KSSpace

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

private theorem label_eq_of_cast_eq {C₁ C₂ : FinitePolyhedralComplex h} (hC : C₁ = C₂)
    {D₁ : KSComplex s d ℒ C₁ k} {D₂ : KSComplex s d ℒ C₂ k}
    (hD : cast (congrArg (fun C => KSComplex s d ℒ C k) hC) D₁ = D₂)
    (P : C₁.walls) : D₁.label P = D₂.label ⟨P.val, hC ▸ P.property⟩ := by
  subst hC; cases hD; rfl

omit [SMul ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] in
private theorem nonempty_cutoff_sdiff_zero_of_ne_one {a : G} (ha : a ≠ 1) :
    (d.cutoff k \ {0}).Nonempty := by
  have hlog : BCHGroup.log a ≠ 0 := fun hz => ha <| by
    rw [← BCHGroup.exp_log a, hz, BCHGroup.exp_zero]
  have hdec : DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log a) ≠ 0 := fun hz =>
    hlog <| (DirectSum.decompose (d.truncatedGrading ℒ k)).injective <|
      hz.trans (DirectSum.decompose_zero _).symm
  obtain ⟨n, hn⟩ := DFinsupp.ne_iff.mp hdec
  refine ⟨n, d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒ fun hbot => hn ?_⟩
  exact Subtype.ext <| (Submodule.mem_bot R).mp
    (hbot ▸ (DirectSum.decompose (d.truncatedGrading ℒ k) (BCHGroup.log a) n).property)

/-- In a one-dimensional ambient space, every wall of a finite reconstruction carries the full
truncated group element. -/
theorem reconstructFinite_label_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (a : G) (P : (d.arrangementComplex h k).walls) :
    (d.reconstructFinite s ℒ a).label P = a := by
  have hP := d.eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one h hdim P.property
  have hzero : (0 : V) ∈ intrinsicInterior ℝ (P : Set V) := by simp [hP]
  rw [d.reconstructFinite_label s ℒ a P hzero, SignType.zero_eq_zero, s.signFactor_zero_zero]

/-- In a one-dimensional ambient space, every wall of the order-`k` level of `reconstruct g`
carries the order-`k` projection of `g`. -/
theorem reconstruct_label_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (g : d.completedBCHGroup ℒ) (k : ℕ) (P : ((d.reconstruct s ℒ g).complex k).walls) :
    ((d.reconstruct s ℒ g).level k).label P = projection k g := by
  rw [label_eq_of_cast_eq s d ℒ (d.reconstruct_complex s ℒ g k) (d.reconstruct_level s ℒ g k) P]
  exact d.reconstructFinite_label_of_finrank_eq_one s ℒ hdim (projection k g) _

/-- In a one-dimensional ambient space, a wall at cutoff `k` of `reconstruct g` carries a
nontrivial label if and only if the order-`k` projection of `g` is nontrivial. -/
theorem reconstruct_label_ne_one_iff_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (g : d.completedBCHGroup ℒ) (k : ℕ) (P : ((d.reconstruct s ℒ g).complex k).walls) :
    ((d.reconstruct s ℒ g).level k).label P ≠ 1 ↔ projection k g ≠ 1 := by
  rw [d.reconstruct_label_of_finrank_eq_one s ℒ hdim g k P]
  exact Iff.rfl

/-- In a one-dimensional ambient space, cutoff `k` of `reconstruct g` has a nontrivial wall if
and only if `CompletedGroup.projection k g ≠ 1`. -/
theorem exists_reconstruct_label_ne_one_iff_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (g : d.completedBCHGroup ℒ) (k : ℕ) :
    (∃ P : ((d.reconstruct s ℒ g).complex k).walls,
        ((d.reconstruct s ℒ g).level k).label P ≠ 1) ↔
      projection k g ≠ 1 := by
  constructor
  · rintro ⟨P, hP⟩
    exact (d.reconstruct_label_ne_one_iff_of_finrank_eq_one s ℒ hdim g k P).mp hP
  · intro hg
    have hmem : ({0} : Set V) ∈ ((d.reconstruct s ℒ g).complex k).walls := by
      rw [d.reconstruct_complex]
      exact (d.singleton_zero_mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim).mpr
        (d.nonempty_cutoff_sdiff_zero_of_ne_one ℒ hg)
    exact ⟨⟨{0}, hmem⟩, (d.reconstruct_label_ne_one_iff_of_finrank_eq_one s ℒ hdim g k _).mpr hg⟩

end PositiveDegrees

end Reconstruction

/-! ### Rank-one integer lattices and the standard nonnegative grading -/

/-- An integral dual lattice of `ℤ` spans a one-dimensional real vector space. -/
theorem finrank_eq_one_of_isIntegralLattice_int
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {i : (ℤ →+ ℤ) →+ V} (h : Toric.IsIntegralLattice i) :
    Module.finrank ℝ V = 1 := by
  rw [← h.finrank_eq]
  let e : (ℤ →+ ℤ) ≃ₗ[ℤ] ℤ :=
    { toFun := fun φ => φ 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => a • AddMonoidHom.id ℤ
      left_inv := fun φ => AddMonoidHom.ext_int (by simp)
      right_inv := fun a => by simp }
  rw [e.finrank_eq, Module.finrank_self]

namespace PositiveDegrees

section RankOneInt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (ℤ →+ ℤ) →+ V} (d : PositiveDegrees ℤ) (h : Toric.IsIntegralLattice i)

/-- For any positive grading on `ℤ`, every arrangement wall is the origin `{0}`. -/
theorem eq_singleton_zero_of_mem_arrangementComplex_walls_int {k : ℕ} {P : Set V}
    (hP : P ∈ (d.arrangementComplex h k).walls) : P = {0} :=
  d.eq_singleton_zero_of_mem_arrangementComplex_walls_of_finrank_eq_one h
    (finrank_eq_one_of_isIntegralLattice_int h) hP

/-- For any positive grading on `ℤ`, a wall occurs precisely when a nonzero allowed degree
survives the cutoff, and that wall is `{0}`. -/
theorem mem_arrangementComplex_walls_int_iff {k : ℕ} {P : Set V} :
    P ∈ (d.arrangementComplex h k).walls ↔ P = {0} ∧ (d.cutoff k \ {0}).Nonempty :=
  d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h
    (finrank_eq_one_of_isIntegralLattice_int h)

/-- For the standard nonnegative integer grading, `{0}` is the unique wall at every positive
cutoff and there are no walls at order zero. -/
@[simp]
theorem walls_arrangementComplex_nonnegIntegers (k : ℕ) :
    (nonnegIntegers.arrangementComplex h k).walls = if k = 0 then ∅ else {{0}} := by
  rcases k with _ | k
  · simpa only [↓reduceIte] using nonnegIntegers.arrangementComplex_walls_zero h
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine nonnegIntegers.walls_arrangementComplex_eq_singleton_of_finrank_eq_one h
      (finrank_eq_one_of_isIntegralLattice_int h) ⟨1, ?_, by decide⟩
    simp only [mem_cutoff, mem_nonnegIntegers_monoid, nonnegIntegers_degree]; omega

/-- For the standard nonnegative integer grading, `{0}` is a wall if and only if `1 ≤ k`. -/
theorem singleton_zero_mem_arrangementComplex_walls_nonnegIntegers {k : ℕ} :
    ({0} : Set V) ∈ (nonnegIntegers.arrangementComplex h k).walls ↔ 1 ≤ k := by
  rw [walls_arrangementComplex_nonnegIntegers h k]
  rcases k with _ | k <;> simp

end RankOneInt

section RankOneIntReconstruction

variable {V R L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (ℤ →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees ℤ) (ℒ : ℤ → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- In rank one, every wall of a finite reconstruction carries the full truncated element. -/
@[simp]
theorem reconstructFinite_label_int {k : ℕ} (a : BCHGroup (d.truncatedLie ℒ k))
    (P : (d.arrangementComplex h k).walls) : (d.reconstructFinite s ℒ a).label P = a :=
  d.reconstructFinite_label_of_finrank_eq_one s ℒ
    (finrank_eq_one_of_isIntegralLattice_int h) a P

/-- In rank one, every wall at cutoff `k` of `reconstruct g` carries `projection k g`. -/
@[simp]
theorem reconstruct_label_int (g : d.completedBCHGroup ℒ) (k : ℕ)
    (P : ((d.reconstruct s ℒ g).complex k).walls) :
    ((d.reconstruct s ℒ g).level k).label P = projection k g :=
  d.reconstruct_label_of_finrank_eq_one s ℒ
    (finrank_eq_one_of_isIntegralLattice_int h) g k P

end RankOneIntReconstruction

end PositiveDegrees

/-! ### Nonabelian rank-one check: the graded Heisenberg Lie algebra -/

section Heisenberg

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] [Algebra ℚ R]

open PositiveDegrees

local notation "ℋ" => heisenbergGrading R
local notation "expH" => nonnegIntegers.expToCompletion (heisenbergGrading R)

/-- In the completed BCH group of the graded Heisenberg Lie algebra over a nontrivial
`ℚ`-algebra, `exp X` and `exp Y` do not commute. -/
theorem expToCompletion_heisenbergX_mul_expToCompletion_heisenbergY_ne [Nontrivial R] :
    expH (heisenbergX R) * expH (heisenbergY R) ≠
      expH (heisenbergY R) * expH (heisenbergX R) := by
  intro he
  have h2 := congrArg (projection 2) he
  simp only [map_mul, projection_expToCompletion] at h2
  let q := (nonnegIntegers.degreeIdeal ℋ 2).mkQ
  have hx : ⁅q (heisenbergX R), ⁅q (heisenbergX R), q (heisenbergY R)⁆⁆ = 0 := by
    rw [← LieHom.map_lie, ← LieHom.map_lie, lie_lie_heisenberg_eq_zero', map_zero]
  have hy : ⁅q (heisenbergY R), ⁅q (heisenbergX R), q (heisenbergY R)⁆⁆ = 0 := by
    rw [← LieHom.map_lie, ← LieHom.map_lie, lie_lie_heisenberg_eq_zero', map_zero]
  have hcomm : BCHGroup.exp ⁅q (heisenbergX R), q (heisenbergY R)⁆ = 1 := by
    rw [← BCHGroup.commutatorElement_exp_exp hx hy, commutatorElement_eq_one_iff_commute]
    exact h2
  rw [← LieHom.map_lie, lie_heisenbergX_heisenbergY, ← BCHGroup.exp_zero, Equiv.apply_eq_iff_eq,
    LieIdeal.mkQ_eq_zero, degreeIdeal_heisenbergGrading_eq_bot R le_rfl,
    LieSubmodule.mem_bot] at hcomm
  exact heisenbergZ_ne_zero hcomm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (ℤ →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i} (s : KSSpace h)

/-- For any element `g` of the completed graded Heisenberg BCH group, `reconstruct g` has wall
set `{{0}}` at every positive cutoff `k ≥ 1`, carrying the label `projection k g`. -/
theorem reconstruct_heisenberg_walls_and_label
    (g : nonnegIntegers.completedBCHGroup ℋ) {k : ℕ} (hk : 1 ≤ k) :
    ((nonnegIntegers.reconstruct s ℋ g).complex k).walls = {{0}} ∧
      ∀ P : ((nonnegIntegers.reconstruct s ℋ g).complex k).walls,
        ((nonnegIntegers.reconstruct s ℋ g).level k).label P = projection k g := by
  refine ⟨?_, fun P => nonnegIntegers.reconstruct_label_int s ℋ g k P⟩
  rw [nonnegIntegers.reconstruct_complex, walls_arrangementComplex_nonnegIntegers h k,
    ite_eq_right (by omega)]

/-- The reconstructed single-wall diagrams of `exp X * exp Y` and `exp Y * exp X` in the completed
graded Heisenberg group are inequivalent over any nontrivial `ℚ`-algebra. -/
theorem not_equivalent_reconstruct_heisenberg [Nontrivial R] :
    ¬ (nonnegIntegers.reconstruct s ℋ (expH (heisenbergX R) * expH (heisenbergY R))).Equivalent
      (nonnegIntegers.reconstruct s ℋ (expH (heisenbergY R) * expH (heisenbergX R))) := by
  intro he
  let g₁ := expH (heisenbergX R) * expH (heisenbergY R)
  let g₂ := expH (heisenbergY R) * expH (heisenbergX R)
  have hEq := (nonnegIntegers.isConsistent_reconstruct s ℋ g₁)
    |>.equivalent_iff_transport_degreePoint_eq (nonnegIntegers.isConsistent_reconstruct s ℋ g₂)
  exact expToCompletion_heisenbergX_mul_expToCompletion_heisenbergY_ne R <| by
    simpa only [nonnegIntegers.transport_reconstruct] using hEq.mp he

/-- For the central exponential `exp Z` in the completed graded Heisenberg group over a nontrivial
`ℚ`-algebra, `{0}` is already a wall at cutoff `1` with trivial label, and cutoff `k` has a
nontrivial wall if and only if `2 ≤ k`. -/
theorem exists_reconstruct_exp_heisenbergZ_label_ne_one_iff [Nontrivial R] (k : ℕ) :
    (∃ P : ((nonnegIntegers.reconstruct s ℋ (expH (heisenbergZ R))).complex k).walls,
        ((nonnegIntegers.reconstruct s ℋ (expH (heisenbergZ R))).level k).label P ≠ 1) ↔
      2 ≤ k := by
  rw [nonnegIntegers.exists_reconstruct_label_ne_one_iff_of_finrank_eq_one s ℋ
    (finrank_eq_one_of_isIntegralLattice_int h), ne_eq,
    nonnegIntegers.projection_expToCompletion_eq_one_iff ℋ
      (heisenbergZ_mem_grading R) heisenbergZ_ne_zero]
  simp only [nonnegIntegers_degree]; omega

end Heisenberg

end TauCeti
