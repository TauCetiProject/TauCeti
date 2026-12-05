/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Analysis.Matrix.HadamardPairing

/-!
# Data and hypotheses of the abstract large sieve for a tower

A point of the tower is a list of positive-size blocks with pivots in `Eˣ`, graded by total
size (`Point`). The structure `TowerData` collects the kernels, the regularized Gram kernels of
strings, the lattices and the scales of a tower, each on the levels, blocks and regularization
parameters where it carries meaning; total accessors such as `TowerData.kernel` extend them by
zero. The structure `TowerBounds` collects the support, periodicity, wave, Poisson, lift and
block hypotheses under which the tower inequality in `TauCeti.Analysis.Fourier.LargeSieve.Tower`
holds.

## References

* Levent Alpöge's `Formalism.FourierDecayAlt.TB.Data` in
  `src/Formalism/HermitianCurvature/StatementTB.lean` at commit `40e56ba` of
  <https://github.com/leanprover-community/riemann-hypothesis>.
-/

public section

open Filter Convexity
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology

namespace TauCeti.LargeSieve

/-- A list of blocks with pivots in `T`, indexed by the sum of its block sizes.
In `snoc h hj t`, the last block has size `i - j` and starts at level `j + 1`. -/
inductive Point (T : Type*) : ℕ → Type _
  | nil : Point T 0
  | snoc {i j : ℕ} (h : Point T j) (hj : j < i) (t : T) : Point T i

namespace Point

variable {T U : Type*}

/-- There is exactly one point at level zero, namely `nil`. -/
instance : Unique (Point T 0) where
  default := .nil
  uniq p := by
    cases p with
    | nil => rfl
    | snoc _ hj _ => omega

theorem eq_nil (p : Point T 0) : p = .nil := Unique.uniq _ p

/-- Transform the pivots without changing the block sizes. -/
def map (f : T → U) : {i : ℕ} → Point T i → Point U i
  | _, .nil => .nil
  | _, .snoc h hj t => .snoc (map f h) hj (f t)

/-- A point lies in a pivot tower when every pivot lies in its block's pivot set. -/
def Fits (S : ℕ → ℕ → Set T) : {i : ℕ} → Point T i → Prop
  | _, .nil => True
  | i, .snoc (j := j) h _ t => Fits S h ∧ t ∈ S (j + 1) (i - j)

/-- Split a positive level by the level of the prefix, and then by the final pivot. -/
def equivLast (i : ℕ) : Point T (i + 1) ≃ Σ j : Fin (i + 1), Point T j × T where
  toFun
    | .snoc h hj t => ⟨⟨_, hj⟩, h, t⟩
  invFun x := .snoc x.2.1 x.1.isLt x.2.2
  left_inv := by rintro ⟨⟩; rfl
  right_inv := by rintro ⟨⟨j, hj⟩, h, t⟩; rfl

@[simp] theorem map_nil (f : T → U) : map f (nil : Point T 0) = nil := (rfl)

@[simp] theorem map_snoc (f : T → U) {i j : ℕ} (h : Point T j) (hj : j < i) (t : T) :
    map f (snoc h hj t) = snoc (map f h) hj (f t) := (rfl)

@[simp] theorem map_id {i : ℕ} (p : Point T i) : map id p = p := by
  induction p with
  | nil => rfl
  | snoc h hj t ih => rw [map_snoc, ih, id]

@[simp] theorem map_map {V : Type*} (g : U → V) (f : T → U) {i : ℕ} (p : Point T i) :
    map g (map f p) = map (g ∘ f) p := by
  induction p with
  | nil => rfl
  | snoc h hj t ih => simp only [map_snoc, ih, Function.comp_apply]

theorem map_injective {g : T → U} (hg : Function.Injective g) {i : ℕ} :
    Function.Injective (map g (i := i)) := by
  intro p
  induction p with
  | nil =>
    intro q h
    have hq : q = nil := Unique.uniq _ q
    subst q
    rfl
  | @snoc i j p hj t ih =>
    intro q h
    cases q with
    | nil => omega
    | snoc q hk u =>
      simp only [map, snoc.injEq] at h
      obtain ⟨rfl, hp, ht⟩ := h
      rw [ih (eq_of_heq hp), hg ht]

@[simp] theorem fits_nil (S : ℕ → ℕ → Set T) : (nil : Point T 0).Fits S := by
  rw [Fits]; trivial

@[simp] theorem fits_snoc (S : ℕ → ℕ → Set T) {i j : ℕ} (h : Point T j) (hj : j < i) (t : T) :
    (snoc h hj t).Fits S ↔ h.Fits S ∧ t ∈ S (j + 1) (i - j) := by
  rw [Fits]

/-- `Point.Fits` is monotone in the pivot sets. -/
theorem Fits.mono {S S' : ℕ → ℕ → Set T} (hS : ∀ a b, S a b ⊆ S' a b) {i : ℕ} {p : Point T i}
    (hp : p.Fits S) : p.Fits S' := by
  induction p with
  | nil => exact fits_nil _
  | snoc h hj t ih =>
    rw [fits_snoc] at hp ⊢
    exact ⟨ih hp.1, hS _ _ hp.2⟩

@[simp] theorem fits_map (f : T → U) (S : ℕ → ℕ → Set U) {i : ℕ} (p : Point T i) :
    (map f p).Fits S ↔ p.Fits fun a b => f ⁻¹' S a b := by
  induction p with
  | nil => simp
  | snoc h hj t ih => simp [ih]

@[simp] theorem equivLast_snoc {i j : ℕ} (h : Point T j) (hj : j < i + 1) (t : T) :
    equivLast i (snoc h hj t) = ⟨⟨j, hj⟩, h, t⟩ := (rfl)

@[simp] theorem equivLast_symm_apply (i : ℕ) (x : Σ j : Fin (i + 1), Point T j × T) :
    (equivLast i).symm x = snoc x.2.1 x.1.isLt x.2.2 := (rfl)

/-- There are finitely many points at a fixed level over a finite set of pivots. -/
noncomputable def fintype [Fintype T] (i : ℕ) : Fintype (Point T i) :=
  match i with
  | 0 => Fintype.ofEquiv Unit (Equiv.ofUnique (Point T 0) Unit).symm
  | i + 1 => by
    letI (j : Fin (i + 1)) : Fintype (Point T j) := fintype j
    exact Fintype.ofEquiv _ (equivLast i).symm
termination_by i
decreasing_by exact j.isLt

attribute [instance] fintype

end Point

/-- The data of a tower of height `L + 1` with `f` lattice coordinates and a finite string
index type `W`.

The families are given only where they carry meaning: kernels and Gram kernels on the levels
`0, …, L + 1`, the level data of the wave and Poisson steps on the positive levels
`1, …, L + 1`; the support lattices and lift scales omit the top-level unit block. The Fourier
coefficients are given only for positive semidefinite matrices and frequencies in the dual
lattice. The total accessors extend these families by zero outside their domains. -/
@[ext]
structure TowerData (E W : Type*) [Field E] (L f : ℕ) where
  /-- The decay exponent of the majorants, also the letter cost of one wave or lift step. -/
  exponent : ℕ
  /-- The absolute value at each of the `f` lattice coordinates. -/
  absAt : Fin f → E → ℝ
  /-- The number of letters of a string, bounding which strings an average may use. -/
  letters : W → ℕ
  /-- The empty string, which indexes the top-level Gram kernel. -/
  empty : W
  empty_letters : letters empty = 0
  /-- The normalizing weight of a string, dividing every pairing with its Gram kernel. -/
  weight : W → ℝ
  weight_pos : ∀ w, 0 < weight w
  empty_weight : weight empty = 1
  /-- The tower kernel on the points of level `i`, for `i ≤ L + 1`. -/
  kernelOn : (i : Fin (L + 2)) → Matrix (Point Eˣ i) (Point Eˣ i) ℂ
  /-- The Gram kernel `gramOn ε i w` of string `w` on level `i ≤ L + 1`, at regularization
  `ε > 0`. -/
  gramOn : Set.Ioi (0 : ℝ) → (i : Fin (L + 2)) → W → Matrix (Point Eˣ i) (Point Eˣ i) ℂ
  /-- The periodicity lattice `latticeOn b s` for a final block of size `s` at level `b`. -/
  latticeOn : (b : Set.Icc 1 (L + 1)) → Set.Icc 1 (L + 2 - b) → AddSubgroup E
  /-- The support lattice for a final block other than the top-level unit block, containing the
  differences of inverse pivots on which the kernel is supported. -/
  supportLatticeOn : (b : Set.Icc 1 (L + 1)) →
    {s : Set.Icc 1 (L + 2 - b) // ¬ (b.val = L + 1 ∧ s.val = 1)} → AddSubgroup E
  /-- The dual lattice at level `i`, containing the frequencies of the wave and Poisson bounds. -/
  dualLatticeOn : Set.Icc 1 (L + 1) → AddSubgroup E
  /-- The coordinate scales of the wave majorant at level `i`. -/
  waveScaleOn : Set.Icc 1 (L + 1) → Fin f → ℝ
  /-- The coordinate scales of the lift majorant for a final block other than the top-level unit
  block. -/
  liftScaleOn : (b : Set.Icc 1 (L + 1)) →
    {s : Set.Icc 1 (L + 2 - b) // ¬ (b.val = L + 1 ∧ s.val = 1)} → Fin f → ℝ
  /-- The relative periodization error at level `i`. -/
  errorOn : Set.Icc 1 (L + 1) → ℝ
  /-- The separation of the lattices, which controls the lattice sums and the volumes. -/
  separation : ℝ
  /-- The volume factor `volumeOn b k` entering the block bound for blocks starting at
  level `b`, for the proper prefix sizes `k` of such blocks, that is `b + k ≤ L + 1`. -/
  volumeOn : (b : Set.Icc 1 (L + 1)) → Set.Icc 1 (L + 1 - b) → ℝ
  /-- The Fourier coefficient at `x` of the pairing of a positive semidefinite `κ` on prefixes
  `Y` at level `i - 1` with the Gram kernel `gramOn ε i w`, for `x` in the dual lattice. For
  admissible strings, `TowerBounds.wave` requires its zero coefficient to be the pairing itself. -/
  frequencyOn : (ε : Set.Ioi (0 : ℝ)) → (i : Set.Icc 1 (L + 1)) → W →
    (Y : Finset (Point Eˣ (i - 1))) → {κ : Matrix Y Y ℂ // κ.PosSemidef} →
    {x : E // x ∈ dualLatticeOn i} → ℂ

namespace TowerData

variable {E W : Type*} [Field E] {L f : ℕ} (D : TowerData E W L f)

section Total

/-! ### Total accessors

Each family is extended by zero (or by the zero subgroup) outside its domain, so that the
hypotheses and proofs can index it by natural numbers and real regularization parameters. -/

/-- The tower kernel on the points of level `i`, and `0` above level `L + 1`. -/
def kernel (i : ℕ) : Matrix (Point Eˣ i) (Point Eˣ i) ℂ :=
  if h : i < L + 2 then D.kernelOn ⟨i, h⟩ else 0

/-- The Gram kernel `gram ε i w` of string `w` on level `i` at regularization `ε`, and `0`
unless `0 < ε` and `i ≤ L + 1`. -/
noncomputable def gram (ε : ℝ) (i : ℕ) (w : W) : Matrix (Point Eˣ i) (Point Eˣ i) ℂ :=
  if h : 0 < ε ∧ i < L + 2 then D.gramOn ⟨ε, h.1⟩ ⟨i, h.2⟩ w else 0

/-- The periodicity lattice for a final block of size `s` at level `b`, and `⊥` outside the
blocks of the tower. -/
def lattice (b s : ℕ) : AddSubgroup E :=
  if h : b ∈ Set.Icc 1 (L + 1) ∧ s ∈ Set.Icc 1 (L + 2 - b) then
    D.latticeOn ⟨b, h.1⟩ ⟨s, h.2⟩ else ⊥

/-- The support lattice for a final block of size `s` at level `b`, and `⊥` outside the blocks
of the tower or on the top-level unit block. -/
def supportLattice (b s : ℕ) : AddSubgroup E :=
  if h : b ∈ Set.Icc 1 (L + 1) ∧ s ∈ Set.Icc 1 (L + 2 - b) ∧ ¬ (b = L + 1 ∧ s = 1) then
    D.supportLatticeOn ⟨b, h.1⟩ ⟨⟨s, h.2.1⟩, h.2.2⟩ else ⊥

/-- The dual lattice at level `i`, and `⊥` outside the positive levels of the tower. -/
def dualLattice (i : ℕ) : AddSubgroup E :=
  if h : i ∈ Set.Icc 1 (L + 1) then D.dualLatticeOn ⟨i, h⟩ else ⊥

/-- The wave scales at level `i`, and `0` outside the positive levels of the tower. -/
def waveScale (i : ℕ) : Fin f → ℝ :=
  if h : i ∈ Set.Icc 1 (L + 1) then D.waveScaleOn ⟨i, h⟩ else 0

/-- The lift scales for a final block of size `s` at level `b`, and `0` outside the blocks of
the tower or on the top-level unit block. -/
def liftScale (b s : ℕ) : Fin f → ℝ :=
  if h : b ∈ Set.Icc 1 (L + 1) ∧ s ∈ Set.Icc 1 (L + 2 - b) ∧ ¬ (b = L + 1 ∧ s = 1) then
    D.liftScaleOn ⟨b, h.1⟩ ⟨⟨s, h.2.1⟩, h.2.2⟩ else 0

/-- The periodization error at level `i`, and `0` outside the positive levels of the tower. -/
def error (i : ℕ) : ℝ :=
  if h : i ∈ Set.Icc 1 (L + 1) then D.errorOn ⟨i, h⟩ else 0

/-- The volume factor for a prefix block of size `k` at level `b`, and `0` unless `1 ≤ b`,
`1 ≤ k` and `b + k ≤ L + 1`. -/
def volume (b k : ℕ) : ℝ :=
  if h : b ∈ Set.Icc 1 (L + 1) ∧ k ∈ Set.Icc 1 (L + 1 - b) then
    D.volumeOn ⟨b, h.1⟩ ⟨k, h.2⟩ else 0

/-- The Fourier coefficient of the pairing at level `i` and regularization `ε`, and `0` unless
`0 < ε`, `i` is a positive level, `κ` is positive semidefinite, and `x` lies in the dual lattice. -/
noncomputable def frequency (ε : ℝ) (i : ℕ) (w : W) (Y : Finset (Point Eˣ (i - 1)))
    (κ : Matrix Y Y ℂ) (x : E) : ℂ := by
  classical
  exact if h : 0 < ε ∧ i ∈ Set.Icc 1 (L + 1) ∧ κ.PosSemidef ∧ x ∈ D.dualLattice i then
    D.frequencyOn ⟨ε, h.1⟩ ⟨i, h.2.1⟩ w Y ⟨κ, h.2.2.1⟩
      ⟨x, by
        have hi : D.dualLattice i = D.dualLatticeOn ⟨i, h.2.1⟩ := dite_eq_left h.2.1
        rw [← hi]
        exact h.2.2.2⟩
  else 0

@[simp] theorem kernel_coe (i : Fin (L + 2)) : D.kernel i = D.kernelOn i :=
  dite_eq_left i.isLt

theorem kernel_of_le {i : ℕ} (hi : L + 2 ≤ i) : D.kernel i = 0 :=
  dite_eq_right (Nat.not_lt.mpr hi)

@[simp] theorem gram_coe (ε : Set.Ioi (0 : ℝ)) (i : Fin (L + 2)) (w : W) :
    D.gram ε i w = D.gramOn ε i w :=
  dite_eq_left ⟨ε.property, i.isLt⟩

theorem gram_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (i : ℕ) (w : W) : D.gram ε i w = 0 :=
  dite_eq_right fun h => (not_lt.mpr hε) h.1

theorem gram_of_le {i : ℕ} (hi : L + 2 ≤ i) (ε : ℝ) (w : W) : D.gram ε i w = 0 :=
  dite_eq_right fun h => (Nat.not_lt_of_ge hi) h.2

@[simp] theorem lattice_coe (b : Set.Icc 1 (L + 1)) (s : Set.Icc 1 (L + 2 - b)) :
    D.lattice b s = D.latticeOn b s :=
  dite_eq_left ⟨b.property, s.property⟩

theorem lattice_of_notMem {b s : ℕ} (h : ¬(b ∈ Set.Icc 1 (L + 1) ∧ s ∈ Set.Icc 1 (L + 2 - b))) :
    D.lattice b s = ⊥ :=
  dite_eq_right h

@[simp] theorem supportLattice_coe (b : Set.Icc 1 (L + 1)) (s : Set.Icc 1 (L + 2 - b))
    (hnot : ¬ (b.val = L + 1 ∧ s.val = 1)) :
    D.supportLattice b s = D.supportLatticeOn b ⟨s, hnot⟩ :=
  dite_eq_left ⟨b.property, s.property, hnot⟩

theorem supportLattice_of_notMem {b s : ℕ}
    (h : ¬(b ∈ Set.Icc 1 (L + 1) ∧ s ∈ Set.Icc 1 (L + 2 - b) ∧
      ¬ (b = L + 1 ∧ s = 1))) : D.supportLattice b s = ⊥ :=
  dite_eq_right h

@[simp] theorem dualLattice_coe (i : Set.Icc 1 (L + 1)) :
    D.dualLattice i = D.dualLatticeOn i :=
  dite_eq_left i.property

theorem dualLattice_of_notMem {i : ℕ} (hi : i ∉ Set.Icc 1 (L + 1)) : D.dualLattice i = ⊥ :=
  dite_eq_right hi

@[simp] theorem waveScale_coe (i : Set.Icc 1 (L + 1)) : D.waveScale i = D.waveScaleOn i :=
  dite_eq_left i.property

theorem waveScale_of_notMem {i : ℕ} (hi : i ∉ Set.Icc 1 (L + 1)) : D.waveScale i = 0 :=
  dite_eq_right hi

@[simp] theorem liftScale_coe (b : Set.Icc 1 (L + 1)) (s : Set.Icc 1 (L + 2 - b))
    (hnot : ¬ (b.val = L + 1 ∧ s.val = 1)) :
    D.liftScale b s = D.liftScaleOn b ⟨s, hnot⟩ :=
  dite_eq_left ⟨b.property, s.property, hnot⟩

theorem liftScale_of_notMem {b s : ℕ}
    (h : ¬(b ∈ Set.Icc 1 (L + 1) ∧ s ∈ Set.Icc 1 (L + 2 - b) ∧
      ¬ (b = L + 1 ∧ s = 1))) : D.liftScale b s = 0 :=
  dite_eq_right h

@[simp] theorem error_coe (i : Set.Icc 1 (L + 1)) : D.error i = D.errorOn i :=
  dite_eq_left i.property

theorem error_of_notMem {i : ℕ} (hi : i ∉ Set.Icc 1 (L + 1)) : D.error i = 0 :=
  dite_eq_right hi

@[simp] theorem volume_coe (b : Set.Icc 1 (L + 1)) (k : Set.Icc 1 (L + 1 - b)) :
    D.volume b k = D.volumeOn b k :=
  dite_eq_left ⟨b.property, k.property⟩

theorem volume_of_notMem {b k : ℕ}
    (h : ¬(b ∈ Set.Icc 1 (L + 1) ∧ k ∈ Set.Icc 1 (L + 1 - b))) : D.volume b k = 0 :=
  dite_eq_right h

@[simp] theorem frequency_coe (ε : Set.Ioi (0 : ℝ)) (i : Set.Icc 1 (L + 1)) (w : W)
    (Y : Finset (Point Eˣ (i - 1))) (κ : Matrix Y Y ℂ) (hκ : κ.PosSemidef) (x : E)
    (hx : x ∈ D.dualLatticeOn i) :
    D.frequency ε i w Y κ x = D.frequencyOn ε i w Y ⟨κ, hκ⟩
      ⟨x, hx⟩ := by
  have hx' : x ∈ D.dualLattice i := by
    rw [D.dualLattice_coe i]
    exact hx
  unfold frequency
  rw [dite_eq_left ⟨ε.property, i.property, hκ, hx'⟩]

theorem frequency_eq_zero_of_not_pos_and_mem_Icc {ε : ℝ} {i : ℕ}
    (h : ¬(0 < ε ∧ i ∈ Set.Icc 1 (L + 1))) (w : W) (Y : Finset (Point Eˣ (i - 1)))
    (κ : Matrix Y Y ℂ) (x : E) : D.frequency ε i w Y κ x = 0 := by
  unfold frequency
  exact dite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩

theorem frequency_of_not_posSemidef {ε : ℝ} {i : ℕ} (w : W) (Y : Finset (Point Eˣ (i - 1)))
    {κ : Matrix Y Y ℂ} (hκ : ¬ κ.PosSemidef) (x : E) : D.frequency ε i w Y κ x = 0 := by
  unfold frequency
  exact dite_eq_right fun h' => hκ h'.2.2.1

theorem frequency_of_notMem_dualLattice {ε : ℝ} {i : ℕ} (w : W)
    (Y : Finset (Point Eˣ (i - 1))) (κ : Matrix Y Y ℂ) {x : E} (hx : x ∉ D.dualLattice i) :
    D.frequency ε i w Y κ x = 0 := by
  unfold frequency
  exact dite_eq_right fun h' => hx h'.2.2.2

end Total

/-- The product majorant for the wave or lift scales. -/
noncomputable def majorant (r : Fin f → ℝ) (x : E) : ℝ :=
  ∏ v, min 1 ((r v / D.absAt v x) ^ D.exponent)

/-- The weighted pairing of a regularized Gram kernel and a matrix on a level. -/
noncomputable def pairing (ε : ℝ) {i : ℕ} (w : W) (Y : Finset (Point Eˣ i))
    (κ : Matrix Y Y ℂ) : ℝ :=
  (∑ p, ∑ q, κ p q * D.gram ε i w p q).re / D.weight w

/-- The weighted pairing between two blocks with fixed final pivots. -/
noncomputable def blockPairing (ε : ℝ) {i j : ℕ} (hj : j < i) (w : W)
    (Y : Finset (Point Eˣ j)) (κ : Matrix Y Y ℂ) (t u : Eˣ) : ℂ :=
  (∑ p, ∑ q, κ p q * D.gram ε i w (.snoc p hj t) (.snoc q hj u)) / (D.weight w : ℂ)

/-- The diagonal slice of the tower kernel at a given final pivot. -/
def slice {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j)) (t : Eˣ) : Matrix Y Y ℂ :=
  (D.kernel i).submatrix (fun p : Y => Point.snoc p hj t) (fun p : Y => Point.snoc p hj t)

/-- The pivots of a fixed coset in a given finite pivot set. -/
noncomputable def cosetPivots (B : AddSubgroup E) (S : Finset Eˣ) (a : E ⧸ B) :
    Finset Eˣ :=
  open Classical in S.filter (fun t => QuotientAddGroup.mk (t : E) = a)

/-- A probability vector uses only strings within the additional letter allowance. -/
def stringBudget (w : W) (k : ℕ) (P : StdSimplex ℝ W) : Prop :=
  ∀ u, D.letters w + k < D.letters u → P.weights u = 0

/-- A probability vector on pairs uses only strings within the additional letter allowance. -/
def pairBudget (w : W) (k : ℕ) (P : StdSimplex ℝ (W × W)) : Prop :=
  ∀ u, D.letters w + k < max (D.letters u.1) (D.letters u.2) → P.weights u = 0

/-- The lattice-sum allowance for the tower. -/
noncomputable def latticeError (C₁ : ℝ) : ℝ :=
  (C₁ * D.separation ^ (-((D.exponent : ℝ) - 5 / 2))) ^ f

/-- The kernel on a fixed block size, with the prefix and final pivot as separate indices. -/
def blockKernel {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) :
    Matrix (Y × S) (Y × S) ℂ :=
  (D.kernel i).submatrix
    (fun p : Y × S => Point.snoc p.1 hj p.2)
    (fun p : Y × S => Point.snoc p.1 hj p.2)

theorem majorant_def (r : Fin f → ℝ) (x : E) :
    D.majorant r x = ∏ v, min 1 ((r v / D.absAt v x) ^ D.exponent) := (rfl)

theorem pairing_def (ε : ℝ) {i : ℕ} (w : W) (Y : Finset (Point Eˣ i)) (κ : Matrix Y Y ℂ) :
    D.pairing ε w Y κ = (∑ p, ∑ q, κ p q * D.gram ε i w p q).re / D.weight w := (rfl)

theorem slice_eq_submatrix {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j)) (t : Eˣ) :
    D.slice hj Y t = (D.kernel i).submatrix (fun p : Y => Point.snoc p hj t)
      (fun p : Y => Point.snoc p hj t) := (rfl)

theorem blockKernel_eq_submatrix {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j))
    (S : Finset Eˣ) :
    D.blockKernel hj Y S = (D.kernel i).submatrix (fun p : Y × S => Point.snoc p.1 hj p.2)
      (fun p : Y × S => Point.snoc p.1 hj p.2) := (rfl)

theorem pairing_eq_hadamardPairing (ε : ℝ) {i : ℕ} (w : W) (Y : Finset (Point Eˣ i))
    (κ : Matrix Y Y ℂ) :
    D.pairing ε w Y κ = Matrix.hadamardPairing ((D.gram ε i w).submatrix (↑) (↑)) κ
      (D.weight w) := by
  simp only [pairing_def, Matrix.hadamardPairing_def, Matrix.submatrix_apply,
    RCLike.re_to_complex]

/-- The pairing with a positive semidefinite matrix is nonnegative when the restricted
regularized Gram kernel is positive semidefinite. -/
theorem pairing_nonneg {ε : ℝ} {i : ℕ} {w : W} {Y : Finset (Point Eˣ i)} {κ : Matrix Y Y ℂ}
    (hG : ((D.gram ε i w).submatrix (↑) (↑) : Matrix Y Y ℂ).PosSemidef)
    (hκ : κ.PosSemidef) :
    0 ≤ D.pairing ε w Y κ := by
  rw [pairing_eq_hadamardPairing]
  exact Matrix.hadamardPairing_nonneg hG hκ (D.weight_pos w).le

theorem blockPairing_def (ε : ℝ) {i j : ℕ} (hj : j < i) (w : W) (Y : Finset (Point Eˣ j))
    (κ : Matrix Y Y ℂ) (t u : Eˣ) :
    D.blockPairing ε hj w Y κ t u =
      (∑ p, ∑ q, κ p q * D.gram ε i w (.snoc p hj t) (.snoc q hj u)) / (D.weight w : ℂ) := (rfl)

/-- The real diagonal block pairing is the Hadamard pairing with the restricted Gram kernel. -/
theorem re_blockPairing_eq_hadamardPairing {E W : Type*} [Field E] {L f : ℕ}
    (D : TowerData E W L f) {i j : ℕ} (hj : j < i) (ε : ℝ) (w : W)
    (Y : Finset (Point Eˣ j)) (κ : Matrix Y Y ℂ) (t : Eˣ) :
    (D.blockPairing ε hj w Y κ t t).re =
      Matrix.hadamardPairing ((D.gram ε i w).submatrix (fun p : Y => Point.snoc p hj t)
        (fun p : Y => Point.snoc p hj t)) κ (D.weight w) := by
  simp only [blockPairing_def, Matrix.hadamardPairing_def, Complex.div_ofReal_re,
    Matrix.submatrix_apply, RCLike.re_to_complex]

@[simp] theorem slice_apply {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j)) (t : Eˣ)
    (p q : Y) : D.slice hj Y t p q = D.kernel i (.snoc p hj t) (.snoc q hj t) := (rfl)

@[simp] theorem blockKernel_apply {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j))
    (S : Finset Eˣ) (p q : Y × S) :
    D.blockKernel hj Y S p q = D.kernel i (.snoc p.1 hj p.2) (.snoc q.1 hj q.2) := (rfl)

@[simp] theorem mem_cosetPivots {B : AddSubgroup E} {S : Finset Eˣ} {a : E ⧸ B} {t : Eˣ} :
    t ∈ cosetPivots B S a ↔ t ∈ S ∧ QuotientAddGroup.mk (t : E) = a := by
  classical
  unfold cosetPivots
  exact Finset.mem_filter

theorem cosetPivots_eq_filter (B : AddSubgroup E) (S : Finset Eˣ) (a : E ⧸ B)
    [DecidablePred fun t : Eˣ => (QuotientAddGroup.mk (t : E) : E ⧸ B) = a] :
    cosetPivots B S a = S.filter (fun t : Eˣ => (QuotientAddGroup.mk (t : E) : E ⧸ B) = a) := by
  ext t
  rw [mem_cosetPivots, Finset.mem_filter]

theorem stringBudget_iff {w : W} {k : ℕ} {P : StdSimplex ℝ W} :
    D.stringBudget w k P ↔ ∀ u, D.letters w + k < D.letters u → P.weights u = 0 := (Iff.rfl)

theorem pairBudget_iff {w : W} {k : ℕ} {P : StdSimplex ℝ (W × W)} :
    D.pairBudget w k P ↔
      ∀ u, D.letters w + k < max (D.letters u.1) (D.letters u.2) → P.weights u = 0 := (Iff.rfl)

theorem latticeError_def (C₁ : ℝ) :
    D.latticeError C₁ = (C₁ * D.separation ^ (-((D.exponent : ℝ) - 5 / 2))) ^ f := (rfl)

end TowerData

open TowerData

/-- The hypotheses of the abstract tower inequality `TauCeti.LargeSieve.tower_inequality` on
tower data `D`: positivity and support of the kernels, periodicity of the kernel slices, the wave
and Poisson bounds for unit blocks, the lift bound for distinct pivots, the block bound for
larger blocks, the lattice sums of the majorants and the limit of the level-zero Gram entry.

For a prefix at level `j` of a point at level `i`, the final block starts at level `j + 1` and
has size `i - j`. The parameters are the lattice-sum constant `C₁`, which enters through
`TowerData.latticeError`, the block constant `C₄`, and the limit `jmath` of the normalized
level-zero Gram entry of a string as the regularization `ε` tends to `0` from above. -/
structure TowerBounds {E W : Type*} [Field E] [Fintype W] {L f : ℕ}
    (D : TowerData E W L f) (C₁ C₄ jmath : ℝ) : Prop where
  /-- The decay exponent is at least `4`. -/
  exponent_ge : 4 ≤ D.exponent
  /-- The lattices are separated by a positive amount. -/
  separation_pos : 0 < D.separation
  /-- The periodization error at each positive level is nonnegative. -/
  errorOn_nonneg : ∀ i, 0 ≤ D.errorOn i
  /-- The volume factor of each proper prefix of a block lies in `[0, separation ^ (-2 f)]`. -/
  volume_mem : ∀ b s, 1 ≤ b → 1 ≤ s → b + s ≤ L + 1 →
    D.volume b s ∈ Set.Icc (0 : ℝ) (D.separation ^ (2 * f))⁻¹
  /-- The kernel at each level is positive semidefinite. -/
  kernel_posSemidef : ∀ i ≤ L + 1, (D.kernel i).PosSemidef
  /-- The kernel at level `0` is `1` at the empty point. -/
  kernel_zero : D.kernel 0 .nil .nil = 1
  /-- The Gram kernels at positive regularization are positive semidefinite. -/
  gram_posSemidef : ∀ ε > 0, ∀ i ≤ L + 1, ∀ w, (D.gram ε i w).PosSemidef
  /-- On two points whose prefixes have the same level `j` and whose final pivots are distinct,
  a nonzero kernel value requires that the final block is not a unit block at the top level and
  that the inverse pivots differ by an element of the support lattice of the block. -/
  support : ∀ {i j} (hj : j < i), i ≤ L + 1 →
    ∀ (p q : Point Eˣ j) (t u : Eˣ), t ≠ u →
    D.kernel i (.snoc p hj t) (.snoc q hj u) ≠ 0 →
    (i ≠ L + 1 ∨ i - j ≠ 1) ∧ (↑t⁻¹ : E) - (↑u⁻¹ : E) ∈ D.supportLattice (j + 1) (i - j)
  /-- For all pivot sets `Sg`, the diagonal slices of the kernel on prefixes fitting `Sg` are
  dominated by majorants `Th i j t` that depend only on the coset of the final pivot `t`
  modulo the periodicity lattice, and whose sum over pivots in distinct cosets is at most
  `1 + error i` times the kernel at the prefix level. -/
  periodic : ∀ Sg : ℕ → ℕ → Finset Eˣ,
    ∃ Th : (i j : ℕ) → Eˣ → Matrix (Point Eˣ j) (Point Eˣ j) ℂ,
      ∀ {i j} (hj : j < i), i ≤ L + 1 →
      ∀ (Y : Finset (Point Eˣ j)), (∀ p ∈ Y, p.Fits (fun b s => Sg b s)) →
      (∀ t ∈ Sg (j + 1) (i - j),
        (((Th i j t).submatrix (↑) (↑) : Matrix Y Y ℂ) - D.slice hj Y t).PosSemidef) ∧
      (∀ t ∈ Sg (j + 1) (i - j), ∀ u ∈ Sg (j + 1) (i - j),
        QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E) =
          QuotientAddGroup.mk (u : E) →
        ((Th i j t).submatrix (↑) (↑) : Matrix Y Y ℂ) = (Th i j u).submatrix (↑) (↑)) ∧
      (∀ S ⊆ Sg (j + 1) (i - j),
        Set.InjOn (fun t : Eˣ => QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E))
          (S : Set Eˣ) →
        (((1 + D.error i : ℝ) : ℂ) • ((D.kernel j).submatrix (↑) (↑) : Matrix Y Y ℂ) -
          ∑ t ∈ S, ((Th i j t).submatrix (↑) (↑) : Matrix Y Y ℂ)).PosSemidef)
  /-- The wave bound: at a positive level, for a string within the letter budget, the zero
  Fourier coefficient of the pairing is the pairing itself, and each nonzero coefficient
  on the dual lattice is bounded by the wave majorant times the average pairing over one
  of `2 ^ f` probability vectors of strings using at most `exponent` more letters. -/
  wave : ∀ ε > 0, ∀ i, 1 ≤ i → i ≤ L + 1 → ∀ w,
    D.letters w + D.exponent ≤ 4 * D.exponent * (L + 1) →
    ∃ P : Fin (2 ^ f) → StdSimplex ℝ W, (∀ a, D.stringBudget w D.exponent (P a)) ∧
      ∀ (Y : Finset (Point Eˣ (i - 1))) (κ : Matrix Y Y ℂ), κ.PosSemidef →
        D.frequency ε i w Y κ 0 = (D.pairing ε w Y κ : ℂ) ∧
        ∀ x ∈ D.dualLattice i, x ≠ 0 →
          ∃ a, ‖D.frequency ε i w Y κ x‖ ≤ D.majorant (D.waveScale i) x *
            ∑ u, (P a).weights u * D.pairing ε u Y κ
  /-- The Poisson bound for unit blocks: the sum of the diagonal block pairings over the
  pivots of one coset is at most the zero Fourier coefficient plus any bound `B` for the
  sum of the nonzero coefficients on the dual lattice. -/
  poisson : ∀ ε > 0, ∀ j, j + 1 ≤ L + 1 →
    ∀ w (Y : Finset (Point Eˣ j)) (κ : Matrix Y Y ℂ), κ.PosSemidef →
    ∀ B : ℝ, (∀ S : Finset E, (∀ x ∈ S, x ∈ D.dualLattice (j + 1) ∧ x ≠ 0) →
      ∑ x ∈ S, ‖D.frequency ε (j + 1) w Y κ x‖ ≤ B) →
    ∀ (S : Finset Eˣ) (a : E ⧸ D.lattice (j + 1) 1),
      ∑ t ∈ cosetPivots (D.lattice (j + 1) 1) S a,
        (D.blockPairing ε (Nat.lt_succ_self j) w Y κ t t).re ≤
        ‖D.frequency ε (j + 1) w Y κ 0‖ + B
  /-- The lift bound: away from the top-level unit blocks, an off-diagonal block pairing at
  distinct pivots `t`, `u` is bounded by the lift majorant at the difference of the
  inverse pivots times the average, over one of `3 ^ f` probability vectors of pairs of
  strings using at most `exponent` more letters, of the mean of the two diagonal pairings.
  The probability vectors may depend on the prefix set `Y`. -/
  lift : ∀ ε > 0, ∀ {i j} (hj : j < i), i ≤ L + 1 → (i ≠ L + 1 ∨ i - j ≠ 1) → ∀ w
    (Y : Finset (Point Eˣ j)),
    ∃ P : Fin (3 ^ f) → StdSimplex ℝ (W × W), (∀ a, D.pairBudget w D.exponent (P a)) ∧
      ∀ (S : Finset Eˣ) (κ : Matrix (Y × S) (Y × S) ℂ),
      κ.PosSemidef → ∀ t u : S, t ≠ u →
      ∃ a, ‖D.blockPairing ε hj w Y (κ.submatrix (fun p => (p, t)) (fun q => (q, u)))
        t u‖ ≤ D.majorant (D.liftScale (j + 1) (i - j)) ((↑(t.val)⁻¹ : E) - (↑(u.val)⁻¹ : E)) *
          ∑ v, (P a).weights v * (
            ((D.blockPairing ε hj v.1 Y (κ.submatrix (fun p => (p, t)) (fun q => (q, t)))
              t t).re +
             (D.blockPairing ε hj v.2 Y (κ.submatrix (fun p => (p, u)) (fun q => (q, u)))
              u u).re) / 2)
  /-- The block bound for blocks of size at least `2`: for a string within the letter budget,
  the sum of the diagonal block pairings over the pivots of one coset is at most
  `C₄ ^ (f * (i - j))` times the product of the volume factors times the average
  pairing over a probability vector of strings within the larger letter allowance. The
  probability vector may depend on the prefix set `Y`. -/
  block : ∀ ε > 0, ∀ {i j} (hj : j < i), i ≤ L + 1 → 2 ≤ i - j → ∀ w,
    D.letters w + (i - j + 1) * D.exponent ≤ 4 * D.exponent * (L + 1) →
    ∀ Y : Finset (Point Eˣ j),
    ∃ P : StdSimplex ℝ W, D.stringBudget w ((i - j + 1) * D.exponent) P ∧
      ∀ (κ : Matrix Y Y ℂ), κ.PosSemidef →
      ∀ (S : Finset Eˣ) (a : E ⧸ D.lattice (j + 1) (i - j)),
      ∑ t ∈ cosetPivots (D.lattice (j + 1) (i - j)) S a,
        (D.blockPairing ε hj w Y κ t t).re ≤
        C₄ ^ (f * (i - j)) * (∏ k ∈ Finset.Ico 1 (i - j), D.volume (j + 1) k) *
          ∑ u, P.weights u * D.pairing ε u Y κ
  /-- The wave majorant summed over finitely many nonzero dual-lattice points at a positive
  level is at most the lattice-sum allowance `D.latticeError C₁`. -/
  wave_sum : ∀ i, 1 ≤ i → i ≤ L + 1 → ∀ S : Finset E,
    (∀ x ∈ S, x ∈ D.dualLattice i ∧ x ≠ 0) →
    ∑ x ∈ S, D.majorant (D.waveScale i) x ≤ D.latticeError C₁
  /-- The lift majorant summed over finitely many nonzero support-lattice points of a block
  away from the top-level unit blocks is at most `D.latticeError C₁`. -/
  lift_sum : ∀ {i j}, j < i → i ≤ L + 1 → (i ≠ L + 1 ∨ i - j ≠ 1) →
    ∀ S : Finset E, (∀ x ∈ S, x ∈ D.supportLattice (j + 1) (i - j) ∧ x ≠ 0) →
    ∑ x ∈ S, D.majorant (D.liftScale (j + 1) (i - j)) x ≤ D.latticeError C₁
  /-- For a string within the letter budget, the normalized level-zero Gram entry at the
  empty point tends to `jmath` as `ε` tends to `0` from above. -/
  level_zero : ∀ w, D.letters w ≤ 4 * D.exponent * (L + 1) →
    Tendsto (fun ε => (D.gram ε 0 w .nil .nil).re / D.weight w) (𝓝[>] 0) (𝓝 jmath)

namespace TowerBounds

variable {E W : Type*} [Field E] [Fintype W] {L f : ℕ} {D : TowerData E W L f} {C₁ C₄ jmath : ℝ}

/-- The periodization error is nonnegative at every level, since it is `0` off the positive
levels of the tower. -/
theorem error_nonneg (H : TowerBounds D C₁ C₄ jmath) (i : ℕ) : 0 ≤ D.error i := by
  by_cases hi : i ∈ Set.Icc 1 (L + 1)
  · exact D.error_coe ⟨i, hi⟩ ▸ H.errorOn_nonneg ⟨i, hi⟩
  · rw [D.error_of_notMem hi]

/-- The lattice-sum allowance is nonnegative, since it bounds the empty sum of wave majorants. -/
theorem latticeError_nonneg (H : TowerBounds D C₁ C₄ jmath) : 0 ≤ D.latticeError C₁ := by
  simpa using H.wave_sum 1 le_rfl (by omega) ∅ (by simp)

/-- The diagonal slices of the kernel at a level of the tower are positive semidefinite. -/
theorem slice_posSemidef (H : TowerBounds D C₁ C₄ jmath) {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1)
    (Y : Finset (Point Eˣ j)) (t : Eˣ) : (D.slice hj Y t).PosSemidef := by
  rw [slice_eq_submatrix]
  exact (H.kernel_posSemidef i hi).submatrix _

end TowerBounds

end TauCeti.LargeSieve
