/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Analysis.Matrix.HadamardPairing

/-!
# Data and hypotheses of the abstract large sieve for a tower

A point of the tower is a list of positive-size blocks with pivots in `Eˣ`, graded by total
size (`Point`). The structure `TowerData` collects the kernels, the regularized Gram kernels of
strings, the lattices and the scales of a tower, and `TowerBounds` collects the support,
periodicity, wave, Poisson, lift and block hypotheses under which the tower inequality in
`TauCeti.Analysis.Fourier.LargeSieve.Tower` holds.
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

/-- Transform the pivots without changing the block sizes. -/
def map (f : T → U) : {i : ℕ} → Point T i → Point U i
  | _, .nil => .nil
  | _, .snoc h hj t => .snoc (map f h) hj (f t)

/-- A point lies in a pivot tower when every pivot lies in its block's finite pivot set. -/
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
    cases q with
    | nil => rfl
    | snoc _ hj _ => omega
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

@[simp] theorem fits_map (f : T → U) (S : ℕ → ℕ → Set U) {i : ℕ} (p : Point T i) :
    (map f p).Fits S ↔ p.Fits fun a b => f ⁻¹' S a b := by
  induction p with
  | nil => simp
  | snoc h hj t ih => simp [ih]

@[simp] theorem equivLast_snoc {i j : ℕ} (h : Point T j) (hj : j < i + 1) (t : T) :
    equivLast i (snoc h hj t) = ⟨⟨j, hj⟩, h, t⟩ := (rfl)

@[simp] theorem equivLast_symm_apply (i : ℕ) (x : Σ j : Fin (i + 1), Point T j × T) :
    (equivLast i).symm x = snoc x.2.1 x.1.isLt x.2.2 := (rfl)

private def equivZero : Point T 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .nil
  left_inv := by
    intro p
    cases p with
    | nil => rfl
    | snoc _ hj _ => omega
  right_inv := by rintro ⟨⟩; rfl

/-- There are finitely many points at a fixed level over a finite set of pivots. -/
noncomputable def fintype [Fintype T] (i : ℕ) : Fintype (Point T i) :=
  match i with
  | 0 => Fintype.ofEquiv Unit equivZero.symm
  | i + 1 => by
    letI (j : Fin (i + 1)) : Fintype (Point T j) := fintype j
    exact Fintype.ofEquiv _ (equivLast i).symm
termination_by i
decreasing_by exact j.isLt

attribute [instance] fintype

end Point

/-- The data of a tower of height `L + 1` with `f` lattice coordinates and a finite string
index type `W`. Regularization is indexed by the positive reals in the hypotheses. -/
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
  /-- The tower kernel on the points of level `i`. -/
  kernel : (i : ℕ) → Matrix (Point Eˣ i) (Point Eˣ i) ℂ
  /-- The Gram kernel `gram ε i w` of string `w` on level `i`, at regularization `ε`. -/
  gram : ℝ → (i : ℕ) → W → Matrix (Point Eˣ i) (Point Eˣ i) ℂ
  /-- The periodicity lattice `lattice b s` for a final block of size `s` at level `b`. -/
  lattice : ℕ → ℕ → AddSubgroup E
  /-- The lattice `supportLattice b s` containing the differences of inverse pivots on which
  the kernel is supported, for a final block of size `s` at level `b`. -/
  supportLattice : ℕ → ℕ → AddSubgroup E
  /-- The dual lattice at level `i`, containing the frequencies of the wave and Poisson bounds. -/
  dualLattice : ℕ → AddSubgroup E
  /-- The coordinate scales of the wave majorant at level `i`. -/
  waveScale : ℕ → Fin f → ℝ
  /-- The coordinate scales of the lift majorant for a final block of size `s` at level `b`. -/
  liftScale : ℕ → ℕ → Fin f → ℝ
  /-- The relative periodization error at level `i`. -/
  error : ℕ → ℝ
  /-- The separation of the lattices, which controls the lattice sums and the volumes. -/
  separation : ℝ
  /-- The volume factor `volume b k` entering the block bound for blocks starting at level `b`. -/
  volume : ℕ → ℕ → ℝ
  /-- The Fourier coefficient at `x` of the pairing of `κ` on prefixes `Y` with the Gram kernel
  `gram ε i w`. For admissible indices and strings and positive semidefinite `κ`,
  `TowerBounds.wave` requires its zero coefficient to be the pairing itself. -/
  frequency : ℝ → (i : ℕ) → W → (Y : Finset (Point Eˣ (i - 1))) →
    Matrix Y Y ℂ → E → ℂ

namespace TowerData

variable {E W : Type*} [Field E] {L f : ℕ} (D : TowerData E W L f)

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

/-- Restrict a kernel to a finite set. -/
def restrict {P : Type*} (M : Matrix P P ℂ) (Y : Finset P) : Matrix Y Y ℂ :=
  M.submatrix Subtype.val Subtype.val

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

theorem restrict_eq_submatrix {P : Type*} (M : Matrix P P ℂ) (Y : Finset P) :
    restrict M Y = M.submatrix Subtype.val Subtype.val := (rfl)

theorem pairing_def (ε : ℝ) {i : ℕ} (w : W) (Y : Finset (Point Eˣ i)) (κ : Matrix Y Y ℂ) :
    D.pairing ε w Y κ = (∑ p, ∑ q, κ p q * D.gram ε i w p q).re / D.weight w := (rfl)

theorem slice_eq_submatrix {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j)) (t : Eˣ) :
    D.slice hj Y t = (D.kernel i).submatrix (fun p : Y => Point.snoc p hj t)
      (fun p : Y => Point.snoc p hj t) := (rfl)

theorem blockKernel_eq_submatrix {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j))
    (S : Finset Eˣ) :
    D.blockKernel hj Y S = (D.kernel i).submatrix (fun p : Y × S => Point.snoc p.1 hj p.2)
      (fun p : Y × S => Point.snoc p.1 hj p.2) := (rfl)

@[simp] theorem restrict_apply {P : Type*} (M : Matrix P P ℂ) (Y : Finset P) (p q : Y) :
    restrict M Y p q = M p q := (rfl)

theorem pairing_eq_hadamardPairing (ε : ℝ) {i : ℕ} (w : W) (Y : Finset (Point Eˣ i))
    (κ : Matrix Y Y ℂ) :
    D.pairing ε w Y κ = Matrix.hadamardPairing (restrict (D.gram ε i w) Y) κ (D.weight w) := by
  rw [Matrix.hadamardPairing_def]
  rfl

/-- The pairing with a positive semidefinite matrix is nonnegative when the restricted
regularized Gram kernel is positive semidefinite. -/
theorem pairing_nonneg {ε : ℝ} {i : ℕ} {w : W} {Y : Finset (Point Eˣ i)} {κ : Matrix Y Y ℂ}
    (hG : (restrict (D.gram ε i w) Y).PosSemidef) (hκ : κ.PosSemidef) :
    0 ≤ D.pairing ε w Y κ := by
  rw [pairing_eq_hadamardPairing]
  exact Matrix.hadamardPairing_nonneg hG hκ (D.weight_pos w).le

theorem blockPairing_def (ε : ℝ) {i j : ℕ} (hj : j < i) (w : W) (Y : Finset (Point Eˣ j))
    (κ : Matrix Y Y ℂ) (t u : Eˣ) :
    D.blockPairing ε hj w Y κ t u =
      (∑ p, ∑ q, κ p q * D.gram ε i w (.snoc p hj t) (.snoc q hj u)) / (D.weight w : ℂ) := (rfl)

@[simp] theorem slice_apply {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j)) (t : Eˣ)
    (p q : Y) : D.slice hj Y t p q = D.kernel i (.snoc p hj t) (.snoc q hj t) := (rfl)

@[simp] theorem blockKernel_apply {i j : ℕ} (hj : j < i) (Y : Finset (Point Eˣ j))
    (S : Finset Eˣ) (p q : Y × S) :
    D.blockKernel hj Y S p q = D.kernel i (.snoc p.1 hj p.2) (.snoc q.1 hj q.2) := (rfl)

theorem mem_cosetPivots {B : AddSubgroup E} {S : Finset Eˣ} {a : E ⧸ B} {t : Eˣ} :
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

/-- The abstract support, periodicity, wave, Poisson, lift and block hypotheses.
For a prefix at level `j` of a point at level `i`, the final block has size `i - j`. -/
structure TowerBounds {E W : Type*} [Field E] [Fintype W] {L f : ℕ}
    (D : TowerData E W L f) (C₁ C₄ jmath : ℝ) : Prop where
  exponent_ge : 4 ≤ D.exponent
  separation_pos : 0 < D.separation
  error_mem : ∀ i, D.error i ∈ Set.Icc (0 : ℝ) 1
  volume_mem : ∀ b s, 1 ≤ b → 1 ≤ s → b + s ≤ L + 2 →
    D.volume b s ∈ Set.Icc (0 : ℝ) (D.separation ^ (2 * f))⁻¹
  kernel_pos : ∀ i ≤ L + 1, ∀ Y : Finset (Point Eˣ i), (restrict (D.kernel i) Y).PosSemidef
  kernel_zero : D.kernel 0 .nil .nil = 1
  gram_pos : ∀ ε > 0, ∀ i ≤ L + 1, ∀ w Y, (restrict (D.gram ε i w) Y).PosSemidef
  support : ∀ {i j} (hj : j < i), i ≤ L + 1 →
    ∀ (p q : Point Eˣ j) (t u : Eˣ), t ≠ u →
    D.kernel i (.snoc p hj t) (.snoc q hj u) ≠ 0 →
    (i ≠ L + 1 ∨ i - j ≠ 1) ∧ (↑t⁻¹ : E) - (↑u⁻¹ : E) ∈ D.supportLattice (j + 1) (i - j)
  periodic : ∀ Sg : ℕ → ℕ → Finset Eˣ,
    ∃ Th : (i j : ℕ) → Eˣ → Matrix (Point Eˣ j) (Point Eˣ j) ℂ,
      ∀ {i j} (hj : j < i), i ≤ L + 1 →
      ∀ (Y : Finset (Point Eˣ j)), (∀ p ∈ Y, p.Fits (fun b s => Sg b s)) →
      (∀ t ∈ Sg (j + 1) (i - j),
        (restrict (Th i j t) Y - D.slice hj Y t).PosSemidef) ∧
      (∀ t ∈ Sg (j + 1) (i - j), ∀ u ∈ Sg (j + 1) (i - j),
        QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E) =
          QuotientAddGroup.mk (u : E) →
        restrict (Th i j t) Y = restrict (Th i j u) Y) ∧
      (∀ S ⊆ Sg (j + 1) (i - j),
        Set.InjOn (fun t : Eˣ => QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E))
          (S : Set Eˣ) →
        (((1 + D.error i : ℝ) : ℂ) • restrict (D.kernel j) Y -
          ∑ t ∈ S, restrict (Th i j t) Y).PosSemidef)
  wave : ∀ ε > 0, ∀ i, 1 ≤ i → i ≤ L + 1 → ∀ w,
    D.letters w + D.exponent ≤ 4 * D.exponent * (L + 1) →
    ∃ P : Fin (2 ^ f) → StdSimplex ℝ W, (∀ a, D.stringBudget w D.exponent (P a)) ∧
      ∀ (Y : Finset (Point Eˣ (i - 1))) (κ : Matrix Y Y ℂ), κ.PosSemidef →
        D.frequency ε i w Y κ 0 = (D.pairing ε w Y κ : ℂ) ∧
        ∀ x ∈ D.dualLattice i, x ≠ 0 →
          ∃ a, ‖D.frequency ε i w Y κ x‖ ≤ D.majorant (D.waveScale i) x *
            ∑ u, (P a).weights u * D.pairing ε u Y κ
  poisson : ∀ ε > 0, ∀ j, j + 1 ≤ L + 1 →
    ∀ w (Y : Finset (Point Eˣ j)) (κ : Matrix Y Y ℂ), κ.PosSemidef →
    ∀ B : ℝ, (∀ S : Finset E, (∀ x ∈ S, x ∈ D.dualLattice (j + 1) ∧ x ≠ 0) →
      ∑ x ∈ S, ‖D.frequency ε (j + 1) w Y κ x‖ ≤ B) →
    ∀ (S : Finset Eˣ) (a : E ⧸ D.lattice (j + 1) 1),
      ∑ t ∈ cosetPivots (D.lattice (j + 1) 1) S a,
        (D.blockPairing ε (Nat.lt_succ_self j) w Y κ t t).re ≤
        ‖D.frequency ε (j + 1) w Y κ 0‖ + B
  lift : ∀ ε > 0, ∀ {i j} (hj : j < i), i ≤ L + 1 → (i ≠ L + 1 ∨ i - j ≠ 1) → ∀ w,
    ∃ P : Fin (3 ^ f) → StdSimplex ℝ (W × W), (∀ a, D.pairBudget w D.exponent (P a)) ∧
      ∀ (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (κ : Matrix (Y × S) (Y × S) ℂ),
      κ.PosSemidef → ∀ t u : S, t ≠ u →
      ∃ a, ‖D.blockPairing ε hj w Y (κ.submatrix (fun p => (p, t)) (fun q => (q, u)))
        t u‖ ≤ D.majorant (D.liftScale (j + 1) (i - j)) ((↑(t.val)⁻¹ : E) - (↑(u.val)⁻¹ : E)) *
          ∑ v, (P a).weights v * (
            ((D.blockPairing ε hj v.1 Y (κ.submatrix (fun p => (p, t)) (fun q => (q, t)))
              t t).re +
             (D.blockPairing ε hj v.2 Y (κ.submatrix (fun p => (p, u)) (fun q => (q, u)))
              u u).re) / 2)
  block : ∀ ε > 0, ∀ {i j} (hj : j < i), i ≤ L + 1 → 2 ≤ i - j → ∀ w,
    D.letters w + (i - j + 1) * D.exponent ≤ 4 * D.exponent * (L + 1) →
    ∃ P : StdSimplex ℝ W, D.stringBudget w ((i - j + 1) * D.exponent) P ∧
      ∀ (Y : Finset (Point Eˣ j)) (κ : Matrix Y Y ℂ), κ.PosSemidef →
      ∀ (S : Finset Eˣ) (a : E ⧸ D.lattice (j + 1) (i - j)),
      ∑ t ∈ cosetPivots (D.lattice (j + 1) (i - j)) S a,
        (D.blockPairing ε hj w Y κ t t).re ≤
        C₄ ^ (f * (i - j)) * (∏ k ∈ Finset.Ico 1 (i - j), D.volume (j + 1) k) *
          ∑ u, P.weights u * D.pairing ε u Y κ
  wave_sum : ∀ i, 1 ≤ i → i ≤ L + 1 → ∀ S : Finset E,
    (∀ x ∈ S, x ∈ D.dualLattice i ∧ x ≠ 0) →
    ∑ x ∈ S, D.majorant (D.waveScale i) x ≤ D.latticeError C₁
  lift_sum : ∀ {i j}, j < i → i ≤ L + 1 → (i ≠ L + 1 ∨ i - j ≠ 1) →
    ∀ S : Finset E, (∀ x ∈ S, x ∈ D.supportLattice (j + 1) (i - j) ∧ x ≠ 0) →
    ∑ x ∈ S, D.majorant (D.liftScale (j + 1) (i - j)) x ≤ D.latticeError C₁
  level_zero : ∀ w, D.letters w ≤ 4 * D.exponent * (L + 1) →
    Tendsto (fun ε => (D.gram ε 0 w .nil .nil).re / D.weight w) (𝓝[>] 0) (𝓝 jmath)

end TauCeti.LargeSieve
