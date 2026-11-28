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
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# The abstract large sieve for a tower

The points are lists of positive-size blocks, graded by total size. At each level the
positive semidefinite kernels are controlled on pivot cosets by a Poisson bound for
unit blocks and a block bound for larger blocks. Off-diagonal pivot pairs are controlled
by the lift and lattice-sum bounds.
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
  exponent : ℕ
  absAt : Fin f → E → ℝ
  letters : W → ℕ
  empty : W
  empty_letters : letters empty = 0
  weight : W → ℝ
  weight_pos : ∀ w, 0 < weight w
  empty_weight : weight empty = 1
  kernel : (i : ℕ) → Matrix (Point Eˣ i) (Point Eˣ i) ℂ
  gram : ℝ → (i : ℕ) → W → Matrix (Point Eˣ i) (Point Eˣ i) ℂ
  lattice : ℕ → ℕ → AddSubgroup E
  supportLattice : ℕ → ℕ → AddSubgroup E
  dualLattice : ℕ → AddSubgroup E
  waveScale : ℕ → Fin f → ℝ
  liftScale : ℕ → ℕ → Fin f → ℝ
  error : ℕ → ℝ
  separation : ℝ
  volume : ℕ → ℕ → ℝ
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

end TowerData

open TowerData

/-- The abstract support, periodicity, wave, Poisson, lift and block hypotheses.
For a prefix at level `j` of a point at level `i`, the final block has size `i - j`. -/
structure TowerBounds {E W : Type*} [Field E] [Fintype W] {L f : ℕ}
    (D : TowerData E W L f) (C₁ C₄ jmath : ℝ) : Prop where
  exponent_ge : 4 ≤ D.exponent
  separation_pos : 0 < D.separation
  waveScale_pos : ∀ i v, 0 < D.waveScale i v
  liftScale_pos : ∀ b s v, 0 < D.liftScale b s v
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

private theorem Point.map_injective {T U : Type*} {g : T → U} (hg : Function.Injective g)
    {i : ℕ} : Function.Injective (Point.map g (i := i)) := by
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
      simp only [Point.map, Point.snoc.injEq] at h
      obtain ⟨rfl, hp, ht⟩ := h
      rw [ih (eq_of_heq hp), hg ht]

private noncomputable def towerEmbedding {T : Type*} (S : Finset T) (i : ℕ) :
    Point S i ↪ Point T i :=
  ⟨Point.map Subtype.val, Point.map_injective Subtype.val_injective⟩

private noncomputable def towerLevel {T : Type*} (S : Finset T) (i : ℕ) : Finset (Point T i) :=
  Finset.univ.map (towerEmbedding S i)

private noncomputable def towerLevelEquiv {T : Type*} (S : Finset T) (i : ℕ) :
    Point S i ≃ towerLevel S i := by
  let e : Point S i ≃ (Finset.univ : Finset (Point S i)) :=
    ⟨fun p => ⟨p, Finset.mem_univ p⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  exact e.trans (Finset.equivMap (towerEmbedding S i) Finset.univ)

private theorem fits_of_mem_towerLevel {T : Type*} (S : Finset T) {i : ℕ} {p : Point T i}
    (hp : p ∈ towerLevel S i) : p.Fits (fun _ _ => (S : Set T)) := by
  obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
  clear hp
  change (Point.map Subtype.val q).Fits _
  induction q with
  | nil => trivial
  | snoc _ _ t ih => exact ⟨ih, t.property⟩

private noncomputable def matrixPair {ι : Type*} [Fintype ι] (G K : Matrix ι ι ℂ) (w : ℝ) : ℝ :=
  (∑ p, ∑ q, K p q * G p q).re / w

private theorem matrixPair_nonneg {ι : Type*} [Fintype ι] {G K : Matrix ι ι ℂ} {w : ℝ}
    (hG : G.PosSemidef) (hK : K.PosSemidef) (hw : 0 ≤ w) : 0 ≤ matrixPair G K w := by
  classical
  apply div_nonneg _ hw
  simpa [matrixPair, dotProduct, Matrix.mulVec] using
    (hK.hadamard hG).re_dotProduct_nonneg (fun _ => 1)

private theorem matrixPair_mono {ι : Type*} [Fintype ι] {G K J : Matrix ι ι ℂ} {w : ℝ}
    (hG : G.PosSemidef) (hKJ : (J - K).PosSemidef) (hw : 0 ≤ w) :
    matrixPair G K w ≤ matrixPair G J w := by
  have h := matrixPair_nonneg hG hKJ hw
  simpa only [matrixPair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re,
    sub_div, sub_nonneg] using h

private noncomputable def matrixPairLinear {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ)
    (w : ℝ) : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun K := matrixPair G K w
  map_add' K J := by
    simp only [matrixPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re,
      add_div]
  map_smul' a K := by
    simp only [matrixPair, Matrix.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum,
      Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

private theorem re_blockPairing {E W : Type*} [Field E] {L f : ℕ} (D : TowerData E W L f)
    {i j : ℕ} (hj : j < i) (ε : ℝ) (w : W) (Y : Finset (Point Eˣ j))
    (κ : Matrix Y Y ℂ) (t : Eˣ) :
    (D.blockPairing ε hj w Y κ t t).re =
      matrixPair ((D.gram ε i w).submatrix (fun p : Y => Point.snoc p hj t)
        (fun p : Y => Point.snoc p hj t)) κ (D.weight w) := by
  simp only [blockPairing, matrixPair, Complex.div_ofReal_re, Matrix.submatrix_apply]

private theorem simplex_average_le {A : Type*} [Fintype A] (P : StdSimplex ℝ A)
    (g : A → ℝ) (B : ℝ) (h : ∀ a, P.weights a ≠ 0 → g a ≤ B) :
    ∑ a, P.weights a * g a ≤ B := by
  calc
    _ ≤ ∑ a, P.weights a * B := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : P.weights a = 0
      · simp [ha]
      · exact mul_le_mul_of_nonneg_left (h a ha) (P.weights_nonneg a)
    _ = B := by rw [← Finset.sum_mul, P.total_of_fintype, one_mul]

private theorem sum_bound_of_finite_majorants {A B : Type*} [Fintype B] (S : Finset A)
    (g m : A → ℝ) (b : B → ℝ) (δ : ℝ) (hg : ∀ x ∈ S, 0 ≤ g x) (hb : ∀ a, 0 ≤ b a)
    (h : ∀ x ∈ S, ∃ a, g x ≤ m x * b a)
    (hδ : ∀ T ⊆ S, ∑ x ∈ T, m x ≤ δ) :
    ∑ x ∈ S, g x ≤ δ * ∑ a, b a := by
  classical
  let T := S.filter (fun x => 0 ≤ m x)
  have ht : T ⊆ S := Finset.filter_subset _ _
  calc
    _ = ∑ x ∈ T, g x := by
      symm
      apply Finset.sum_subset ht
      intro x hx hxt
      have hm : m x ≤ 0 := le_of_not_ge (fun h₀ => hxt (Finset.mem_filter.mpr ⟨hx, h₀⟩))
      obtain ⟨a, ha⟩ := h x hx
      exact le_antisymm (ha.trans (mul_nonpos_of_nonpos_of_nonneg hm (hb a))) (hg x hx)
    _ ≤ ∑ x ∈ T, m x * ∑ a, b a := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨a, ha⟩ := h x (ht hx)
      exact ha.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun a _ => hb a) (Finset.mem_univ a))
        (Finset.mem_filter.mp hx).2)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hδ T ht) (Finset.sum_nonneg fun a _ => hb a)

section FiniteTower

variable {E W : Type*} [Field E] [Fintype W] {L f : ℕ} {D : TowerData E W L f}
  {C₁ C₄ jmath ε : ℝ} (H : TowerBounds D C₁ C₄ jmath) (hε : 0 < ε)

include H in
private theorem kernel_psd {i : ℕ} (hi : i ≤ L + 1) :
    (D.kernel i).PosSemidef :=
  Matrix.posSemidef_iff_submatrix_finset.mpr (H.kernel_pos i hi)

include H hε

private theorem gram_psd {i : ℕ} (hi : i ≤ L + 1) (w : W) :
    (D.gram ε i w).PosSemidef :=
  Matrix.posSemidef_iff_submatrix_finset.mpr (H.gram_pos ε hε i hi w)

private theorem pairing_nonneg {i : ℕ} (hi : i ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ i)) (κ : Matrix Y Y ℂ) (hκ : κ.PosSemidef) :
    0 ≤ D.pairing ε w Y κ :=
  matrixPair_nonneg (H.gram_pos ε hε i hi w Y) hκ (D.weight_pos w).le

private theorem diagonal_nonneg {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ j)) (κ : Matrix Y Y ℂ) (hκ : κ.PosSemidef) (t : Eˣ) :
    0 ≤ (D.blockPairing ε hj w Y κ t t).re := by
  rw [re_blockPairing]
  exact matrixPair_nonneg ((gram_psd H hε hi w).submatrix _) hκ (D.weight_pos w).le

private theorem periodic_diagonal_le {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (J : Eˣ → Matrix Y Y ℂ)
    (F : Matrix Y Y ℂ →ₗ[ℝ] ℝ) (hF : ∀ A, A.PosSemidef → 0 ≤ F A)
    (hJ : ∀ t ∈ S, (J t - D.slice hj Y t).PosSemidef)
    (hper : ∀ t ∈ S, ∀ u ∈ S,
      QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E) =
      QuotientAddGroup.mk (u : E) → J t = J u)
    (hsum : ∀ T ⊆ S, Set.InjOn
      (fun t : Eˣ => QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E))
      (T : Set Eˣ) →
      (((1 + D.error i : ℝ) : ℂ) • restrict (D.kernel j) Y - ∑ t ∈ T, J t).PosSemidef)
    (hcoset : ∀ (κ : Matrix Y Y ℂ), κ.PosSemidef → ∀ a,
      ∑ t ∈ cosetPivots (D.lattice (j + 1) (i - j)) S a,
        (D.blockPairing ε hj w Y κ t t).re ≤ F κ) :
    ∑ t ∈ S, (D.blockPairing ε hj w Y (D.slice hj Y t) t t).re ≤
      (1 + D.error i) * F (restrict (D.kernel j) Y) := by
  classical
  let cls (t : Eˣ) := QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E)
  let A := S.image cls
  have hrep (a) : ∃ r : Eˣ, a ∈ A → r ∈ S ∧ cls r = a := by
    by_cases ha : a ∈ A
    · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp ha
      exact ⟨t, fun _ => ⟨ht, he⟩⟩
    · exact ⟨1, fun ha' => (ha ha').elim⟩
  choose r hr using hrep
  have hr_inj : Set.InjOn r (A : Set _) := by
    intro a ha b hb hab
    simpa [(hr a ha).2, (hr b hb).2] using congrArg cls hab
  have hsub : A.image r ⊆ S := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact (hr a ha).1
  have hcls : Set.InjOn cls (A.image r : Set Eˣ) := by
    intro t ht u hu he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    exact congrArg r ((hr a ha).2 ▸ (hr b hb).2 ▸ he)
  have hjpos (t : Eˣ) (ht : t ∈ S) : (J t).PosSemidef := by
    have hslice : (D.slice hj Y t).PosSemidef := by
      unfold slice
      exact (kernel_psd H hi).submatrix (fun p : Y => Point.snoc p.val hj t)
    simpa only [sub_add_cancel] using (hJ t ht).add hslice
  have hmono (t : Eˣ) (ht : t ∈ S) :
      (D.blockPairing ε hj w Y (D.slice hj Y t) t t).re ≤
        (D.blockPairing ε hj w Y (J t) t t).re := by
    simp only [re_blockPairing]
    exact matrixPair_mono ((gram_psd H hε hi w).submatrix _) (hJ t ht) (D.weight_pos w).le
  apply (Finset.sum_le_sum hmono).trans
  calc
    ∑ t ∈ S, (D.blockPairing ε hj w Y (J t) t t).re =
        ∑ a ∈ A, ∑ t ∈ cosetPivots (D.lattice (j + 1) (i - j)) S a,
          (D.blockPairing ε hj w Y (J t) t t).re :=
      (Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem cls ht) _).symm
    _ ≤ ∑ a ∈ A, F (J (r a)) := by
      apply Finset.sum_le_sum
      intro a ha
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_))
        (hcoset _ (hjpos _ (hr a ha).1) a)
      have ht' : t ∈ S ∧ cls t = a := Finset.mem_filter.mp ht
      rw [hper t ht'.1 (r a) (hr a ha).1 (ht'.2.trans (hr a ha).2.symm)]
    _ = F (∑ t ∈ A.image r, J t) := by rw [map_sum, Finset.sum_image hr_inj]
    _ ≤ _ := by
      have h := hF _ (hsum _ hsub hcls)
      have hsmul : ((1 + D.error i : ℝ) : ℂ) • restrict (D.kernel j) Y =
          (1 + D.error i) • restrict (D.kernel j) Y := by
        ext p q
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      rw [hsmul, map_sub, map_smul, smul_eq_mul, sub_nonneg] at h
      exact h

private noncomputable def pairingLinear {j : ℕ} (w : W) (Y : Finset (Point Eˣ j)) :
    Matrix Y Y ℂ →ₗ[ℝ] ℝ :=
  matrixPairLinear (restrict (D.gram ε j w) Y) (D.weight w)

private noncomputable def averagePair {j : ℕ} (Y : Finset (Point Eˣ j)) (P : StdSimplex ℝ W) :
    Matrix Y Y ℂ →ₗ[ℝ] ℝ :=
  ∑ u, P.weights u • pairingLinear (D := D) (ε := ε) u Y

omit H hε in
private theorem averagePair_apply {j : ℕ} (Y : Finset (Point Eˣ j)) (P : StdSimplex ℝ W)
    (κ : Matrix Y Y ℂ) :
    averagePair (D := D) (ε := ε) Y P κ = ∑ u, P.weights u * D.pairing ε u Y κ := by
  simp [averagePair, pairingLinear, matrixPairLinear, pairing, matrixPair, restrict]

private theorem averagePair_nonneg {j : ℕ} (hj : j ≤ L + 1)
    (Y : Finset (Point Eˣ j)) (P : StdSimplex ℝ W) (κ : Matrix Y Y ℂ) (hκ : κ.PosSemidef) :
    0 ≤ averagePair (D := D) (ε := ε) Y P κ := by
  rw [averagePair_apply]
  exact Finset.sum_nonneg fun u _ =>
    mul_nonneg (P.weights_nonneg u) (pairing_nonneg H hε hj u Y κ hκ)

private noncomputable def blockLoss {E W : Type*} [Field E] {L f : ℕ}
    (D : TowerData E W L f) (C₄ : ℝ) (i j : ℕ) : ℝ :=
  C₄ ^ (f * (i - j)) * ∏ k ∈ Finset.Ico 1 (i - j), D.volume (j + 1) k

omit hε in
private theorem blockLoss_nonneg (h₄ : 1 ≤ C₄) {i j : ℕ} (hi : i ≤ L + 1) :
    0 ≤ blockLoss D C₄ i j := by
  unfold blockLoss
  refine mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun k hk => ?_)
  have hk' := Finset.mem_Ico.mp hk
  exact (H.volume_mem (j + 1) k (by omega) hk'.1 (by omega)).1

private theorem coset_unit_bound {j : ℕ} (hi : j + 1 ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (M : ℝ)
    (hbudget : D.letters w + D.exponent ≤ 4 * D.exponent * (L + 1))
    (hM : ∀ u, D.letters u ≤ D.letters w + D.exponent →
      D.pairing ε u Y (restrict (D.kernel j) Y) ≤ M) :
    ∃ F : Matrix Y Y ℂ →ₗ[ℝ] ℝ, (∀ κ, κ.PosSemidef → 0 ≤ F κ) ∧
      (∀ κ, κ.PosSemidef → ∀ a : E ⧸ D.lattice (j + 1) 1,
        ∑ t ∈ cosetPivots (D.lattice (j + 1) 1) S a,
          (D.blockPairing ε (Nat.lt_succ_self j) w Y κ t t).re ≤ F κ) ∧
      F (restrict (D.kernel j) Y) ≤ (1 + (2 : ℝ) ^ f * D.latticeError C₁) * M := by
  obtain ⟨P, hP, hwave⟩ := H.wave ε hε (j + 1) (by omega) hi w hbudget
  let F := pairingLinear (D := D) (ε := ε) w Y + D.latticeError C₁ •
    ∑ a, averagePair (D := D) (ε := ε) Y (P a)
  have hF (κ : Matrix Y Y ℂ) :
      F κ = D.pairing ε w Y κ +
        D.latticeError C₁ * ∑ a, averagePair (D := D) (ε := ε) Y (P a) κ := by
    simp [F, pairingLinear, matrixPairLinear, pairing, matrixPair, restrict]
  have hδ : 0 ≤ D.latticeError C₁ := by
    simpa using H.wave_sum (j + 1) (by omega) hi ∅ (by simp)
  have hj : j ≤ L + 1 := by omega
  refine ⟨F, fun κ hκ => ?_, fun κ hκ a => ?_, ?_⟩
  · rw [hF]
    exact add_nonneg (pairing_nonneg H hε hj w Y κ hκ) (mul_nonneg hδ
      (Finset.sum_nonneg fun a _ => averagePair_nonneg H hε hj Y (P a) κ hκ))
  · obtain ⟨hzero, hfreq⟩ := hwave Y κ hκ
    have hall (Z : Finset E) (hZ : ∀ x ∈ Z, x ∈ D.dualLattice (j + 1) ∧ x ≠ 0) :
        ∑ x ∈ Z, ‖D.frequency ε (j + 1) w Y κ x‖ ≤
          D.latticeError C₁ * ∑ a, averagePair (D := D) (ε := ε) Y (P a) κ := by
      apply sum_bound_of_finite_majorants Z _ (D.majorant (D.waveScale (j + 1))) _ _
        (fun _ _ => norm_nonneg _) (fun a => averagePair_nonneg H hε hj Y (P a) κ hκ)
      · intro x hx
        simpa only [averagePair_apply] using hfreq x (hZ x hx).1 (hZ x hx).2
      · exact fun T hT => H.wave_sum (j + 1) (by omega) hi T fun x hx => hZ x (hT hx)
    have hp := H.poisson ε hε j hi w Y κ hκ _ hall S a
    rw [hF]
    rw [hzero, Complex.norm_real, Real.norm_of_nonneg (pairing_nonneg H hε hj w Y κ hκ)] at hp
    exact hp
  · rw [hF, add_mul, one_mul, mul_assoc, mul_left_comm ((2 : ℝ) ^ f)]
    refine add_le_add (hM w (by omega)) (mul_le_mul_of_nonneg_left ?_ hδ)
    calc
      (∑ a, averagePair (D := D) (ε := ε) Y (P a) (restrict (D.kernel j) Y)) ≤
          ∑ _ : Fin (2 ^ f), M := by
        apply Finset.sum_le_sum
        intro a _
        rw [averagePair_apply]
        exact simplex_average_le _ _ M (fun u hu => hM u (le_of_not_gt fun h => hu (hP a u h)))
      _ = (2 : ℝ) ^ f * M := by simp

private theorem coset_block_bound (h₄ : 1 ≤ C₄) {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1)
    (hs : 2 ≤ i - j) (w : W) (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (M : ℝ)
    (hbudget : D.letters w + (i - j + 1) * D.exponent ≤ 4 * D.exponent * (L + 1))
    (hM : ∀ u, D.letters u ≤ D.letters w + (i - j + 1) * D.exponent →
      D.pairing ε u Y (restrict (D.kernel j) Y) ≤ M) :
    ∃ F : Matrix Y Y ℂ →ₗ[ℝ] ℝ, (∀ κ, κ.PosSemidef → 0 ≤ F κ) ∧
      (∀ κ, κ.PosSemidef → ∀ a,
        ∑ t ∈ cosetPivots (D.lattice (j + 1) (i - j)) S a,
          (D.blockPairing ε hj w Y κ t t).re ≤ F κ) ∧
      F (restrict (D.kernel j) Y) ≤ blockLoss D C₄ i j * M := by
  obtain ⟨P, hP, hblock⟩ := H.block ε hε hj hi hs w hbudget
  let F := blockLoss D C₄ i j • averagePair (D := D) (ε := ε) Y P
  have hF (κ : Matrix Y Y ℂ) : F κ =
      blockLoss D C₄ i j * ∑ u, P.weights u * D.pairing ε u Y κ := by
    simp only [F, LinearMap.smul_apply, smul_eq_mul, averagePair_apply]
  have hB := blockLoss_nonneg H h₄ (j := j) hi
  refine ⟨F, fun κ hκ => ?_, fun κ hκ a => ?_, ?_⟩
  · exact mul_nonneg hB (averagePair_nonneg H hε (by omega) Y P _ hκ)
  · rw [hF]
    exact hblock Y κ hκ S a
  · rw [hF]
    exact mul_le_mul_of_nonneg_left (simplex_average_le _ _ M
      (fun u hu => hM u (le_of_not_gt fun h => hu (hP u h)))) hB

private noncomputable def restrictedMajorant {X : Type*} (p : X → Prop) (m : X → ℝ)
    (x : X) : ℝ :=
  open Classical in if p x ∧ 0 ≤ m x then m x else 0

omit H hε in
private theorem sum_restricted_majorant {A X : Type*} [Fintype A]
    (d : A → X) (hd : Function.Injective d) (p : X → Prop) (m : X → ℝ) (B : ℝ)
    (hB : ∀ S : Finset X, (∀ x ∈ S, p x) → ∑ x ∈ S, m x ≤ B) :
    (∑ a, restrictedMajorant p m (d a)) ≤ B := by
  classical
  let T := Finset.univ.filter (fun a => p (d a) ∧ 0 ≤ m (d a))
  have hT : ∀ x ∈ T.image d, p x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2.1
  unfold restrictedMajorant
  rw [← Finset.sum_filter, ← Finset.sum_image hd.injOn]
  exact hB (T.image d) hT

private theorem block_total_le {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (A : ℝ) (hA : 0 ≤ A)
    (hdiag : ∀ u, D.letters u ≤ D.letters w + D.exponent →
      ∑ t ∈ S, (D.blockPairing ε hj u Y (D.slice hj Y t) t t).re ≤ A) :
    (∑ t : S, ∑ u : S,
        (D.blockPairing ε hj w Y ((D.blockKernel hj Y S).submatrix
          (fun p => (p, t)) (fun q => (q, u))) t u).re) ≤
      (1 + (3 : ℝ) ^ f * D.latticeError C₁) * A := by
  classical
  let N (v : W) (t u : S) : ℂ :=
    D.blockPairing ε hj v Y ((D.blockKernel hj Y S).submatrix
      (fun p => (p, t)) (fun q => (q, u))) t u
  let d (v : W) (t : S) : ℝ := (N v t t).re
  have hd (v : W) (t : S) : 0 ≤ d v t := by
    change 0 ≤ (D.blockPairing ε hj v Y (D.slice hj Y t) t t).re
    have hslice : (D.slice hj Y t).PosSemidef := by
      unfold slice
      exact (kernel_psd H hi).submatrix (fun p : Y => Point.snoc p.val hj t.val)
    exact diagonal_nonneg H hε hj hi v Y _ hslice t
  have hdA (v : W) (hv : D.letters v ≤ D.letters w + D.exponent) : ∑ t, d v t ≤ A := by
    change (∑ t : S, (D.blockPairing ε hj v Y (D.slice hj Y t.val) t.val t.val).re) ≤ A
    rw [Finset.sum_coe_sort (f := fun t => (D.blockPairing ε hj v Y (D.slice hj Y t) t t).re)]
    exact hdiag v hv
  have hδ : 0 ≤ D.latticeError C₁ := by
    simpa using H.wave_sum i (by omega) hi ∅ (by simp)
  have hzero (t u : S) (htu : t ≠ u)
      (hs : ¬ ((i ≠ L + 1 ∨ i - j ≠ 1) ∧
        (↑t.val⁻¹ : E) - (↑u.val⁻¹ : E) ∈ D.supportLattice (j + 1) (i - j))) :
      N w t u = 0 := by
    have h (p q : Y) : D.kernel i (.snoc p hj t) (.snoc q hj u) = 0 := by
      by_contra h'
      exact hs (H.support hj hi p q t u (Subtype.coe_injective.ne htu) h')
    simp [N, blockPairing, blockKernel, h]
  by_cases htop : i ≠ L + 1 ∨ i - j ≠ 1
  · obtain ⟨P, hP, hLift⟩ := H.lift ε hε hj hi htop w
    have hκ : (D.blockKernel hj Y S).PosSemidef := by
      unfold blockKernel
      exact (kernel_psd H hi).submatrix (fun p : Y × S => Point.snoc p.1.val hj p.2.val)
    let G (e : W × W → W) (t : S) := ∑ a, ∑ b, (P a).weights b * (d (e b) t / 2)
    have hd' (b : W × W) (t u : S) : 0 ≤ (d b.1 t + d b.2 u) / 2 :=
      div_nonneg (add_nonneg (hd b.1 t) (hd b.2 u)) (by norm_num)
    have hG (e : W × W → W) (t : S) : 0 ≤ G e t :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg ((P a).weights_nonneg b) (div_nonneg (hd (e b) t) (by norm_num))
    let inv (t : S) : E := (↑t.val⁻¹ : E)
    have hinv : Function.Injective inv :=
      Units.val_injective.comp (inv_injective.comp Subtype.val_injective)
    let m := D.majorant (D.liftScale (j + 1) (i - j))
    let p (x : E) := x ∈ D.supportLattice (j + 1) (i - j) ∧ x ≠ 0
    let K (t u : S) := restrictedMajorant p m (inv t - inv u)
    have hK (t u : S) : 0 ≤ K t u := by
      unfold K restrictedMajorant
      split
      · exact ‹p _ ∧ 0 ≤ m _›.2
      · exact le_rfl
    have hrow (t : S) : ∑ u, K t u ≤ D.latticeError C₁ :=
      sum_restricted_majorant (fun u => inv t - inv u)
        (fun _ _ h => hinv (sub_right_inj.mp h)) p m _
        (H.lift_sum hj hi htop)
    have hcol (u : S) : ∑ t, K t u ≤ D.latticeError C₁ :=
      sum_restricted_majorant (fun t => inv t - inv u) (fun _ _ h => hinv (sub_left_inj.mp h)) p m _
        (H.lift_sum hj hi htop)
    have hentry (t u : S) :
        (N w t u).re ≤ (if t = u then d w t else 0) + K t u * (G Prod.fst t + G Prod.snd u) := by
      by_cases he : t = u
      · subst u
        simp [K, restrictedMajorant, p, d]
      · simp only [he, ite_false, zero_add]
        by_cases hp : p (inv t - inv u)
        · obtain ⟨a, ha⟩ := hLift Y S _ hκ t u he
          change ‖N w t u‖ ≤ m (inv t - inv u) *
            ∑ v, (P a).weights v * ((d v.1 t + d v.2 u) / 2) at ha
          have hpos : 0 ≤ ∑ v, (P a).weights v * ((d v.1 t + d v.2 u) / 2) :=
            Finset.sum_nonneg fun b _ => mul_nonneg ((P a).weights_nonneg b) (hd' b t u)
          by_cases hm : 0 ≤ m (inv t - inv u)
          · simp only [K, restrictedMajorant, hp, hm, and_self, ite_true]
            refine (Complex.re_le_norm _).trans (ha.trans (mul_le_mul_of_nonneg_left ?_ hm))
            have hsum (e : W × W → W) (v : S) :
                (∑ b, (P a).weights b * (d (e b) v / 2)) ≤ G e v :=
              Finset.single_le_sum (f := fun a => ∑ b, (P a).weights b * (d (e b) v / 2))
                (fun a _ => Finset.sum_nonneg fun b _ =>
                  mul_nonneg ((P a).weights_nonneg b) (div_nonneg (hd (e b) v) (by norm_num)))
                (Finset.mem_univ a)
            simp_rw [add_div, mul_add, Finset.sum_add_distrib]
            exact add_le_add (hsum Prod.fst t) (hsum Prod.snd u)
          · simp only [K, restrictedMajorant, hp, hm, and_false, ite_false, zero_mul]
            exact (Complex.re_le_norm _).trans
              (ha.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm) hpos))
        · have hz := hzero t u he (fun h => hp ⟨h.2, sub_ne_zero.mpr (hinv.ne he)⟩)
          rw [hz, Complex.zero_re]
          exact mul_nonneg (hK t u) (add_nonneg (hG _ t) (hG _ u))
    have hgA (e : W × W → W)
        (he : ∀ b, D.letters (e b) ≤ max (D.letters b.1) (D.letters b.2)) :
        ∑ t, G e t ≤ (3 : ℝ) ^ f * (A / 2) := by
      unfold G
      rw [Finset.sum_comm]
      have hcard : (∑ _ : Fin (3 ^ f), A / 2) = (3 : ℝ) ^ f * (A / 2) := by simp
      refine (Finset.sum_le_sum (g := fun _ : Fin (3 ^ f) => A / 2) fun a _ => ?_).trans_eq hcard
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_div]
      apply simplex_average_le
      intro b hb
      have hb' : max (D.letters b.1) (D.letters b.2) ≤ D.letters w + D.exponent :=
        le_of_not_gt fun h => hb (hP a b h)
      exact div_le_div_of_nonneg_right (hdA (e b) ((he b).trans hb')) (by norm_num)
    have hmass :
        (∑ t, ∑ u, K t u * (G Prod.fst t + G Prod.snd u)) ≤
          D.latticeError C₁ * ((∑ t, G Prod.fst t) + ∑ u, G Prod.snd u) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun t u => K t u * G Prod.snd u)]
      simp_rw [← Finset.sum_mul]
      have hr := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_right (hrow t) (hG Prod.fst t)
      have hc := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_right (hcol u) (hG Prod.snd u)
      rw [← Finset.mul_sum] at hr hc
      linarith
    change (∑ t, ∑ u, (N w t u).re) ≤ _
    refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => hentry t u).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hleft := hgA Prod.fst (fun _ => le_max_left _ _)
    have hright := hgA Prod.snd (fun _ => le_max_right _ _)
    have herror := hmass.trans (mul_le_mul_of_nonneg_left (add_le_add hleft hright) hδ)
    nlinarith [hdA w (by omega)]
  · change (∑ t, ∑ u, (N w t u).re) ≤ _
    have heq (t u : S) : (N w t u).re = if t = u then d w t else 0 := by
      split_ifs with he
      · subst u
        rfl
      · rw [hzero t u he (fun h => htop h.1), Complex.zero_re]
    simp only [heq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (hdA w (by omega)).trans
      (le_mul_of_one_le_left hA (le_add_of_nonneg_right (by positivity)))

end FiniteTower

private noncomputable def towerSplit {T : Type*} (S : Finset T) (i : ℕ) :
    towerLevel S (i + 1) ≃ Σ j : Fin (i + 1), towerLevel S j × S :=
  (towerLevelEquiv S (i + 1)).symm.trans <| (Point.equivLast i).trans <|
    Equiv.sigmaCongrRight fun j => (towerLevelEquiv S j).prodCongr (Equiv.refl _)

private theorem towerLevelEquiv_val {T : Type*} (S : Finset T) (i : ℕ) (p : Point S i) :
    (towerLevelEquiv S i p).val = Point.map Subtype.val p := rfl

private theorem towerSplit_val {T : Type*} (S : Finset T) (i : ℕ) (j : Fin (i + 1))
    (p : towerLevel S j) (t : S) :
    ((towerSplit S i).symm ⟨j, p, t⟩).val = Point.snoc p.val j.isLt t.val := by
  change (towerLevelEquiv S (i + 1) (.snoc ((towerLevelEquiv S j).symm p) _ t)).val = _
  rw [towerLevelEquiv_val]
  change Point.snoc (Point.map Subtype.val ((towerLevelEquiv S j).symm p)) _ t.val = _
  congr 1
  exact congrArg Subtype.val ((towerLevelEquiv S j).apply_symm_apply p)

private theorem norm_sum_sq {α F : Type*} [Fintype α] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (v : α → F) :
    ‖∑ p, v p‖ ^ 2 = (∑ p, ∑ q, ⟪v p, v q⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum]
  rfl

private theorem sqrt_matrixPair_eq_norm {ι X : Type*} [Fintype X] {G K : Matrix ι ι ℂ}
    {w : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v : ι → F) (hv : ∀ p q, ⟪v p, v q⟫_ℂ = K p q * G p q) (g : X → ι) :
    √(matrixPair (G.submatrix g g) (K.submatrix g g) w) = ‖∑ x, v (g x)‖ / √w := by
  have heq : matrixPair (G.submatrix g g) (K.submatrix g g) w = ‖∑ x, v (g x)‖ ^ 2 / w := by
    rw [norm_sum_sq]
    simp only [hv, matrixPair, Matrix.submatrix_apply]
  rw [heq, Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _)]

private theorem sqrt_matrixPair_le_sum {ι A : Type*} {B : A → Type*} [Fintype ι] [Fintype A]
    [∀ a, Fintype (B a)] (e : ι ≃ Σ a, B a) {G K : Matrix ι ι ℂ}
    (hG : G.PosSemidef) (hK : K.PosSemidef) (w : ℝ) :
    √(matrixPair G K w) ≤ ∑ a, √(matrixPair
      (G.submatrix (fun b => e.symm ⟨a, b⟩) (fun b => e.symm ⟨a, b⟩))
      (K.submatrix (fun b => e.symm ⟨a, b⟩) (fun b => e.symm ⟨a, b⟩)) w) := by
  classical
  obtain ⟨M, hM⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (hK.hadamard hG)
  let v (p : ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun q => M q p)
  have hv (p q : ι) : ⟪v p, v q⟫_ℂ = K p q * G p q := by
    change ⟪v p, v q⟫_ℂ = (K ⊙ G) p q
    rw [hM, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, mul_comm]
  have hid := sqrt_matrixPair_eq_norm (w := w) v hv (id : ι → ι)
  simp only [Matrix.submatrix_id_id, id_eq] at hid
  rw [hid]
  simp_rw [sqrt_matrixPair_eq_norm v hv, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← e.symm.sum_comp v, Fintype.sum_sigma]
  exact norm_sum_le _ _

section Iterate

variable {E W : Type*} [Field E] [Fintype W] {L f : ℕ} {D : TowerData E W L f}
  {C₁ C₄ jmath ε : ℝ} (H : TowerBounds D C₁ C₄ jmath) (hε : 0 < ε)

private noncomputable def energy (D : TowerData E W L f) (ε : ℝ) (S : Finset Eˣ)
    (i : ℕ) (w : W) : ℝ :=
  D.pairing ε w (towerLevel S i) (restrict (D.kernel i) (towerLevel S i))

private noncomputable def levelLoss (D : TowerData E W L f) (C₁ C₄ : ℝ) (i j : ℕ) : ℝ :=
  if i - j = 1 then 1 + (2 : ℝ) ^ f * D.latticeError C₁ else blockLoss D C₄ i j

private theorem advance_budget {i j K L a : ℕ} (hj : j < i) (hi : i ≤ L + 1)
    (ha : a ≤ 4 * K * (L + 1 - i)) :
    a + K + (i - j + 1) * K ≤ 4 * K * (L + 1 - j) := by
  calc
    _ ≤ 4 * K * (L + 1 - i) + K + (i - j + 1) * K :=
      Nat.add_le_add_right (Nat.add_le_add_right ha _) _
    _ = (4 * (L + 1 - i) + (i - j + 2)) * K := by ring
    _ ≤ (4 * (L + 1 - j)) * K := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

include H hε in
private theorem finite_layer (h₄ : 1 ≤ C₄) {i : ℕ} (hi : i + 1 ≤ L + 1)
    (S : Finset Eˣ) (w : W) (hw : D.letters w ≤ 4 * D.exponent * (L + 1 - (i + 1)))
    (M : ℕ → ℝ) (hM₀ : ∀ j ≤ i, 0 ≤ M j)
    (hM : ∀ j ≤ i, ∀ u, D.letters u ≤ 4 * D.exponent * (L + 1 - j) →
      energy D ε S j u ≤ M j) :
    √(energy D ε S (i + 1) w) ≤ ∑ j : Fin (i + 1),
      √((1 + (3 : ℝ) ^ f * D.latticeError C₁) *
        ((1 + D.error (i + 1)) * (levelLoss D C₁ C₄ (i + 1) j * M j))) := by
  classical
  let Yi := towerLevel S (i + 1)
  let G := restrict (D.gram ε (i + 1) w) Yi
  let K := restrict (D.kernel (i + 1)) Yi
  have hsplit := sqrt_matrixPair_le_sum (towerSplit S i)
    (H.gram_pos ε hε (i + 1) hi w Yi) (H.kernel_pos (i + 1) hi Yi) (D.weight w)
  change √(matrixPair G K (D.weight w)) ≤ _ at hsplit ⊢
  apply hsplit.trans
  apply Finset.sum_le_sum
  intro j _
  apply Real.sqrt_le_sqrt
  let Y := towerLevel S j
  have hrewrite :
      matrixPair (G.submatrix (fun b : Y × S => (towerSplit S i).symm ⟨j, b⟩)
          (fun b => (towerSplit S i).symm ⟨j, b⟩))
        (K.submatrix (fun b : Y × S => (towerSplit S i).symm ⟨j, b⟩)
          (fun b => (towerSplit S i).symm ⟨j, b⟩)) (D.weight w) =
      ∑ t : S, ∑ u : S, (D.blockPairing ε j.isLt w Y
        ((D.blockKernel j.isLt Y S).submatrix (fun p => (p, t)) (fun q => (q, u))) t u).re := by
    have heq (M : Matrix (Point Eˣ (i + 1)) (Point Eˣ (i + 1)) ℂ)
        (p q : Y × S) :
        (restrict M Yi).submatrix (fun b : Y × S => (towerSplit S i).symm ⟨j, b⟩)
          (fun b : Y × S => (towerSplit S i).symm ⟨j, b⟩) p q =
        M (Point.snoc p.1.val j.isLt p.2.val) (Point.snoc q.1.val j.isLt q.2.val) := by
      rcases p with ⟨p, t⟩
      rcases q with ⟨q, u⟩
      change M ((towerSplit S i).symm ⟨j, p, t⟩).val ((towerSplit S i).symm ⟨j, q, u⟩).val = _
      rw [towerSplit_val, towerSplit_val]
    simp only [G, K, matrixPair, heq, blockPairing, blockKernel, Matrix.submatrix_apply,
      Fintype.sum_prod_type_right, Complex.div_ofReal_re, Complex.re_sum,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  rw [hrewrite]
  obtain ⟨Th, hTh⟩ := H.periodic fun _ _ => S
  obtain ⟨hJ, hper, hsum⟩ := hTh j.isLt hi Y (fun p hp => fits_of_mem_towerLevel S hp)
  have he : 0 ≤ 1 + D.error (i + 1) := by linarith [(H.error_mem (i + 1)).1]
  have hδ : 0 ≤ D.latticeError C₁ := by
    simpa using H.wave_sum (i + 1) (by omega) hi ∅ (by simp)
  have hb (u : W) (hu : D.letters u ≤ D.letters w + D.exponent) :
      D.letters u + (i + 1 - j + 1) * D.exponent ≤ 4 * D.exponent * (L + 1 - j) :=
    (Nat.add_le_add_right hu _).trans (advance_budget j.isLt hi hw)
  have hc : 0 ≤ levelLoss D C₁ C₄ (i + 1) j := by
    unfold levelLoss
    split
    · positivity
    · exact blockLoss_nonneg H h₄ hi
  refine block_total_le H hε j.isLt hi w Y S _ (mul_nonneg he (mul_nonneg hc (hM₀ j (by omega))))
    (fun u hu => ?_)
  have hspan : 4 * D.exponent * (L + 1 - j) ≤ 4 * D.exponent * (L + 1) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  by_cases hs : i + 1 - (j : ℕ) = 1
  · have hj : j = ⟨i, Nat.lt_succ_self i⟩ := by
      apply Fin.ext
      change (j : ℕ) = i
      have := j.isLt
      omega
    subst j
    have hbudget := hb u hu
    change D.letters u + (i + 1 - i + 1) * D.exponent ≤ _ at hbudget
    have hunit : i + 1 - i = 1 := by omega
    rw [hunit] at hbudget
    have hbefore : D.letters u + D.exponent ≤ 4 * D.exponent * (L + 1 - i) := by
      norm_num at hbudget
      omega
    obtain ⟨F, hF, hcoset, hFM⟩ := coset_unit_bound H hε hi u Y S (M i)
      (hbefore.trans hspan) (fun v hv => hM i le_rfl v (hv.trans hbefore))
    have hcoset' (s : ℕ) (h : s = 1) (κ : Matrix Y Y ℂ) (hκ : κ.PosSemidef)
        (a : E ⧸ D.lattice (i + 1) s) :
        ∑ t ∈ cosetPivots (D.lattice (i + 1) s) S a,
          (D.blockPairing ε (Nat.lt_succ_self i) u Y κ t t).re ≤ F κ := by
      subst s
      exact hcoset κ hκ a
    rw [levelLoss, ite_eq_left hs]
    exact (periodic_diagonal_le H hε (Nat.lt_succ_self i) hi u Y S _ F hF hJ hper hsum
      (hcoset' _ hunit)).trans (mul_le_mul_of_nonneg_left hFM he)
  · obtain ⟨F, hF, hcoset, hFM⟩ :=
      coset_block_bound H hε h₄ j.isLt hi (by have := j.isLt; omega) u Y S (M j)
        ((hb u hu).trans hspan)
        (fun v hv => hM j (by have := j.isLt; omega) v (hv.trans (hb u hu)))
    rw [levelLoss, ite_eq_right hs]
    exact (periodic_diagonal_le H hε j.isLt hi u Y S _ F hF hJ hper hsum hcoset).trans
      (mul_le_mul_of_nonneg_left hFM he)

include H in
private theorem lattice_le (h₁ : 1 ≤ C₁) (ht : 1 ≤ D.separation) {c : ℝ} (hc : 3 * C₁ ≤ c) :
    (3 : ℝ) ^ f * D.latticeError C₁ ≤ (c / D.separation) ^ f := by
  have hk : (4 : ℝ) ≤ D.exponent := by exact_mod_cast H.exponent_ge
  have hpow : D.separation ^ (-((D.exponent : ℝ) - 5 / 2)) ≤ D.separation⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  rw [latticeError, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 3 * (C₁ * D.separation⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by linarith)) (by norm_num)
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

include H in
private theorem blockLoss_le (h₄ : 1 ≤ C₄) {i j : ℕ} (hi : i ≤ L + 1) (hs : 2 ≤ i - j)
    {c : ℝ} (hc : C₄ ≤ c) :
    blockLoss D C₄ i j ≤ (((c / D.separation) ^ f) ^ (i - j - 1)) ^ 2 := by
  have hv (k) (hk : k ∈ Finset.Ico 1 (i - j)) :=
    H.volume_mem (j + 1) k (by omega) (Finset.mem_Ico.mp hk).1
      (by have := (Finset.mem_Ico.mp hk).2; omega)
  have hmul : f * (i - j) ≤ 2 * (f * (i - j - 1)) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold blockLoss
  calc
    _ ≤ c ^ (2 * (f * (i - j - 1))) *
        ∏ _k ∈ Finset.Ico 1 (i - j), (D.separation ^ (2 * f))⁻¹ :=
      mul_le_mul
        ((pow_le_pow_left₀ (by linarith) hc _).trans (pow_le_pow_right₀ (h₄.trans hc) hmul))
        (Finset.prod_le_prod₀ (fun k hk => (hv k hk).1) (fun k hk => (hv k hk).2))
        (Finset.prod_nonneg fun k hk => (hv k hk).1)
        (pow_nonneg (by linarith : 0 ≤ c) _)
    _ = _ := by
      rw [Finset.prod_const, Nat.card_Ico, ← inv_pow, ← pow_mul]
      simp only [← pow_mul, div_eq_mul_inv]
      rw [show 2 * (f * (i - j - 1)) = f * (i - j - 1) * 2 by ring,
        show 2 * f * (i - j - 1) = f * (i - j - 1) * 2 by ring, mul_pow]

private theorem geometric_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (i : ℕ) :
    (∑ j : Fin (i + 1), a ^ (i - (j : ℕ))) ≤ 1 + 2 * a := by
  have hr := Finset.sum_range_reflect (fun k => a ^ k) (i + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [Fin.sum_univ_eq_sum_range (fun k => a ^ (i - k)), hr]
  suffices ∀ n : ℕ, (∑ k ∈ Finset.range n, a ^ k) ≤ 1 + 2 * a by simpa using this (i + 1)
  intro n
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ, ← Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right ih ha
    nlinarith [mul_nonneg ha (show 0 ≤ 1 - 2 * a by linarith)]

private theorem small_power {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : (n : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ n ≤ 1 + 2 * (n * x) := by
  have h : ∀ m : ℕ, (1 + x) ^ m * (1 - m * x) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)).trans ih
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity) (sq_nonneg x)]
  have hpos : 0 < 1 - (n : ℝ) * x := by linarith
  apply (mul_le_mul_iff_left₀ hpos).mp
  refine (h n).trans ?_
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) * x by positivity)
    (show 0 ≤ 1 - 2 * ((n : ℝ) * x) by linarith)]

private noncomputable def errorProduct (D : TowerData E W L f) (i : ℕ) : ℝ :=
  ∏ k ∈ Finset.range i, (1 + D.error (k + 1))

include H in
private theorem errorProduct_mono : Monotone (errorProduct D) := by
  intro i j hij
  apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hij)
  · intro k _
    linarith [(H.error_mem (k + 1)).1]
  · intro k _ _
    linarith [(H.error_mem (k + 1)).1]

include H in
private theorem energy_zero (S : Finset Eˣ) (w : W) :
    energy D ε S 0 w = (D.gram ε 0 w .nil .nil).re / D.weight w := by
  have hnil (p : Point Eˣ 0) : p = .nil := by
    cases p with
    | nil => rfl
    | snoc _ hh _ => omega
  let : Unique (towerLevel S 0) :=
    ⟨⟨towerLevelEquiv S 0 .nil⟩, fun p => Subtype.ext ((hnil p.val).trans (hnil _).symm)⟩
  simp only [energy, pairing, restrict, Matrix.submatrix_apply, Finset.univ_unique,
    Finset.sum_singleton, hnil, H.kernel_zero, one_mul]

include H hε in
private theorem finite_iteration (h₁ : 1 ≤ C₁) (h₄ : 1 ≤ C₄)
    (S : Finset Eˣ) {c J : ℝ} (ht : 1 ≤ D.separation) (hc₁ : 3 * C₁ ≤ c)
    (hc₄ : C₄ ≤ c) (ha' : (c / D.separation) ^ f ≤ 1 / 2) (hJ : 0 ≤ J)
    (hzero : ∀ w, D.letters w ≤ 4 * D.exponent * (L + 1) →
      (D.gram ε 0 w .nil .nil).re / D.weight w ≤ J) :
    ∀ i ≤ L + 1, ∀ w, D.letters w ≤ 4 * D.exponent * (L + 1 - i) →
      energy D ε S i w ≤ (1 + 6 * (c / D.separation) ^ f) ^ (2 * i) * errorProduct D i * J := by
  let a := (c / D.separation) ^ f
  have hc : 0 ≤ c := by linarith
  have ha : 0 ≤ a := pow_nonneg (div_nonneg hc H.separation_pos.le) f
  have ha₁ : a ≤ 1 / 2 := ha'
  have hδ : 0 ≤ D.latticeError C₁ := by
    simpa using H.wave_sum 1 le_rfl (by omega) ∅ (by simp)
  have hlat : (3 : ℝ) ^ f * D.latticeError C₁ ≤ a := lattice_le H h₁ ht hc₁
  have htwo : (2 : ℝ) ^ f * D.latticeError C₁ ≤ a :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) f) hδ).trans hlat
  let M (i : ℕ) := (1 + 6 * a) ^ (2 * i) * errorProduct D i * J
  have hP : ∀ j, 1 ≤ errorProduct D j := by
    intro j
    simpa [errorProduct] using errorProduct_mono H (Nat.zero_le j)
  have hM₀ (j) : 0 ≤ M j := by
    have := hP j
    dsimp [M]
    positivity
  have hMmono : Monotone M := by
    intro j i hj
    dsimp [M]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ hj))
        (errorProduct_mono H hj) (by linarith [hP j]) (by positivity)) hJ
  change ∀ i ≤ L + 1, ∀ w, _ → energy D ε S i w ≤ M i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn w hw
    cases n with
    | zero => simpa [M, errorProduct, energy_zero H] using hzero w hw
    | succ i =>
      have hstep := finite_layer H hε h₄ hn S w hw M (fun j _ => hM₀ j)
        (fun j hj u hu => ih j (by omega) (by omega) u hu)
      let B := (1 + D.error (i + 1)) * M i
      have he : 0 ≤ 1 + D.error (i + 1) := by linarith [(H.error_mem (i + 1)).1]
      have hB : 0 ≤ B := mul_nonneg he (hM₀ i)
      have hterm (j : Fin (i + 1)) :
          √((1 + (3 : ℝ) ^ f * D.latticeError C₁) *
              ((1 + D.error (i + 1)) * (levelLoss D C₁ C₄ (i + 1) j * M j))) ≤
            ((1 + 2 * a) * √B) * a ^ (i - (j : ℕ)) := by
        have hj : (j : ℕ) ≤ i := Nat.le_of_lt_succ j.isLt
        have hl : levelLoss D C₁ C₄ (i + 1) j ≤ (1 + a) * (a ^ (i - (j : ℕ))) ^ 2 := by
          by_cases hs : i + 1 - (j : ℕ) = 1
          · rw [levelLoss, ite_eq_left hs, show i - (j : ℕ) = 0 by omega, pow_zero]
            simpa using add_le_add_left htwo 1
          · rw [levelLoss, ite_eq_right hs]
            have hh := blockLoss_le H h₄ hn (show 2 ≤ i + 1 - (j : ℕ) by omega) hc₄
            rw [show i + 1 - (j : ℕ) - 1 = i - (j : ℕ) by omega] at hh
            exact hh.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
        have hl' : levelLoss D C₁ C₄ (i + 1) j * M j ≤
            ((1 + a) * (a ^ (i - (j : ℕ))) ^ 2) * M i :=
          mul_le_mul hl (hMmono hj) (hM₀ j) (by positivity)
        apply (Real.sqrt_le_left (by positivity)).mpr
        rw [mul_pow, mul_pow, Real.sq_sqrt hB]
        calc
          _ ≤ (1 + 2 * a) * ((1 + D.error (i + 1)) *
                (((1 + a) * (a ^ (i - (j : ℕ))) ^ 2) * M i)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hl' he)
              (by
                apply mul_nonneg he (mul_nonneg ?_ (hM₀ j))
                unfold levelLoss
                split
                · positivity
                · exact blockLoss_nonneg H h₄ hn)
              (by positivity)
          _ = ((1 + 2 * a) * (1 + a)) * (B * (a ^ (i - (j : ℕ))) ^ 2) := by
            dsimp [B]
            ring
          _ ≤ _ := by
            rw [mul_assoc ((1 + 2 * a) ^ 2)]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a]) (by positivity)
      have hroot : √(energy D ε S (i + 1) w) ≤ (1 + 6 * a) * √B := by
        calc
          _ ≤ ∑ j : Fin (i + 1), ((1 + 2 * a) * √B) * a ^ (i - (j : ℕ)) :=
            hstep.trans (Finset.sum_le_sum fun j _ => hterm j)
          _ ≤ ((1 + 2 * a) * √B) * (1 + 2 * a) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (geometric_le ha ha₁ i) (by positivity)
          _ = (1 + 2 * a) ^ 2 * √B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁)]) (Real.sqrt_nonneg _)
      calc
        _ ≤ √(energy D ε S (i + 1) w) ^ 2 := by
          rw [Real.sq_sqrt']
          exact le_max_left _ _
        _ ≤ ((1 + 6 * a) * √B) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
        _ = M (i + 1) := by
          rw [mul_pow, Real.sq_sqrt hB]
          simp only [B, M, errorProduct, Finset.prod_range_succ, Nat.mul_succ, pow_add]
          ring

end Iterate

private theorem mem_towerLevel_iff {T : Type*} (S : Finset T) {i : ℕ} (p : Point T i) :
    p ∈ towerLevel S i ↔ p.Fits (fun _ _ => (S : Set T)) := by
  refine ⟨fits_of_mem_towerLevel S, ?_⟩
  intro hp
  induction p with
  | nil => exact Finset.mem_map.mpr ⟨.nil, Finset.mem_univ _, rfl⟩
  | snoc h hj t ih =>
    obtain ⟨hp, ht⟩ := hp
    obtain ⟨q, -, hq⟩ := Finset.mem_map.mp (ih hp)
    exact Finset.mem_map.mpr ⟨.snoc q hj ⟨t, ht⟩, Finset.mem_univ _,
      congrArg (fun h => Point.snoc h hj t) hq⟩

private theorem towerLevel_tendsto {T : Type*} (i : ℕ) :
    Tendsto (fun S : Finset T => towerLevel S i) atTop atTop := by
  classical
  have hmono (S U : Finset T) (hSU : S ⊆ U) {i : ℕ} (p : Point T i)
      (hp : p.Fits (fun _ _ => (S : Set T))) : p.Fits (fun _ _ => (U : Set T)) := by
    induction p with
    | nil => trivial
    | snoc _ _ _ ih => exact ⟨ih hp.1, hSU hp.2⟩
  apply tendsto_atTop_finset_of_monotone
  · intro S U hSU p hp
    exact (mem_towerLevel_iff U p).mpr (hmono S U hSU p (fits_of_mem_towerLevel S hp))
  · intro p
    induction p with
    | nil => exact ⟨∅, (mem_towerLevel_iff ∅ .nil).mpr trivial⟩
    | snoc h hj t ih =>
      obtain ⟨S, hS⟩ := ih
      refine ⟨insert t S, (mem_towerLevel_iff _ _).mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
      exact hmono S (insert t S) (Finset.subset_insert _ _) h (fits_of_mem_towerLevel S hS)

private theorem coefficient_sum_le {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (V : ι → F) (c : ℕ → ι → ℂ) (R : Finset ℕ)
    (G K : Matrix ι ι ℂ) (hK : (K - ∑ ρ ∈ R,
      Matrix.of (fun p q => c ρ p * conj (c ρ q))).PosSemidef)
    (hG : ∀ p q, K p q ≠ 0 → G p q = ⟪V q, V p⟫_ℂ) :
    ∑ ρ ∈ R, ‖∑ p, c ρ p • V p‖ ^ 2 ≤ matrixPair G K 1 := by
  let A := (Matrix.gram ℂ V)ᵀ
  let B (ρ : ℕ) : Matrix ι ι ℂ := Matrix.of fun p q => c ρ p * conj (c ρ q)
  have hA : A.PosSemidef := (Matrix.posSemidef_gram ℂ V).transpose
  have hs (ρ : ℕ) : ‖∑ p, c ρ p • V p‖ ^ 2 = matrixPair A (B ρ) 1 := by
    rw [norm_sum_sq, matrixPair, div_one]
    apply congrArg Complex.re
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change ⟪c ρ q • V q, c ρ p • V p⟫_ℂ = (c ρ p * conj (c ρ q)) * ⟪V q, V p⟫_ℂ
    rw [inner_smul_left, inner_smul_right]
    ring
  have heq : matrixPair A K 1 = matrixPair G K 1 := by
    simp only [matrixPair, div_one]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hk : K p q = 0
    · rw [hk, zero_mul, zero_mul]
    · rw [hG p q hk]
      rfl
  simp_rw [hs]
  change (∑ ρ ∈ R, matrixPairLinear A 1 (B ρ)) ≤ _
  rw [← map_sum, ← heq]
  exact matrixPair_mono hA hK zero_le_one

private theorem budget_scale {L f : ℕ} (hf : 1 ≤ f) {c θ : ℝ} (hc : 1 ≤ c)
    (hθ : 2 * (128 * c) ≤ θ) (hL : (L : ℝ) * (128 * c / θ) ^ f ≤ 1) :
    (c / θ) ^ f ≤ 1 / 2 ∧
    ((2 * (L + 1) : ℕ) : ℝ) * (6 * (c / θ) ^ f) ≤ 1 / 2 ∧
    2 * (((2 * (L + 1) : ℕ) : ℝ) * (6 * (c / θ) ^ f)) ≤
      (128 * c) * (L + 1 : ℕ) * (128 * c / θ) ^ f := by
  have hθ' : 0 < θ := by linarith
  let a := (c / θ) ^ f
  let A := (128 * c / θ) ^ f
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hA : A ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    exact (div_le_iff₀ hθ').mpr (by linarith)
  have hscale : 128 * a ≤ A := by
    dsimp [A]
    rw [mul_div_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 128) hf) ha
  have hmul := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (L : ℝ) + 1)
  have hLA : ((L : ℝ) + 1) * A ≤ 2 := by linarith [hL, hA, add_mul (L : ℝ) 1 A]
  refine ⟨by linarith, ?_, ?_⟩
  · push_cast
    linarith only [hmul, hLA]
  · push_cast
    change 2 * (2 * ((L : ℝ) + 1) * (6 * a)) ≤ 128 * c * ((L : ℝ) + 1) * A
    calc
      _ ≤ ((L : ℝ) + 1) * (128 * a) := by
        have hL₀ : 0 ≤ (L : ℝ) + 1 := by positivity
        nlinarith [mul_nonneg hL₀ ha]
      _ ≤ ((L : ℝ) + 1) * A := hmul
      _ ≤ _ := by
        rw [mul_assoc (128 * c)]
        have hcoef : 1 ≤ 128 * c := by linarith
        have hterm : 0 ≤ ((L : ℝ) + 1) * A := by positivity
        exact le_mul_of_one_le_left hterm hcoef

private theorem finite_coefficient_bound {E W F : Type*} [Field E] [Fintype W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {L f : ℕ} {D : TowerData E W L f}
    {C₁ C₄ jmath c₀ B : ℝ} (H : TowerBounds D C₁ C₄ jmath)
    (h₁ : 1 ≤ C₁) (h₄ : 1 ≤ C₄) (ht : 1 ≤ D.separation)
    (hc₁ : 3 * C₁ ≤ c₀) (hc₄ : C₄ ≤ c₀) (ha' : (c₀ / D.separation) ^ f ≤ 1 / 2)
    (hB : (1 + 6 * (c₀ / D.separation) ^ f) ^ (2 * (L + 1)) * errorProduct D (L + 1) ≤ B)
    (V : Point Eˣ (L + 1) → F) (c : ℕ → Point Eˣ (L + 1) → ℂ) (R : Finset ℕ)
    (S : Finset Eˣ) {Y : Finset (Point Eˣ (L + 1))} (hY : Y = towerLevel S (L + 1))
    (hdom : (restrict (D.kernel (L + 1)) Y - ∑ ρ ∈ R,
      Matrix.of (fun p q : Y => c ρ p * conj (c ρ q))).PosSemidef)
    (htop : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ Y, ∀ q ∈ Y, D.kernel (L + 1) p q ≠ 0 →
      D.gram ε (L + 1) D.empty p q = ⟪V q, V p⟫_ℂ) :
    ∑ ρ ∈ R, ‖∑ p ∈ Y, c ρ p • V p‖ ^ 2 ≤ B * jmath := by
  classical
  subst Y
  let Y := towerLevel S (L + 1)
  have hfinite (η : ℝ) (hη : 0 < η) :
      (∑ ρ ∈ R, ‖∑ p ∈ Y, c ρ p • V p‖ ^ 2) ≤ B * (jmath + η) := by
    have hevent (w : W) :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), D.letters w ≤ 4 * D.exponent * (L + 1) →
          (D.gram ε 0 w .nil .nil).re / D.weight w ≤ jmath + η := by
      by_cases hw : D.letters w ≤ 4 * D.exponent * (L + 1)
      · exact ((tendsto_order.mp (H.level_zero w hw)).2 _ (lt_add_of_pos_right _ hη)).mono
          fun _ h _ => h.le
      · exact Eventually.of_forall fun _ h => (hw h).elim
    have hall := (eventually_all.mpr hevent).and
      (htop.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)))
    obtain ⟨ε, hz, hv, hε⟩ := hall.exists
    have hJ : 0 ≤ jmath + η := by
      apply le_trans _ (hz D.empty (by simp [D.empty_letters]))
      rw [← energy_zero H S D.empty]
      exact matrixPair_nonneg (H.gram_pos ε hε 0 (by omega) _ _)
        (H.kernel_pos 0 (by omega) _) (D.weight_pos _).le
    have hcoeff := coefficient_sum_le (fun p : Y => V p) (fun ρ (p : Y) => c ρ p) R
      (restrict (D.gram ε (L + 1) D.empty) Y) (restrict (D.kernel (L + 1)) Y)
      hdom (fun p q h => hv p p.property q q.property h)
    have hsum (ρ : ℕ) : (∑ p : Y, c ρ p • V p) = ∑ p ∈ Y, c ρ p • V p :=
      Finset.sum_coe_sort Y (fun p => c ρ p • V p)
    simp only [hsum] at hcoeff
    rw [← D.empty_weight] at hcoeff
    change _ ≤ energy D ε S (L + 1) D.empty at hcoeff
    exact hcoeff.trans <|
      (finite_iteration H hε h₁ h₄ S ht hc₁ hc₄ ha' hJ hz (L + 1) le_rfl D.empty
        (by simp [D.empty_letters])).trans (mul_le_mul_of_nonneg_right hB hJ)
  have hlim : Tendsto (fun η : ℝ => B * (jmath + η)) (𝓝[>] 0) (𝓝 (B * jmath)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.add nhdsWithin_le_nhds) :
        Tendsto (fun η : ℝ => B * (jmath + η)) (𝓝[>] 0) (𝓝 (B * (jmath + 0))))
  exact ge_of_tendsto hlim <| eventually_mem_nhdsWithin.mono hfinite

/-- The abstract tower inequality of §5.19, with constants uniform in the height,
the number of lattice coordinates, the pivot sets, and the coefficients. -/
theorem tower_inequality (C₁ C₄ : ℝ) (h₁ : 1 ≤ C₁) (h₄ : 1 ≤ C₄) :
    ∃ C C' : ℝ, 1 ≤ C ∧ 1 ≤ C' ∧
      ∀ {E W F : Type*} [Field E] [Fintype W] [NormedAddCommGroup F]
        [InnerProductSpace ℂ F] [CompleteSpace F] {L f : ℕ} (D : TowerData E W L f) {jmath : ℝ},
      TowerBounds D C₁ C₄ jmath → 1 ≤ f → C' ≤ D.separation →
      (L : ℝ) * (C / D.separation) ^ f ≤ 1 →
      ∀ (V : Point Eˣ (L + 1) → F) (c : ℕ → Point Eˣ (L + 1) → ℂ),
        (∀ ρ, Summable fun p => ‖c ρ p‖ * ‖V p‖) →
        (∀ (R : Finset ℕ) (Y : Finset (Point Eˣ (L + 1))),
          (restrict (D.kernel (L + 1)) Y - ∑ ρ ∈ R,
            Matrix.of (fun p q : Y => c ρ p * conj (c ρ q))).PosSemidef) →
        (∀ Y : Finset (Point Eˣ (L + 1)), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∀ p ∈ Y, ∀ q ∈ Y, D.kernel (L + 1) p q ≠ 0 →
            D.gram ε (L + 1) D.empty p q = ⟪V q, V p⟫_ℂ) →
        ∀ R : Finset ℕ, ∑ ρ ∈ R, ‖∑' p, c ρ p • V p‖ ^ 2 ≤
          (1 + C * (L + 1 : ℕ) * (C / D.separation) ^ f) *
            (∏ i ∈ Finset.range (L + 1), (1 + D.error (i + 1))) * jmath := by
  let c₀ := max (3 * C₁) C₄
  have hc₀ : 1 ≤ c₀ := h₄.trans (le_max_right _ _)
  refine ⟨128 * c₀, 2 * (128 * c₀), by linarith, by linarith, ?_⟩
  intro E W F _ _ _ _ _ L f D jmath H hf hθ hL V c hc hdom htop R
  classical
  let C := 128 * c₀
  let a := (c₀ / D.separation) ^ f
  let B := (1 + C * (L + 1 : ℕ) * (C / D.separation) ^ f) * errorProduct D (L + 1)
  have ha : 0 ≤ a := pow_nonneg (div_nonneg (by linarith) H.separation_pos.le) _
  obtain ⟨ha', hsmall, hscale⟩ := budget_scale hf hc₀ hθ hL
  have hpow : (1 + 6 * a) ^ (2 * (L + 1)) ≤
      1 + C * (L + 1 : ℕ) * (C / D.separation) ^ f :=
    (small_power (by positivity) _ hsmall).trans (add_le_add_right hscale 1)
  have hP : 0 ≤ errorProduct D (L + 1) := by
    apply Finset.prod_nonneg
    intro i _
    linarith [(H.error_mem (i + 1)).1]
  have htend : Tendsto (fun S : Finset Eˣ =>
      ∑ ρ ∈ R, ‖∑ p ∈ towerLevel S (L + 1), c ρ p • V p‖ ^ 2) atTop
      (𝓝 (∑ ρ ∈ R, ‖∑' p, c ρ p • V p‖ ^ 2)) := by
    apply tendsto_finsetSum
    intro ρ _
    have hs : Summable (fun p => c ρ p • V p) :=
      (by simpa only [norm_smul] using hc ρ : Summable (fun p => ‖c ρ p • V p‖)).of_norm
    exact ((hs.hasSum.comp (towerLevel_tendsto (L + 1))).norm).pow 2
  change _ ≤ B * jmath
  apply le_of_tendsto' htend
  intro S
  exact finite_coefficient_bound H h₁ h₄ (by linarith) (le_max_left _ _) (le_max_right _ _)
    ha' (mul_le_mul_of_nonneg_right hpow hP) V c R S rfl (hdom R _) (htop _)

end TauCeti.LargeSieve
