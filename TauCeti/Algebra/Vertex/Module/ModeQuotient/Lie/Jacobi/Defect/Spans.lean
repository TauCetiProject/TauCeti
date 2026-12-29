/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Jacobi.Defect.Coefficients
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.Binomial
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Stable spans of signed Jacobi defects

The DLM associativity coefficients at the bottom cutoff generate the same mode-stable
subspace as all Jacobi coefficients. The pole −1 formula gives the normally ordered
specialization used in the modified Apache-2.0 Lean_VOA source port.
-/

@[expose] public section

open scoped BigOperators

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {K V M : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M]

/-- A family of bilinear state mode operations indexed by the integers. -/
abbrev RawModeMap (K V M : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup M] [Module K M] :=
  ℤ → V →ₗ[K] M →ₗ[K] M

/-- View a bilinear state mode as an additive map in each input. -/
def rawMode (A : RawModeMap K V M) (n : ℤ) : V →+ M →+ M where
  toFun a := (A n a).toAddMonoidHom
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp

/-- The value of the signed state mode indexed by the integer argument. -/
abbrev stateMode (Y : RawModeMap K V V) (a : V) (n : ℤ) (b : V) : V := Y n a b

/-- The raw and state modes supply truncation and the two commutators used
in covariance. The raw module is not assumed to satisfy Jacobi. -/
structure TruncatedModeAction (K V M : Type*) [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M] where
  A : RawModeMap K V M
  Y : RawModeMap K V V
  stateTr : ∀ u v n, ∃ N : ℕ, ∀ i ≥ N, Y (n + (i : ℤ)) u v = 0
  vectorTr : ∀ u x n, ∃ N : ℕ, ∀ i ≥ N, A (n + (i : ℤ)) u x = 0
  outer : ∀ c u k n x, A k c (A n u x) - A n u (A k c x) =
    ∑ᶠ j : ℕ, Ring.choose k j • A (n + k - j) (Y j c u) x
  state : ∀ (c a b : V) (t : ℕ) (n : ℤ), Y t c (Y n a b) =
    Y n a (Y t c b) +
      ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℤ) • Y ((t : ℤ) + n - j) (Y j c a) b

namespace TruncatedModeAction

variable (D : TruncatedModeAction K V M)

/-- The iterate coefficient minus the two ordered-product coefficients of module Jacobi. -/
noncomputable def jacobiDefect (a b : V) (m p r : ℤ) (x : M) : M :=
  signedJacobiDefect (rawMode D.A) (stateMode D.Y) a b m p r x

private def iterTerm (a b : V) (m p r : ℤ) (x : M) (i : ℕ) :=
  Ring.choose m i • D.A (m + r - i) (D.Y (p + i) a b) x

private def compTerm (a b : V) (m p r : ℤ) (x : M) (i : ℕ) :=
  ((-1 : ℤ) ^ i * Ring.choose p i) •
    (D.A (m + p - i) a (D.A (r + i) b x) -
      (p.negOnePow : ℤ) • D.A (p + r - i) b (D.A (m + i) a x))

private theorem iterSupport (a b : V) (m p r : ℤ) (x : M) :
    Function.HasFiniteSupport (D.iterTerm a b m p r x) := by
  obtain ⟨N, h⟩ := D.stateTr a b p
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero N (fun i hi => by simp [iterTerm, h i hi])

private theorem compSupport (a b : V) (m p r : ℤ) (x : M) :
    Function.HasFiniteSupport (D.compTerm a b m p r x) := by
  obtain ⟨Na, ha⟩ := D.vectorTr a x m
  obtain ⟨Nb, hb⟩ := D.vectorTr b x r
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero (max Na Nb) (fun i hi => by
    simp [compTerm, ha i ((le_max_left _ _).trans hi), hb i ((le_max_right _ _).trans hi)])

theorem jacobiDefect_first_add (a a' b : V) (m p r : ℤ) (x : M) :
    D.jacobiDefect (a + a') b m p r x =
      D.jacobiDefect a b m p r x + D.jacobiDefect a' b m p r x := by
  change (∑ᶠ i, D.iterTerm (a + a') b m p r x i) - (∑ᶠ i, D.compTerm (a + a') b m p r x i) =
    ((∑ᶠ i, D.iterTerm a b m p r x i) - (∑ᶠ i, D.compTerm a b m p r x i)) +
      ((∑ᶠ i, D.iterTerm a' b m p r x i) - (∑ᶠ i, D.compTerm a' b m p r x i))
  have hIter (i) : D.iterTerm (a + a') b m p r x i =
      D.iterTerm a b m p r x i + D.iterTerm a' b m p r x i := by
    simp [iterTerm, smul_add]
  have hComp (i) : D.compTerm (a + a') b m p r x i =
      D.compTerm a b m p r x i + D.compTerm a' b m p r x i := by
    simp only [compTerm, map_add, LinearMap.add_apply, smul_add, smul_sub]
    abel
  rw [finsum_congr hIter, finsum_congr hComp,
    finsum_add_distrib (D.iterSupport a b m p r x) (D.iterSupport a' b m p r x),
    finsum_add_distrib (D.compSupport a b m p r x) (D.compSupport a' b m p r x)]
  abel

theorem jacobiDefect_first_smul (s : K) (a b : V) (m p r : ℤ) (x : M) :
    D.jacobiDefect (s • a) b m p r x = s • D.jacobiDefect a b m p r x := by
  change (∑ᶠ i, D.iterTerm (s • a) b m p r x i) - (∑ᶠ i, D.compTerm (s • a) b m p r x i) =
    s • ((∑ᶠ i, D.iterTerm a b m p r x i) - (∑ᶠ i, D.compTerm a b m p r x i))
  have hIter (i) : D.iterTerm (s • a) b m p r x i = s • D.iterTerm a b m p r x i := by
    simp [iterTerm, smul_comm (_ : ℤ) s]
  have hComp (i) : D.compTerm (s • a) b m p r x i = s • D.compTerm a b m p r x i := by
    simp only [compTerm, map_smul, LinearMap.smul_apply, smul_comm (_ : ℤ) s, ← smul_sub]
  rw [finsum_congr hIter, finsum_congr hComp, smul_sub]
  exact congrArg₂ Sub.sub
    ((DistribSMul.toAddMonoidHom M s).map_finsum (D.iterSupport a b m p r x)).symm
    ((DistribSMul.toAddMonoidHom M s).map_finsum (D.compSupport a b m p r x)).symm

/-- Invariance under the action of every state mode. -/
def IsModeStable (P : Submodule K M) : Prop :=
  ∀ (c : V) (k : ℤ) {x : M}, x ∈ P → D.A k c x ∈ P

/-- The least linear subspace containing the specified vectors and stable under every mode. -/
def stableSpan (E : Set M) : Submodule K M :=
  sInf { P | D.IsModeStable P ∧ E ⊆ P }

theorem mem_stableSpan {E : Set M} {x : M} (hx : x ∈ E) : x ∈ D.stableSpan E :=
  Submodule.mem_sInf.mpr (fun _ hP => hP.2 hx)

theorem stableSpan_le {E : Set M} {P : Submodule K M}
    (hP : D.IsModeStable P) (hE : E ⊆ P) : D.stableSpan E ≤ P :=
  sInf_le (show P ∈ {Q | D.IsModeStable Q ∧ E ⊆ Q} from ⟨hP, hE⟩)

theorem stableSpan_isModeStable (E : Set M) : D.IsModeStable (D.stableSpan E) := by
  intro c k x hx
  exact Submodule.mem_sInf.mpr (fun P hP => hP.1 c k (Submodule.mem_sInf.mp hx P hP))

theorem stableSpan_mono {E F : Set M} (h : E ⊆ F) : D.stableSpan E ≤ D.stableSpan F :=
  D.stableSpan_le (D.stableSpan_isModeStable F) (fun _ hx => D.mem_stableSpan (h hx))

/-- The signed Jacobi defects evaluated on the specified input vectors. -/
def allDefectGenerators (E : Set M) : Set M :=
  { v | ∃ a b m p r x, x ∈ E ∧ D.jacobiDefect a b m p r x = v }

/-- The ordered-product coefficient minus the iterate coefficient at the DLM cutoff. -/
noncomputable def bottomAssociativity (a b : V) (k p r : ℤ) (x : M) : M :=
  (∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose p i) • D.A (k + p - i) a (D.A (r + i) b x)) -
    iterateFinsum (rawMode D.A) (stateMode D.Y) a b k p r x

/-- The cutoff may be prescribed for the spanning homogeneous states and bottom inputs. -/
def bottomAssociativityGenerators (H : Set V) (E : Set M) (cutoff : V → M → ℤ) : Set M :=
  { v | ∃ a b p r x, a ∈ H ∧ x ∈ E ∧ D.bottomAssociativity a b (cutoff a x) p r x = v }

/-- The signed Pascal recurrence in the left index. -/
theorem jacobiDefect_pascal (a b : V) (x : M) (m p r : ℤ) :
    D.jacobiDefect a b (m + 1) p r x =
      D.jacobiDefect a b m (p + 1) r x + D.jacobiDefect a b m p (r + 1) x := by
  have ht : ∃ k : ℤ, ∀ i ≥ k, ∀ j, D.A j (D.Y i a b) x = 0 := by
    obtain ⟨N, hN⟩ := D.stateTr a b 0
    refine ⟨N, fun i hi j => ?_⟩
    have h := hN i.toNat (by omega)
    rw [zero_add, Int.toNat_of_nonneg (by omega)] at h
    simp [h]
  have hv (u : V) : ∃ k : ℤ, ∀ i ≥ k, D.A i u x = 0 := by
    obtain ⟨N, hN⟩ := D.vectorTr u x 0
    refine ⟨N, fun i hi => ?_⟩
    have h := hN i.toNat (by omega)
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using h
  simpa only [jacobiDefect, signedJacobiDefect_eq_defect, rawMode,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.toAddMonoidHom_coe, stateMode] using
    defect_pascal (fun i j => D.A j (D.Y i a b) x)
      (fun i j => D.A i a (D.A j b x)) (fun i j => D.A i b (D.A j a x))
      ht
      (by obtain ⟨k, hk⟩ := hv b; exact ⟨k, fun i hi j => by simp [hk i hi]⟩)
      (by obtain ⟨k, hk⟩ := hv a; exact ⟨k, fun i hi j => by simp [hk i hi]⟩)
      m p r

theorem jacobiDefect_zeroPole (a b : V) (x : M) (m r : ℤ) :
    D.jacobiDefect a b m 0 r x = 0 :=
  signedJacobiDefect_zeroPole (rawMode D.A) (stateMode D.Y) a b m r x (D.outer a b m r x)

/-- One full cutoff column modulo a submodule determines every signed coefficient modulo it. -/
theorem jacobiDefect_mem_from_cutoff (P : Submodule K M) (a b : V) (x : M) (k : ℤ)
    (hk : ∀ p r, D.jacobiDefect a b k p r x ∈ P) :
    ∀ m p r, D.jacobiDefect a b m p r x ∈ P :=
  allIndices_mem_of_cutoff P.toAddSubgroup (fun m p r => D.jacobiDefect a b m p r x)
    (D.jacobiDefect_pascal a b x) (fun m r => by rw [D.jacobiDefect_zeroPole]; exact P.zero_mem) k hk

/-- Inputs whose every defect belongs to a given subspace form a submodule. -/
def goodInputs (P : Submodule K M) : Submodule K M where
  carrier := { x | ∀ a b m p r, D.jacobiDefect a b m p r x ∈ P }
  zero_mem' := by
    intro a b m p r
    simp [jacobiDefect, signedJacobiDefect, iterateFinsum, compositionFinsum]
  add_mem' := by
    intro x y hx hy a b m p r
    change D.jacobiDefect a b m p r (x + y) ∈ P
    have h := signedJacobiDefect_add (rawMode D.A) (stateMode D.Y) a b m p r x y
      (D.stateTr a b p) D.vectorTr
    change D.jacobiDefect a b m p r (x + y) =
      D.jacobiDefect a b m p r x + D.jacobiDefect a b m p r y at h
    rw [h]
    exact P.add_mem (hx a b m p r) (hy a b m p r)
  smul_mem' := by
    intro s x hx a b m p r
    change D.jacobiDefect a b m p r (s • x) ∈ P
    have h := signedJacobiDefect_smul (rawMode D.A) (stateMode D.Y) s
      (fun n u z => (D.A n u).map_smul s z) a b m p r x (D.stateTr a b p) D.vectorTr
    change D.jacobiDefect a b m p r (s • x) = s • D.jacobiDefect a b m p r x at h
    rw [h]
    exact P.smul_mem s (hx a b m p r)

/-- Covariance of the signed Jacobi defect under any mode, with a shared truncation
bound for the two state products. Every mode index can be negative. -/
theorem jacobiDefect_covariant_sum (a b c : V) (x : M) (m p r k : ℤ) (J : ℕ)
    (ha : ∀ j : ℕ, J ≤ j → D.Y j c a = 0)
    (hb : ∀ j : ℕ, J ≤ j → D.Y j c b = 0) :
    D.A k c (D.jacobiDefect a b m p r x) - D.jacobiDefect a b m p r (D.A k c x) =
      ∑ j ∈ Finset.range J, Ring.choose k j •
        (D.jacobiDefect (D.Y j c a) b (m + k - j) p r x +
          D.jacobiDefect a (D.Y j c b) m p (r + k - j) x) :=
  signedJacobiDefect_covariant (rawMode D.A) (stateMode D.Y)
    (D.A k c).toAddMonoidHom a b c x m p r k D.stateTr D.vectorTr
    (fun v n => by simp [stateMode]) (fun u n => (D.Y n u).map_zero)
    (D.outer c · k) (D.state c a b) J ha hb

/-- The commutator with a mode acts on both state inputs of the signed Jacobi
defect. Actual state truncation bounds the sum of the two shifted families. -/
theorem jacobiDefect_covariant (a b c : V) (x : M) (m p r k : ℤ) :
    D.A k c (D.jacobiDefect a b m p r x) - D.jacobiDefect a b m p r (D.A k c x) =
      ∑ᶠ j : ℕ, Ring.choose k j •
        (D.jacobiDefect (D.Y j c a) b (m + k - j) p r x +
          D.jacobiDefect a (D.Y j c b) m p (r + k - j) x) := by
  obtain ⟨Na, ha⟩ := D.stateTr c a 0
  obtain ⟨Nb, hb⟩ := D.stateTr c b 0
  let J := max Na Nb
  have za (j : ℕ) (hj : J ≤ j) : D.Y j c a = 0 :=
    by simpa using ha j ((le_max_left _ _).trans hj)
  have zb (j : ℕ) (hj : J ≤ j) : D.Y j c b = 0 :=
    by simpa using hb j ((le_max_right _ _).trans hj)
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := J) (fun j hj => by
    simp [za j hj, zb j hj, jacobiDefect, signedJacobiDefect, iterateFinsum, compositionFinsum,
      rawMode, stateMode])]
  exact D.jacobiDefect_covariant_sum a b c x m p r k J za zb

/-- Defects lying in a stable submodule continue to lie there after a mode
acts on the input vector. -/
theorem goodInputs_isModeStable (P : Submodule K M) (hP : D.IsModeStable P) :
    D.IsModeStable (D.goodInputs P) := by
  intro c k x hx a b m p r
  have hMode : D.A k c (D.jacobiDefect a b m p r x) ∈ P := hP c k (hx a b m p r)
  have hShift : (∑ᶠ j : ℕ, Ring.choose k j •
      (D.jacobiDefect (D.Y j c a) b (m + k - j) p r x +
        D.jacobiDefect a (D.Y j c b) m p (r + k - j) x)) ∈ P :=
    finsum_induction (· ∈ P) P.zero_mem (fun _ _ => P.add_mem) fun j =>
      zsmul_mem (P.add_mem (hx (D.Y j c a) b (m + k - j) p r)
        (hx a (D.Y j c b) m p (r + k - j))) _
  rw [← D.jacobiDefect_covariant] at hShift
  simpa only [sub_sub_cancel] using P.sub_mem hMode hShift

/-- For a mode-generating set, its defects generate the full mode-stable defect submodule. -/
theorem stableSpan_bottomDefects_eq_all (E : Set M) (hGen : D.stableSpan E = ⊤) :
    D.stableSpan (D.allDefectGenerators E) = D.stableSpan (D.allDefectGenerators Set.univ) := by
  let P := D.stableSpan (D.allDefectGenerators E)
  apply le_antisymm
  · apply D.stableSpan_mono
    rintro _ ⟨a, b, m, p, r, x, _, rfl⟩
    exact ⟨a, b, m, p, r, x, Set.mem_univ _, rfl⟩
  · have hE : E ⊆ D.goodInputs P := by
      intro x hx a b m p r
      exact D.mem_stableSpan ⟨a, b, m, p, r, x, hx, rfl⟩
    have all : ∀ x : M, x ∈ D.goodInputs P := by
      intro x
      apply D.stableSpan_le (D.goodInputs_isModeStable P (D.stableSpan_isModeStable _)) hE
      rw [hGen]
      exact Submodule.mem_top
    apply D.stableSpan_le (D.stableSpan_isModeStable _)
    rintro _ ⟨a, b, m, p, r, x, _, rfl⟩
    exact all x a b m p r

/-- The three actual mode-stable spans agree for any spanning set of first
states with the designated DLM bottom cutoff and any mode-generating bottom image. -/
theorem stableSpan_bottomAssociativity_eq (E : Set M) (H : Set V) (cutoff : V → M → ℤ)
    (hH : Submodule.span K H = ⊤)
    (hCut : ∀ a ∈ H, ∀ x ∈ E, ∀ i : ℕ, D.A (cutoff a x + i) a x = 0) :
    D.stableSpan (D.bottomAssociativityGenerators H E cutoff) =
      D.stableSpan (D.allDefectGenerators E) := by
  let P := D.stableSpan (D.bottomAssociativityGenerators H E cutoff)
  have identify (a b : V) (x : M) (ha : a ∈ H) (hx : x ∈ E) (p r : ℤ) :
      D.bottomAssociativity a b (cutoff a x) p r x = -D.jacobiDefect a b (cutoff a x) p r x :=
    signedJacobiDefect_at_bottom (rawMode D.A) (stateMode D.Y) a b (cutoff a x) p r x
      (hCut a ha x hx)
  apply le_antisymm
  · apply D.stableSpan_le (D.stableSpan_isModeStable _)
    rintro _ ⟨a, b, p, r, x, ha, hx, rfl⟩
    rw [identify a b x ha hx]
    exact Submodule.neg_mem _ (D.mem_stableSpan ⟨a, b, cutoff a x, p, r, x, hx, rfl⟩)
  · apply D.stableSpan_le (D.stableSpan_isModeStable _)
    rintro _ ⟨a, b, m, p, r, x, hx, rfl⟩
    have ha : a ∈ Submodule.span K H := by rw [hH]; exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem u hu =>
      apply D.jacobiDefect_mem_from_cutoff P u b x (cutoff u x) _ m p r
      intro p r
      have h : D.bottomAssociativity u b (cutoff u x) p r x ∈ P :=
        D.mem_stableSpan ⟨u, b, p, r, x, hu, hx, rfl⟩
      rw [identify u b x hu hx] at h
      exact neg_mem_iff.mp h
    | zero =>
      have h := D.jacobiDefect_first_smul (0 : K) (0 : V) b m p r x
      rw [zero_smul, zero_smul] at h
      exact h ▸ P.zero_mem
    | add u v _ _ hu hv =>
      rw [D.jacobiDefect_first_add]
      exact P.add_mem hu hv
    | smul s u _ hu =>
      rw [D.jacobiDefect_first_smul]
      exact P.smul_mem s hu

/-- The bottom associativity, bottom Jacobi and all-vector Jacobi generators have the same stable span. -/
theorem three_stableSpans (E : Set M) (H : Set V) (cutoff : V → M → ℤ)
    (hH : Submodule.span K H = ⊤) (hGen : D.stableSpan E = ⊤)
    (hCut : ∀ a ∈ H, ∀ x ∈ E, ∀ i : ℕ, D.A (cutoff a x + i) a x = 0) :
    D.stableSpan (D.bottomAssociativityGenerators H E cutoff) = D.stableSpan (D.allDefectGenerators E) ∧
      D.stableSpan (D.allDefectGenerators E) = D.stableSpan (D.allDefectGenerators Set.univ) :=
  ⟨D.stableSpan_bottomAssociativity_eq E H cutoff hH hCut, D.stableSpan_bottomDefects_eq_all E hGen⟩


/-- Changing the left index at pole −1 preserves the defect at the same total mode. -/
theorem jacobiDefect_neg_one_index (a b : V) (x : M) (m r : ℤ) :
    D.jacobiDefect a b m (-1) r x = D.jacobiDefect a b 0 (-1) (m + r) x := by
  let f (i total : ℤ) := D.jacobiDefect a b i (-1) (total - i) x
  have step (i total : ℤ) : f (i + 1) total = f i total := by
    have h := D.jacobiDefect_pascal a b x i (-1) (total - (i + 1))
    rw [show (-1 : ℤ) + 1 = 0 by decide, D.jacobiDefect_zeroPole, zero_add,
      show total - (i + 1) + 1 = total - i by omega] at h
    exact h
  have index (i total : ℤ) : f i total = f 0 total := by
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step, ih]
    | pred i ih =>
      have h := step ((-(i : ℤ)) - 1) total
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  have h := index m (m + r)
  simpa [f] using h

/-- The actual two normally ordered sums in the maintained Popov source. -/
noncomputable def canonicalDefect (a b : V) (r : ℤ) (x : M) : M :=
  D.A r (D.Y (-1) a b) x -
    ((∑ᶠ i : ℕ, D.A (-1 - i) a (D.A (r + i) b x)) +
      (∑ᶠ i : ℕ, D.A (r - 1 - i) b (D.A i a x)))

theorem canonicalDefect_eq (a b : V) (r : ℤ) (x : M) :
    D.jacobiDefect a b 0 (-1) r x = D.canonicalDefect a b r x := by
  let F (i : ℕ) := D.A (-1 - i) a (D.A (r + i) b x)
  let G (i : ℕ) := D.A (r - 1 - i) b (D.A i a x)
  obtain ⟨N, hN⟩ := D.vectorTr b x r
  obtain ⟨J, hJ⟩ := D.vectorTr a x 0
  have hf : Function.HasFiniteSupport F :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero N (fun i hi => by simp [F, hN i hi])
  have hg : Function.HasFiniteSupport G :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero J (fun i hi => by
      have hi' : D.A i a x = 0 := by simpa using hJ i hi
      simp [G, hi'])
  have hIter : (∑ᶠ i : ℕ, D.iterTerm a b 0 (-1) r x i) = D.A r (D.Y (-1) a b) x := by
    simpa [iterTerm] using TauCeti.Ring.finsum_choose_zero_smul (R := ℤ)
      (fun i : ℕ => D.A (0 + r - i) (D.Y ((-1 : ℤ) + i) a b) x)
  have hComp (i : ℕ) : D.compTerm a b 0 (-1) r x i = F i + G i := by
    have hcoef : (-1 : ℤ) ^ i * Ring.choose (-1 : ℤ) i = 1 := by
      simpa using TauCeti.Ring.neg_one_pow_mul_choose_neg_natCast_sub_one (R := ℤ) 0 i
    unfold compTerm
    rw [hcoef]
    simp [F, G, show -1 + r = r - 1 by omega]
  change (∑ᶠ i, D.iterTerm a b 0 (-1) r x i) - (∑ᶠ i, D.compTerm a b 0 (-1) r x i) = _
  rw [hIter, finsum_congr hComp, finsum_add_distrib hf hg]
  rfl

/-- Canonical pole −1 specialization of the full covariance, in the two
finite cutoff ranges of the source DefectModeShift formula. -/
theorem canonicalDefect_modeShift (a b c : V) (x : M) (k r : ℤ) (J : ℕ)
    (ha : ∀ j : ℕ, J ≤ j → D.Y j c a = 0)
    (hb : ∀ j : ℕ, J ≤ j → D.Y j c b = 0) :
    D.canonicalDefect a b r (D.A k c x) =
      D.A k c (D.canonicalDefect a b r x) -
        (∑ j ∈ Finset.range J, Ring.choose k j •
          D.canonicalDefect a (D.Y j c b) (k + r - j) x) -
        (∑ j ∈ Finset.range J, Ring.choose k j •
          D.canonicalDefect (D.Y j c a) b (r + k - j) x) := by
  have h := D.jacobiDefect_covariant_sum a b c x 0 (-1) r k J ha hb
  have shift (j : ℕ) : D.jacobiDefect (D.Y j c a) b (0 + k - j) (-1) r x =
      D.canonicalDefect (D.Y j c a) b (r + k - j) x := by
    rw [D.jacobiDefect_neg_one_index, D.canonicalDefect_eq]
    congr 1
    omega
  simp_rw [shift, D.canonicalDefect_eq, smul_add, Finset.sum_add_distrib] at h
  rw [add_comm k r]
  calc
    _ = D.A k c (D.canonicalDefect a b r x) -
        (D.A k c (D.canonicalDefect a b r x) - D.canonicalDefect a b r (D.A k c x)) := by abel
    _ = _ := by rw [h]; abel


/-- The source formula uses two actual finsums. Statewise truncation supplies
a common support bound for the two shifted state families. -/
theorem canonicalDefect_modeShift_finsum (a b c : V) (x : M) (k r : ℤ) :
    D.canonicalDefect a b r (D.A k c x) =
      D.A k c (D.canonicalDefect a b r x) -
        (∑ᶠ j : ℕ, Ring.choose k j • D.canonicalDefect a (D.Y j c b) (k + r - j) x) -
        (∑ᶠ j : ℕ, Ring.choose k j • D.canonicalDefect (D.Y j c a) b (r + k - j) x) := by
  obtain ⟨Na, ha⟩ := D.stateTr c a 0
  obtain ⟨Nb, hb⟩ := D.stateTr c b 0
  let J := max Na Nb
  have za (j : ℕ) (hj : J ≤ j) : D.Y j c a = 0 :=
    by simpa using ha j ((le_max_left _ _).trans hj)
  have zb (j : ℕ) (hj : J ≤ j) : D.Y j c b = 0 :=
    by simpa using hb j ((le_max_right _ _).trans hj)
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := J) (fun j hj => by simp [canonicalDefect, zb j hj]),
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := J) (fun j hj => by simp [canonicalDefect, za j hj])]
  exact D.canonicalDefect_modeShift a b c x k r J za zb


end TruncatedModeAction
end TauCeti.FormalVertexAxioms.ModeQuotient
