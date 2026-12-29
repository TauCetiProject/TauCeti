/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, the Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.CTwo.Basic
public import TauCeti.Algebra.Vertex.Subalgebra
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.Vertex.Borcherds.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/- AI assistance: aided by Muse Spark and Codex. The source project also used Claude and Codex. -/

/-!
# Strong state generation from homogeneous C₂ representatives

The degree-`d` piece of C₂ is spanned by products of two homogeneous factors of total
product degree `d`. In a nonnegatively graded VOA, any set of homogeneous states spanning
modulo C₂ then spans the whole VOA by its finite negative-mode words on the vacuum.
The argument includes generators of degree zero. A finite-dimensional C₂ quotient
therefore supplies a finite strong generating set.

## Main results

* `VertexOperatorAlgebraAxioms.cTwoSpan_inf_grading_eq_span` identifies each piece of C₂.
* `VertexOperatorAlgebraAxioms.negativeModeSpan_eq_top_of_span_sup_cTwoSpan` gives strong
  generation by any homogeneous set spanning modulo C₂.
* `VertexOperatorAlgebraAxioms.exists_finset_negativeModeSpan_eq_top` chooses finite generators
  from finite-dimensionality of the C₂ quotient.
* `FormalVertexAxioms.adjoin_eq_top_of_negativeModeSpan_eq_top` supplies ordinary generation.

The proof by induction on the output degree and then the left-factor degree adapts
`FiniteGeneration.lean` and `FiniteGenerationProof.lean` of Popov and Rastelli's
Lean_VOA at `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1` (Apache 2.0).
The word convention is Li, *Abelianizing vertex algebras*, Definition 4.9, type 1.
-/

public section

open scoped VertexOperator

namespace TauCeti

namespace FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (A : FormalVertexAxioms R V)

/-- The values of finite words in negative modes of `S`, applied to the vacuum. -/
inductive IsNegativeModeWord (S : Set V) : V → Prop
  | vacuum : IsNegativeModeWord S A.vacuum
  | step {s x : V} {n : ℤ} (hs : s ∈ S) (hn : n < 0) (hx : IsNegativeModeWord S x) :
      IsNegativeModeWord S (((A.field s)[[n]]) x)

/-- The linear span of the negative-mode vacuum words in `S`. -/
def negativeModeSpan (S : Set V) : Submodule R V :=
  Submodule.span R {x | A.IsNegativeModeWord S x}

/-- A negative mode of a generating state maps the word span into itself. -/
theorem ncoeff_mem_negativeModeSpan (S : Set V) {s x : V} {n : ℤ}
    (hs : s ∈ S) (hn : n < 0) (hx : x ∈ A.negativeModeSpan S) :
    ((A.field s)[[n]]) x ∈ A.negativeModeSpan S := by
  change x ∈ (A.negativeModeSpan S).comap ((A.field s)[[n]])
  apply Submodule.span_le.mpr _ hx
  intro y hy
  exact Submodule.subset_span (IsNegativeModeWord.step hs hn hy)

/-- Each state in the set is a one-letter word by the creation axiom. -/
theorem span_le_negativeModeSpan (S : Set V) : Submodule.span R S ≤ A.negativeModeSpan S := by
  apply Submodule.span_le.mpr
  intro s hs
  rw [← A.ncoeff_neg_one_field_apply_vacuum s]
  exact Submodule.subset_span (IsNegativeModeWord.step hs (by decide) IsNegativeModeWord.vacuum)

/-- Strong state generation implies generation as a vertex subalgebra. -/
theorem adjoin_eq_top_of_negativeModeSpan_eq_top {S : Set V}
    (h : A.negativeModeSpan S = ⊤) : VertexSubalgebra.adjoin A S = ⊤ := by
  have hword : A.negativeModeSpan S ≤ (VertexSubalgebra.adjoin A S).toSubmodule := by
    apply Submodule.span_le.mpr
    intro x hx
    induction hx with
    | vacuum => exact (VertexSubalgebra.adjoin A S).vacuum_mem
    | step hs _ _ ih =>
      exact (VertexSubalgebra.adjoin A S).ncoeff_field_apply_mem _
        (VertexSubalgebra.subset_adjoin S hs) ih
  rw [h] at hword
  exact top_unique fun x _ ↦ hword (Submodule.mem_top (x := x))

end FormalVertexAxioms

namespace VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (W : VertexOperatorAlgebraAxioms K V)

local notation "A" => W.toFormalVertexAxioms

/-- The `(-2)`-products of homogeneous states of exact product degree `d`. -/
def cTwoDegreeGenerators (d : ℤ) : Set V :=
  {x | ∃ (p q : ℤ) (a b : V), a ∈ W.grading p ∧ b ∈ W.grading q ∧ p + q + 1 = d ∧
    x = ((W.field a)[[-2]]) b}

/-- Membership gives two homogeneous factors whose `(-2)`-product has the specified degree. -/
theorem mem_cTwoDegreeGenerators_iff {d : ℤ} {x : V} :
    x ∈ W.cTwoDegreeGenerators d ↔
      ∃ (p q : ℤ) (a b : V), a ∈ W.grading p ∧ b ∈ W.grading q ∧ p + q + 1 = d ∧
        x = ((W.field a)[[-2]]) b :=
  Iff.rfl

private theorem cTwoDegreeGenerator_mem_grading {d : ℤ} {x : V}
    (hx : x ∈ W.cTwoDegreeGenerators d) : x ∈ W.grading d := by
  obtain ⟨p, q, a, b, ha, hb, rfl, rfl⟩ := hx
  have h := (W.hasWeight_field ha).map_mem (-2) hb
  convert h using 2
  omega

private def modeOn (n : ℤ) (b : V) : V →ₗ[K] V :=
  LinearMap.applyₗ b ∘ₗ LinearMap.proj n ∘ₗ VertexOperator.ncoeff ∘ₗ W.field

private theorem cTwoSpan_eq_iSup :
    (A).cTwoSpan = ⨆ d, Submodule.span K (W.cTwoDegreeGenerators d) := by
  apply le_antisymm
  · refine (A).cTwoSpan_le_iff.2 fun a b ↦ ?_
    apply W.apply_mem_of_forall_mem_grading (W.modeOn (-2) b) _ a
    intro p a ha
    apply W.apply_mem_of_forall_mem_grading ((W.field a)[[-2]]) _ b
    intro q b hb
    exact Submodule.mem_iSup_of_mem (p + q + 1) (Submodule.subset_span
      (show ((W.field a)[[-2]]) b ∈ W.cTwoDegreeGenerators (p + q + 1) from
        ⟨p, q, a, b, ha, hb, rfl, rfl⟩))
  · refine iSup_le fun d ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨_, _, a, b, _, _, _, rfl⟩
    exact (A).ncoeff_neg_two_field_apply_mem_cTwoSpan a b

private theorem component_mem_cTwoDegreeSpan (d : ℤ) {x : V} (hx : x ∈ (A).cTwoSpan) :
    letI := W.isInternal_grading.chooseDecomposition
    homogeneousComponent W.grading d x ∈ Submodule.span K (W.cTwoDegreeGenerators d) := by
  let := W.isInternal_grading.chooseDecomposition
  rw [W.cTwoSpan_eq_iSup] at hx
  exact homogeneousComponent_mem_of_mem_iSup W.grading id
    (fun k ↦ Submodule.span_le.mpr fun _ hx' ↦ W.cTwoDegreeGenerator_mem_grading hx')
    (fun k hk ↦ hk ▸ le_rfl) hx

/-- The degree-`d` part of C₂ is the span of the homogeneous `(-2)`-products of that degree. -/
theorem cTwoSpan_inf_grading_eq_span (d : ℤ) :
    (A).cTwoSpan ⊓ W.grading d = Submodule.span K (W.cTwoDegreeGenerators d) := by
  let := W.isInternal_grading.chooseDecomposition
  apply le_antisymm
  · intro x hx
    simpa only [homogeneousComponent_apply_of_mem W.grading hx.2] using
      W.component_mem_cTwoDegreeSpan d hx.1
  · apply Submodule.span_le.mpr
    intro x hx
    refine ⟨?_, W.cTwoDegreeGenerator_mem_grading hx⟩
    obtain ⟨_, _, a, b, _, _, _, rfl⟩ := hx
    exact (A).ncoeff_neg_two_field_apply_mem_cTwoSpan a b

private theorem component_mem_span {S : Set V} (hS : ∀ s ∈ S, ∃ d, s ∈ W.grading d)
    (d : ℤ) {x : V} (hx : x ∈ Submodule.span K S) :
    letI := W.isInternal_grading.chooseDecomposition
    homogeneousComponent W.grading d x ∈ Submodule.span K S := by
  let := W.isInternal_grading.chooseDecomposition
  change x ∈ (Submodule.span K S).comap (homogeneousComponent W.grading d)
  apply Submodule.span_le.mpr _ hx
  intro s hs
  change homogeneousComponent W.grading d s ∈ Submodule.span K S
  obtain ⟨e, he⟩ := hS s hs
  by_cases h : e = d
  · subst e
    rw [homogeneousComponent_apply_of_mem W.grading he]
    exact Submodule.subset_span hs
  · rw [homogeneousComponent_apply_of_mem_ne W.grading he h]
    exact Submodule.zero_mem _

private theorem grading_le_span_sup_cTwoDegreeSpan {S : Set V}
    (hS : ∀ s ∈ S, ∃ d, s ∈ W.grading d) (htop : Submodule.span K S ⊔ (A).cTwoSpan = ⊤)
    (d : ℤ) : W.grading d ≤ Submodule.span K S ⊔ Submodule.span K (W.cTwoDegreeGenerators d) := by
  let := W.isInternal_grading.chooseDecomposition
  intro x hx
  have h : x ∈ Submodule.span K S ⊔ (A).cTwoSpan := htop ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h
  rw [← homogeneousComponent_apply_of_mem W.grading hx, map_add]
  exact Submodule.add_mem_sup (W.component_mem_span hS d hy)
    (W.component_mem_cTwoDegreeSpan d hz)

private theorem mode_mem_of_mem_span {S : Set V} {a b : V} {n : ℤ}
    (ha : a ∈ Submodule.span K S) (hn : n < 0) (hb : b ∈ (A).negativeModeSpan S) :
    ((W.field a)[[n]]) b ∈ (A).negativeModeSpan S := by
  change a ∈ ((A).negativeModeSpan S).comap (W.modeOn n b)
  exact Submodule.span_le.mpr (fun _ hs ↦ (A).ncoeff_mem_negativeModeSpan S hs hn hb) ha

private theorem mode_cTwoGenerator_mem {S : Set V} {d p q n : ℤ} {x b : V}
    (hneg : ∀ k < 0, W.grading k = ⊥) (hx : x ∈ W.cTwoDegreeGenerators p)
    (hb : b ∈ W.grading q) (hn : n ≤ 0) (hdeg : q + p - n - 1 = d)
    (rec : ∀ {r t m : ℤ} {a c : V}, 0 ≤ r → r < p → m ≤ -2 →
      a ∈ W.grading r → c ∈ W.grading t → t + r - m - 1 = d →
      ((W.field a)[[m]]) c ∈ (A).negativeModeSpan S) :
    ((W.field x)[[n]]) b ∈ (A).negativeModeSpan S := by
  obtain ⟨r, s, a, c, ha, hc, hp, rfl⟩ := hx
  by_cases hr : r < 0
  · rw [hneg r hr, Submodule.mem_bot] at ha
    simp [ha]
  by_cases hs : s < 0
  · rw [hneg s hs, Submodule.mem_bot] at hc
    simp [hc]
  let : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  have : HasUniqueDiv V := .of_module_rat V
  obtain ⟨P, hP⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero b
  obtain ⟨Q, hQ⟩ := (W.field c).exists_forall_ncoeff_apply_eq_zero b
  rw [(A).ncoeff_field_ncoeff_apply_apply_eq_sum a c b (-2) n
    (K := P + (Q - n).toNat + 1) (fun j hj ↦ hP j (by omega))
    (fun j hj ↦ hQ (n + j) (by omega))]
  apply Submodule.sum_mem
  intro j _
  refine zsmul_mem (zsmul_mem (sub_mem ?_ (zsmul_mem ?_ _)) _) _
  · exact rec (by omega) (by omega) (by omega) ha
      ((W.hasWeight_field hc).map_mem (n + j) hb) (by omega)
  · exact rec (by omega) (by omega) (by omega) hc
      ((W.hasWeight_field ha).map_mem j hb) (by omega)

private theorem mode_mem_at_degree {S : Set V} (hneg : ∀ k < 0, W.grading k = ⊥)
    (hS : ∀ s ∈ S, ∃ k, s ∈ W.grading k) (htop : Submodule.span K S ⊔ (A).cTwoSpan = ⊤)
    (d : ℤ) (hd : ∀ k < d, W.grading k ≤ (A).negativeModeSpan S) :
    ∀ {p q n : ℤ} {a b : V}, a ∈ W.grading p → b ∈ W.grading q → n ≤ -2 →
      q + p - n - 1 = d → ((W.field a)[[n]]) b ∈ (A).negativeModeSpan S := by
  suffices aux : ∀ (p : ℕ) {q n : ℤ} {a b : V}, a ∈ W.grading p → b ∈ W.grading q →
      n ≤ -2 → q + p - n - 1 = d → ((W.field a)[[n]]) b ∈ (A).negativeModeSpan S by
    intro p q n a b ha hb hn hp
    by_cases hp0 : p < 0
    · rw [hneg p hp0, Submodule.mem_bot] at ha
      simp [ha]
    have he : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
    exact aux p.toNat (he.symm ▸ ha) hb hn (by omega)
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro q n a b ha hb hn hp
    have hb' : b ∈ (A).negativeModeSpan S := hd q (by omega) hb
    have ha' := W.grading_le_span_sup_cTwoDegreeSpan hS htop p ha
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ha'
    have hz' : ((W.field z)[[n]]) b ∈ (A).negativeModeSpan S := by
      change z ∈ ((A).negativeModeSpan S).comap (W.modeOn n b)
      refine Submodule.span_le.mpr (fun x hx ↦ ?_) hz
      refine W.mode_cTwoGenerator_mem hneg hx hb (by omega) hp ?_
      intro r t m a c hr hrp hm har hct hout
      have he : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
      exact ih r.toNat (by omega) (he.symm ▸ har) hct hm (by omega)
    simp only [map_add, Pi.add_apply, LinearMap.add_apply]
    exact add_mem (W.mode_mem_of_mem_span hy (by omega) hb') hz'

/-- A homogeneous state set spanning modulo C₂ strongly generates the VO(A). In particular
one may use any nonnegative grading of the native VOA, including an arbitrary degree-zero
piece. -/
theorem negativeModeSpan_eq_top_of_span_sup_cTwoSpan {S : Set V}
    (hneg : ∀ k < 0, W.grading k = ⊥) (hS : ∀ s ∈ S, ∃ k, s ∈ W.grading k)
    (htop : Submodule.span K S ⊔ (A).cTwoSpan = ⊤) :
    (A).negativeModeSpan S = ⊤ := by
  rw [eq_top_iff, ← W.isInternal_grading.submodule_iSup_eq_top]
  apply iSup_le
  suffices aux : ∀ k : ℕ, W.grading k ≤ (A).negativeModeSpan S by
    intro k
    by_cases hk : k < 0
    · rw [hneg k hk]
      exact bot_le
    simpa only [Int.toNat_of_nonneg (show 0 ≤ k by omega)] using aux k.toNat
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hd : ∀ j < (k : ℤ), W.grading j ≤ (A).negativeModeSpan S := by
      intro j hj
      by_cases h : j < 0
      · rw [hneg j h]
        exact bot_le
      have he : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      simpa only [he] using ih j.toNat (by omega)
    refine (W.grading_le_span_sup_cTwoDegreeSpan hS htop k).trans
      (sup_le ((A).span_le_negativeModeSpan S) (Submodule.span_le.mpr ?_))
    rintro _ ⟨p, q, a, b, ha, hb, hpq, rfl⟩
    exact W.mode_mem_at_degree hneg hS htop k hd ha hb (by decide) (by omega)

/-- A finite-dimensional C₂ quotient admits a finite set of homogeneous representatives
whose negative-mode vacuum words span the VO(A). -/
theorem exists_finset_negativeModeSpan_eq_top
    (hneg : ∀ k < 0, W.grading k = ⊥) [FiniteDimensional K (V ⧸ (A).cTwoSpan)] :
    ∃ S : Finset V, (∀ s ∈ S, ∃ k, s ∈ W.grading k) ∧
      Submodule.span K (S : Set V) ⊔ (A).cTwoSpan = ⊤ ∧
      (A).negativeModeSpan (S : Set V) = ⊤ := by
  have hspan : Submodule.span K {s | ∃ k, s ∈ W.grading k} = ⊤ := by
    rw [eq_top_iff, ← W.isInternal_grading.submodule_iSup_eq_top]
    exact iSup_le fun k s hs ↦ Submodule.subset_span ⟨k, hs⟩
  obtain ⟨S, hS, htop⟩ := Submodule.exists_finset_subset_sup_span_eq_top
    (p := (A).cTwoSpan) (show (A).cTwoSpan ⊔ Submodule.span K {s | ∃ k, s ∈ W.grading k} = ⊤ by
      rw [hspan, sup_top_eq])
  rw [sup_comm] at htop
  exact ⟨S, fun _ hs ↦ hS hs, htop, W.negativeModeSpan_eq_top_of_span_sup_cTwoSpan hneg
    (fun _ hs ↦ hS hs) htop⟩

end VertexOperatorAlgebraAxioms

end TauCeti
