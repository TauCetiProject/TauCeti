/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner.Conjugation

/-!
# Generation of `SLₙ(A, I)` by the upper left copy of `SL₂(A, I)`

Let `A` be a commutative ring of Bass stable range at most two, `I` an ideal of `A` and `n ≥ 2`. A
subgroup of `GLₙ(A)` that is stable under conjugation by elementary matrices and contains the
matrices `g ⊕ 1` with `g ∈ SL₂(A, I)` contains every matrix of `GLₙ(A, I)` of determinant one. Two
homomorphisms on `SLₙ(A, I)` that are invariant under conjugation by elementary matrices are
therefore equal as soon as they agree on the upper left copy of `SL₂(A, I)`.

The proof is by induction on the rank. A matrix `g ∈ GL_{n+1}(A, I)` has a standard form
`L(a, y) e_{n,0}(t) R(b, p)`, and if `det g = 1` then `det a` and `det b` are inverse to each other.
For `n ≥ 2` there is an index strictly between the first and the last one, and the diagonal matrix
with entry `(det a)⁻¹` there commutes with `e_{n,0}(t)`. Moving it across gives a standard form with
`det a = det b = 1`. The matrix `L(a, 0) = a ⊕ 1` is covered by the induction hypothesis, and an
elementary matrix conjugates `R(b, 0)` to `L(b, 0)`. The unipotent factors are products of
elementary matrices with parameters in `I`, which the subgroup contains by the induction hypothesis
and the commutator relations.

## Main results

* `Ideal.StandardForm.exists_det_eq_one`: a matrix of determinant one with a standard form has one
  whose two blocks have determinant one.
* `TauCeti.HasStableRangeLE.mem_of_det_eq_one`: the generation statement.
* `TauCeti.HasStableRangeLE.monoidHom_ext_of_forall_extendSLKer`: homomorphisms on `SLₙ(A, I)`,
  `n ≥ 2`, that are invariant under conjugation by elementary matrices are determined by their
  restriction to `SL₂(A, I)`.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §4, Theorem 4.1, and §8.
-/

public section

open Matrix TauCeti

variable {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ} [NeZero n]

/-- A diagonal matrix with entries congruent to `1` modulo `I` is congruent to the identity. -/
private theorem diagonal_mem_ker {N : ℕ} (w : Fin N → Aˣ)
    (hw : ∀ i, w i ∈ (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)).ker) :
    GeneralLinearGroup.diagonal w ∈
      (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk I)).ker := by
  rw [MonoidHom.mem_ker, map_diagGL, ← map_one GeneralLinearGroup.diagonal]
  exact congrArg _ (funext fun i ↦ MonoidHom.mem_ker.1 (hw i))

/-- **Standard forms of matrices of determinant one**: if `g ∈ GL_{n+1}(A)`, `n ≥ 2`, has
determinant one and a standard form at level `I`, then it has a standard form at level `I` whose
blocks both have determinant one. -/
theorem Ideal.StandardForm.exists_det_eq_one (hn : 2 ≤ n) {g : GL (Fin (n + 1)) A}
    (s : I.StandardForm g) (hg : GeneralLinearGroup.det g = 1) :
    ∃ s' : I.StandardForm g, GeneralLinearGroup.det (s'.a : GL (Fin n) A) = 1 ∧
      GeneralLinearGroup.det (s'.b : GL (Fin n) A) = 1 := by
  set u : Aˣ := (GeneralLinearGroup.det (s.a : GL (Fin n) A))⁻¹
  have hdet : GeneralLinearGroup.det (s.b : GL (Fin n) A) = u := by
    rw [← s.mul_eq, map_mul, map_mul, det_leftCornerGL, det_rightCornerGL] at hg
    rw [eq_inv_iff_mul_eq_one, mul_comm]
    simpa using hg
  have hu : u ∈ (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)).ker := by
    rw [← GeneralLinearGroup.map_det_ker_map_quotientMk (n := Fin n)]
    exact inv_mem (Subgroup.mem_map_of_mem _ s.a.property)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let w : Fin (m + 1) → Aˣ := Pi.mulSingle 0 u
  have hw (i) : w i ∈ (Units.map (Ideal.Quotient.mk I : A →* A ⧸ I)).ker := by
    obtain rfl | hi := eq_or_ne i 0
    · simpa only [w, Pi.mulSingle_eq_same] using hu
    · simp only [w, Pi.mulSingle_eq_of_ne hi, one_mem]
  -- the diagonal matrix `diag(1, u, 1, …, 1)` is both `L(diag(1, w), 0)` and `R(diag(w, 1), 0)`
  set v : Fin (m + 3) → Aˣ := Fin.cons 1 (Fin.snoc w 1)
  have hL : leftCornerGL (GeneralLinearGroup.diagonal (Fin.cons 1 w : Fin (m + 2) → Aˣ)) 0 =
      GeneralLinearGroup.diagonal v := by
    rw [leftCornerGL_diagonal, ← Fin.cons_snoc_eq_snoc_cons]
  have hR : rightCornerGL (GeneralLinearGroup.diagonal (Fin.snoc w 1 : Fin (m + 2) → Aˣ)) 0 =
      GeneralLinearGroup.diagonal v := rightCornerGL_diagonal _
  -- it commutes with `e_{n,0}(t)`, so it can be moved from the right corner to the left one
  have hD : GeneralLinearGroup.diagonal v * transvectionUnit Fin.last_pos'.ne' s.t =
      transvectionUnit Fin.last_pos'.ne' s.t * GeneralLinearGroup.diagonal v := by
    have hlast : v (Fin.last (m + 2)) = 1 := by
      rw [← Fin.succ_last]
      simp only [v, Fin.cons_succ, Fin.snoc_last]
    rw [← mul_inv_eq_iff_eq_mul, diagGL_mul_transvectionUnit_mul_inv, hlast]
    simp [v]
  have hla : leftCornerGL ((s.a : GL (Fin (m + 2)) A) * GeneralLinearGroup.diagonal
      (Fin.cons 1 w : Fin (m + 2) → Aˣ)) s.y =
      leftCornerGL (s.a : GL (Fin (m + 2)) A) s.y * GeneralLinearGroup.diagonal v := by
    simp [← hL]
  have hrb : rightCornerGL ((GeneralLinearGroup.diagonal (Fin.snoc w 1 : Fin (m + 2) → Aˣ))⁻¹ *
      (s.b : GL (Fin (m + 2)) A)) s.p =
      (GeneralLinearGroup.diagonal v)⁻¹ * rightCornerGL (s.b : GL (Fin (m + 2)) A) s.p := by
    simp only [← hR, rightCornerGL_inv, rightCornerGL_mul_rightCornerGL]
    simp
  refine ⟨⟨s.a * ⟨_, diagonal_mem_ker (Fin.cons 1 w) (Fin.cases (one_mem _) hw)⟩, s.y, s.t,
    ⟨_, diagonal_mem_ker (Fin.snoc w 1) (Fin.lastCases (by simp) (by simpa using hw))⟩⁻¹ * s.b, s.p,
    s.y_mem, s.t_mem, s.p_mem, ?_⟩, ?_, ?_⟩
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hla, hrb, mul_assoc (leftCornerGL _ _), hD]
    simpa [mul_assoc] using s.mul_eq
  · simp [det_diagGL, Fin.prod_univ_succ, w, u]
  · simp [det_diagGL, Fin.prod_univ_castSucc, w, hdet]

namespace TauCeti

open scoped commutatorElement in
/-- A subgroup of `GL_{n+1}(A)`, `n ≥ 2`, that is stable under conjugation by elementary matrices
and contains the elementary matrices with parameters in `I` at the first `n` indices contains all
elementary matrices with parameters in `I`, by the relation
`⁅e_{i,j}(a), e_{j,l}(b)⁆ = e_{i,l}(a b)` with an auxiliary index `j` among the first `n`. -/
private theorem transvectionUnit_mem_of_forall_castSucc {n : ℕ} (hn : 2 ≤ n)
    {H : Subgroup (GL (Fin (n + 1)) A)}
    (hE : ∀ e ∈ elementarySubgroup (Fin (n + 1)) A, ∀ h ∈ H, e * h * e⁻¹ ∈ H)
    (hH : ∀ {i j : Fin n} (hij : i.castSucc ≠ j.castSucc), ∀ t ∈ I, transvectionUnit hij t ∈ H)
    {i j : Fin (n + 1)} (hij : i ≠ j) {t : A} (ht : t ∈ I) : transvectionUnit hij t ∈ H := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hcomm {e h : GL (Fin (n + 1)) A} (he : e ∈ elementarySubgroup (Fin (n + 1)) A)
      (hh : h ∈ H) : ⁅e, h⁆ ∈ H := mul_mem (hE e he h hh) (inv_mem hh)
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hij.symm
    obtain ⟨l, hl⟩ := exists_ne j
    have hlj := (Fin.castSucc_injective n).ne hl
    rw [← one_mul t, ← commutatorElement_transvectionUnit (Fin.castSucc_ne_last l).symm hlj hij 1 t]
    exact hcomm (transvectionUnit_mem_elementarySubgroup _ _) (hH hlj t ht)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨l, hl⟩ := exists_ne i
      have hil := (Fin.castSucc_injective n).ne hl.symm
      rw [← mul_one t, ← commutatorElement_transvectionUnit hil (Fin.castSucc_ne_last l) hij t 1,
        ← commutatorElement_inv]
      exact inv_mem (hcomm (transvectionUnit_mem_elementarySubgroup _ _) (hH hil t ht))
    | cast j => exact hH hij t ht

/-- **Generation by the upper left copy of `SL₂(A, I)`**: over a commutative ring of stable range
at most two, a subgroup of `GL_{k+2}(A)` that is stable under conjugation by elementary matrices
and contains the stabilizations of the matrices of `SL₂(A, I)` contains every matrix of
`GL_{k+2}(A, I)` of determinant one. -/
theorem HasStableRangeLE.mem_of_det_eq_one (hA : HasStableRangeLE A 2) {k : ℕ}
    {H : Subgroup (GL (Fin (k + 2)) A)}
    (hE : ∀ e ∈ elementarySubgroup (Fin (k + 2)) A, ∀ h ∈ H, e * h * e⁻¹ ∈ H)
    (hH : ∀ g ∈ (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      stabilizeGL A (Nat.le_add_left 2 k) (SpecialLinearGroup.toGL g) ∈ H)
    {g : GL (Fin (k + 2)) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin (k + 2)) (Ideal.Quotient.mk I)).ker)
    (hdet : GeneralLinearGroup.det g = 1) : g ∈ H := by
  induction k with
  | zero =>
    obtain ⟨u, rfl⟩ : g ∈ SpecialLinearGroup.toGL.range := by
      rwa [SpecialLinearGroup.range_toGL_eq_ker_det]
    simpa using hH u (SpecialLinearGroup.toGL_mem_ker_map_iff.1 hg)
  | succ k ih =>
    obtain ⟨s, ha, hb⟩ := (hA.nonempty_standardForm_add_three hg).some.exists_det_eq_one
      (Nat.le_add_left 2 k) hdet
    -- the corners lie in the preimage of `H` under stabilization
    have hcorner {a : GL (Fin (k + 2)) A}
        (ha : a ∈ (GeneralLinearGroup.map (n := Fin (k + 2)) (Ideal.Quotient.mk I)).ker)
        (hdet : GeneralLinearGroup.det a = 1) : leftCornerGL a 0 ∈ H := by
      rw [leftCornerGL_zero]
      refine ih (H := H.comap (stabilizeGL A (Nat.le_succ (k + 2)))) (fun e he h hh ↦ ?_)
        (fun g hg ↦ ?_) ha hdet
      · simpa only [Subgroup.mem_comap, map_mul, map_inv] using hE _
          (map_stabilizeGL_elementarySubgroup_le _ (Subgroup.mem_map_of_mem _ he)) _ hh
      · rw [Subgroup.mem_comap, stabilizeGL_stabilizeGL]
        exact hH g hg
    have hI {i j : Fin (k + 3)} (hij : i ≠ j) {t : A} (ht : t ∈ I) : transvectionUnit hij t ∈ H :=
      transvectionUnit_mem_of_forall_castSucc (Nat.le_add_left 2 k) hE (fun {i j} hij t ht ↦ by
        have hij' : i ≠ j := fun h ↦ hij (congrArg _ h)
        simpa [leftCornerGL_zero, stabilizeGL_transvectionUnit] using
          hcorner (transvectionUnit_mem_ker_map_quotientMk hij' ht) (det_transvectionUnit hij' t))
        hij ht
    have hσ := signedCycleGL_mem_elementarySubgroup (A := A) (k + 2)
    have hR := hE _ (inv_mem hσ) _ (hcorner s.b.property hb)
    rw [inv_inv, signedCycleGL_inv_mul_leftCornerGL_mul_signedCycleGL] at hR
    rw [← s.mul_eq]
    refine mul_mem (mul_mem ?_ (hI _ s.t_mem)) ?_
    · simpa using mul_mem (leftCornerGL_one_mem fun i ↦ hI _ (s.y_mem i))
        (hcorner s.a.property ha)
    · simpa using mul_mem hR (rightCornerGL_one_mem fun j ↦ hI _ (s.p_mem j))

/-- **Homomorphisms on `SLₙ(A, I)` are determined on `SL₂(A, I)`**: over a commutative ring of
stable range at most two and for `n ≥ 2`, two homomorphisms on `SLₙ(A, I)` that are invariant under
conjugation by elementary matrices are equal if they agree at the extensions by the identity of the
matrices of `SL₂(A, I)`. -/
theorem HasStableRangeLE.monoidHom_ext_of_forall_extendSLKer (hA : HasStableRangeLE A 2) {n : ℕ}
    (hn : 2 ≤ n) {C : Type*} [Monoid C]
    {κ κ' : (SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).ker →* C}
    (hκ : ∀ x : SpecialLinearGroup (Fin n) A,
      SpecialLinearGroup.toGL x ∈ elementarySubgroup (Fin n) A →
        ∀ g, κ (MulAut.conjNormal x g) = κ g)
    (hκ' : ∀ x : SpecialLinearGroup (Fin n) A,
      SpecialLinearGroup.toGL x ∈ elementarySubgroup (Fin n) A →
        ∀ g, κ' (MulAut.conjNormal x g) = κ' g)
    (h : ∀ g : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      κ ((Fin.castLEEmb (hn)).extendSLKer (Ideal.Quotient.mk I) g) =
        κ' ((Fin.castLEEmb (hn)).extendSLKer (Ideal.Quotient.mk I) g)) :
    κ = κ' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hn)
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨g', hg', hgg'⟩ : SpecialLinearGroup.toGL (g : SpecialLinearGroup (Fin (k + 2)) A) ∈
      (κ.eqLocus κ').map (SpecialLinearGroup.toGL.comp (Subgroup.subtype _)) := by
    refine hA.mem_of_det_eq_one (I := I) (fun e he x hx ↦ ?_) (fun x hx ↦ ?_)
      (SpecialLinearGroup.toGL_mem_ker_map_iff.2 g.property)
      (by simp)
    · obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨e, rfl⟩ : e ∈ SpecialLinearGroup.toGL.range := by
        rw [SpecialLinearGroup.range_toGL_eq_ker_det]
        exact elementarySubgroup_le_ker_det he
      exact ⟨MulAut.conjNormal e x, (hκ e he x).trans (hx.trans (hκ' e he x).symm), by simp⟩
    · refine ⟨_, h ⟨x, hx⟩, ?_⟩
      simp [Function.Embedding.toGL_extendSL, Function.Embedding.extendGL_castLEEmb]
  rwa [← Subtype.ext (SpecialLinearGroup.toGL_injective hgg')]

end TauCeti
