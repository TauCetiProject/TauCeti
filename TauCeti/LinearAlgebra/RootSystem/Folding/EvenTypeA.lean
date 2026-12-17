/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Chamber
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.TypeA
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NonSimplyLaced

/-!
# Folding the even type-A chain by reversal

The adjacent middle nodes of the chain of type `A₂ₙ` form a single orbit. Their sum is itself
a root. On fixed weights its folded coroot doubles the value of either middle coroot, while
the other simple coroots restrict unchanged. In the order from the outside towards the middle
this gives the Cartan matrix of type `Bₙ`, with the short root last.

In the zero-based interval coordinates of `TauCeti.typeAPosRootEquiv`, set
`fᵢ = eᵢ - e_{2n-i}` for `0 ≤ i < n`. The simple roots are consecutive differences of these
vectors followed by the last vector. The theorem `RootPairing.mem_foldedIndices_iff_of_evenTypeA`
identifies the full image with both signs of `fᵢ` and `fᵢ ± fⱼ` for `i < j`. A short vector has
both a fixed lift and a lift meeting the central letter, so counting orbits would overcount
the roots.

The Cartan and counting theorems apply to any realization, in particular the general fold
`RootPairing.orbitSumRealization` over a linearly ordered field. The count uses the pinned
type-B datum via `RootPairing.Base.indexEquivOfCartanMatrixEq`. The vector description only
needs a finite reduced crystallographic pairing over a characteristic-zero domain.

We use the distinct sums of J. R. Stembridge, *Folding by Automorphisms* (2008), p. 1.
His orthogonality condition (1) excludes this reversal. The calculation here uses the coroot
formulas for individual orbits in `RootPairing.OrbitSumRealization` and the numbering of
Bourbaki, *Lie Groups and Lie Algebras*, Chapter VI, Plates I and II.
-/

public section

open TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  {b : P.Base} {σ : P.Aut} {n : ℕ} {e : Fin (2 * n) ≃ b.support}
  (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev)

/-- Reversal in a numbering of the simple roots preserves the support, as required to
construct the orbit-sum realization. -/
theorem Base.indexEquiv_mem_support_of_rev {m : ℕ} {d : Fin m ≃ b.support}
    (hr : ∀ i, σ.indexEquiv (d i) = d i.rev) (j : ι) (hj : j ∈ b.support) :
    σ.indexEquiv j ∈ b.support := by
  obtain ⟨i, hi⟩ := d.surjective ⟨j, hj⟩
  have hij : (d i : ι) = j := congrArg Subtype.val hi
  rw [← hij, hr]
  exact (d i.rev).property

section Simple

variable [Finite ι]

include hrev in
private theorem orbitSum_simple_rev (i : Fin (2 * n)) :
    P.orbitSum σ (e i) = P.root (e i) + P.root (e i.rev) := by
  have hne : σ.indexEquiv (e i) ≠ e i := by
    rw [hrev, Ne, Subtype.coe_inj, e.injective.eq_iff]
    exact Fin.ne_of_val_ne (by rw [Fin.val_rev]; omega)
  rw [orbitSum_eq_add (by rw [hrev, hrev, Fin.rev_rev]) hne, hrev]

namespace OrbitSumRealization

variable (F : P.OrbitSumRealization b σ)

/-- The simple roots of the fold under chain reversal, numbered by the first half of
the original chain. Each node represents the pair consisting of it and its mirror. -/
noncomputable def evenTypeASupportEquiv : Fin n ≃ F.base.support :=
  Equiv.ofBijective (fun i : Fin n ↦
    ⟨_, F.orbitSum_mem_support_base (e (i.castLE (by omega))).property⟩) (by
    constructor
    · intro i j hij
      classical
      have h := (b.orbitSum_eq_orbitSum_iff_of_mem_support
        (Base.indexEquiv_mem_support_of_rev hrev)
        (e (i.castLE (by omega))).property (e (j.castLE (by omega))).property).mp
        (congrArg Subtype.val (congrArg Subtype.val hij))
      rw [orbitIndices_eq_pair (by rw [hrev, hrev, Fin.rev_rev]), hrev] at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.coe_inj,
        e.injective.eq_iff, Fin.ext_iff, Fin.val_rev, Fin.val_castLE] at h
      omega
    · intro u
      obtain ⟨j, hj, hju⟩ := F.mem_support_base_iff.mp u.property
      obtain ⟨k, hk⟩ := e.surjective ⟨j, hj⟩
      have hku : P.orbitSum σ (e k) = (u.val : M) := by rw [hk]; exact hju
      by_cases h : k.val < n
      · exact ⟨⟨k, h⟩, Subtype.ext (Subtype.ext hku)⟩
      · refine ⟨⟨k.rev, by rw [Fin.val_rev]; omega⟩, Subtype.ext (Subtype.ext ?_)⟩
        exact (congrArg (P.orbitSum σ) (hrev k).symm).trans
          ((P.orbitSum_indexEquiv σ _).trans hku))

@[simp]
theorem coe_evenTypeASupportEquiv (i : Fin n) :
    (F.evenTypeASupportEquiv hrev i : P.foldedIndices σ) =
      ⟨P.orbitSum σ (e (i.castLE (by omega))), P.orbitSum_mem_foldedIndices σ _⟩ := (rfl)

variable [P.IsCrystallographic]
  (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A (2 * n) i j)

include he hrev in
private theorem coroot'_simple_sum (i j : Fin n) :
    P.coroot' (e (j.castLE (by omega))) (P.orbitSum σ (e (i.castLE (by omega)))) =
      algebraMap ℤ R (CartanMatrix.A n i j +
        if i.val = n - 1 ∧ j.val = n - 1 then -1 else 0) := by
  rw [orbitSum_simple_rev hrev, map_add, root_coroot'_eq_pairing, root_coroot'_eq_pairing,
    ← b.algebraMap_cartanMatrixIn_apply ℤ, ← b.algebraMap_cartanMatrixIn_apply ℤ, ← map_add]
  apply congrArg (algebraMap ℤ R)
  simp only [Base.cartanMatrix] at he
  rw [he, he]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_rev, Fin.val_castLE]
  split_ifs <;> omega

variable [IsDomain R] [CharZero R]

include he in
/-- The last simple coroot of the fold evaluates to twice the original value on a fixed
weight. Every other simple coroot evaluates to the original value. -/
theorem coroot'_evenTypeASupportEquiv (i : Fin n) (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot' (F.evenTypeASupportEquiv hrev i) x =
      (if i.val = n - 1 then 2 else 1) * P.coroot' (e (i.castLE (by omega))) (x : M) := by
  rw [coe_evenTypeASupportEquiv]
  have hi := coroot'_simple_sum hrev he i i
  have hdiag : CartanMatrix.A n i i = 2 := congrFun (CartanMatrix.A_diag n) i
  rw [hdiag] at hi
  split
  next h =>
    apply F.coroot'_orbitSum_of_coroot'_orbitSum_self_eq_one
      (Base.indexEquiv_mem_support_of_rev hrev)
    simpa [h] using hi
  next h =>
    rw [one_mul]
    apply F.coroot'_orbitSum_of_pairwise
    apply P.pairwise_isOrthogonal_orbitIndices_of_coroot'_orbitSum_self_eq_two
      (Base.indexEquiv_mem_support_of_rev hrev)
    simpa [h] using hi

include he in
/-- The folded Cartan matrix in outside-to-inside order, with root rows and coroot columns. -/
theorem cartanMatrix_evenTypeASupportEquiv (i j : Fin n) :
    F.base.cartanMatrix (F.evenTypeASupportEquiv hrev i) (F.evenTypeASupportEquiv hrev j) =
      CartanMatrix.B n i j := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  rw [Base.cartanMatrix, Base.algebraMap_cartanMatrixIn_apply, ← root_coroot'_eq_pairing,
    F.coroot'_evenTypeASupportEquiv hrev he, F.coe_root, F.coe_evenTypeASupportEquiv,
    coroot'_simple_sum hrev he]
  have h : (if j.val = n - 1 then (2 : ℤ) else 1) *
      (CartanMatrix.A n i j + if i.val = n - 1 ∧ j.val = n - 1 then -1 else 0) =
      CartanMatrix.B n i j := by
    simp only [CartanMatrix.A, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  rw [← h, map_mul, apply_ite (algebraMap ℤ R), map_ofNat, map_one]

include he hrev in
/-- Reversal of the chain of type `A₂ₙ` folds to type `Bₙ` in the distinct-sum normalization. -/
theorem hasCartanType_B_of_evenTypeA :
    HasCartanType F.pairing F.base (.B n) := by
  let f := F.evenTypeASupportEquiv hrev
  refine (hasCartanType_iff _ _).mpr ⟨f.symm, fun i j ↦ ?_⟩
  have h := F.cartanMatrix_evenTypeASupportEquiv hrev he (f.symm i) (f.symm j)
  rw [f.apply_symm_apply, f.apply_symm_apply] at h
  rw [DynkinType.cartanMatrix_B]
  exact h

include F he hrev in
/-- There are `2n²` distinct orbit sums. The comparison with the pinned datum also works
in rank one, where `CartanMatrix.B_one` identifies the matrix with that of type `A₁`. -/
theorem natCard_foldedIndices_of_evenTypeA :
    Nat.card (P.foldedIndices σ) = 2 * n ^ 2 := by
  obtain ⟨f, hf⟩ := (F.hasCartanType_B_of_evenTypeA hrev he).exists_supportEquiv_cartanMatrix_eq
    (DynkinType.hasCartanType_typeBSimplyConnectedRootDatum n)
  rw [Nat.card_congr (F.base.indexEquivOfCartanMatrixEq
    (DynkinType.typeBSimplyConnectedBase n) f hf), Nat.card_fin]

end OrbitSumRealization

end Simple

/-! ### Interval coordinates -/

section Coordinates

-- A choice of origin for the letters of the type-A model. Only differences are used.
private noncomputable def tailSum {m : ℕ} (d : Fin m ≃ b.support) (a : Fin (m + 1)) : M :=
  ∑ k : Fin m, if a.val ≤ k.val then P.root (d k) else 0

private noncomputable def chord (e : Fin (2 * n) ≃ b.support) (a : Fin (2 * n + 1)) : M :=
  tailSum e a - tailSum e a.rev

private theorem chord_rev (a : Fin (2 * n + 1)) : chord e a.rev = -chord e a := by
  simp [chord]

private theorem chord_middle : chord e ⟨n, by omega⟩ = 0 := by
  have h : (⟨n, by omega⟩ : Fin (2 * n + 1)).rev = ⟨n, by omega⟩ := by
    ext
    simp [Fin.val_rev, two_mul]
  rw [chord, h, sub_self]

variable (b) in
/-- The short coordinate vector `fᵢ = eᵢ - e_{2n-i}` in zero-based letter coordinates.
It is the sum along the symmetric interval of simple roots starting at node `i`. -/
noncomputable def Base.typeAFoldAxis (e : Fin (2 * n) ≃ b.support) (i : Fin n) : M :=
  chord e (i.castLE (by omega))

/-- Expansion of the short coordinate vector in the original simple roots. -/
theorem Base.typeAFoldAxis_eq_sum (b : P.Base) (e : Fin (2 * n) ≃ b.support) (i : Fin n) :
    b.typeAFoldAxis e i =
      ∑ k : Fin (2 * n), if i.val ≤ k.val ∧ k.val < 2 * n - i.val then P.root (e k) else 0 := by
  rw [typeAFoldAxis, chord, tailSum, tailSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.val_rev, Fin.val_castLE]
  split_ifs <;> first | omega | simp

private theorem chord_left (a : Fin (2 * n + 1)) (h : a.val < n) :
    chord e a = b.typeAFoldAxis e ⟨a, h⟩ := by
  rw [Base.typeAFoldAxis]
  rfl

private theorem chord_right (a : Fin (2 * n + 1)) (h : n < a.val) :
    chord e a = -b.typeAFoldAxis e ⟨a.rev, by rw [Fin.val_rev]; omega⟩ := by
  rw [← chord_left, chord_rev, neg_neg]

private theorem tailSum_sub_succ (k : Fin (2 * n)) :
    tailSum e k.castSucc - tailSum e k.succ = P.root (e k) := by
  rw [tailSum, tailSum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single_of_mem k (Finset.mem_univ k) ?_).trans (by simp)
  intro l _ hne
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | simp

variable [Finite ι]

include hrev in
private theorem orbitSum_eq_chord_sub (k : Fin (2 * n)) :
    P.orbitSum σ (e k) = chord e k.castSucc - chord e k.succ := by
  rw [orbitSum_simple_rev hrev, ← tailSum_sub_succ, ← tailSum_sub_succ, chord, chord,
    Fin.rev_castSucc, Fin.rev_succ]
  abel

include hrev in
/-- The simple orbit sums in outside-to-inside order are the consecutive differences
`fᵢ - fᵢ₊₁`, followed by the single short vector `fₙ₋₁` (zero-based indices). -/
theorem Base.orbitSum_simple_of_evenTypeA (i : Fin n) :
    P.orbitSum σ (e (i.castLE (by omega))) =
      if h : i.val + 1 < n then b.typeAFoldAxis e i - b.typeAFoldAxis e ⟨i.val + 1, h⟩
      else b.typeAFoldAxis e i := by
  rw [orbitSum_eq_chord_sub hrev, chord_left _ i.isLt]
  split
  next h =>
    rw [chord_left _ h]
    simp only [Fin.val_castSucc, Fin.val_castLE, Fin.val_succ, Fin.eta]
  next h =>
    have hm : (i.castLE (by omega : n ≤ 2 * n)).succ = ⟨n, by omega⟩ := Fin.ext (by
      simp only [Fin.val_succ, Fin.val_castLE]
      omega)
    rw [hm, chord_middle, sub_zero]
    simp only [Fin.val_castSucc, Fin.val_castLE, Fin.eta]

variable [IsDomain R] [CharZero R] [P.IsCrystallographic] [P.IsReduced]

section Intervals

variable {m : ℕ} {d : Fin m ≃ b.support}
  (hd : ∀ i j, b.cartanMatrix (d i) (d j) = CartanMatrix.A m i j)

private theorem root_interval (p : PositiveInterval (m + 1)) :
    P.root (typeAPosRootEquiv hd p) = tailSum d p.val.1 - tailSum d p.val.2 := by
  rw [← b.sum_rootCoefficients_smul_root, ← d.sum_comp, tailSum, tailSum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rootCoefficients_typeAPosRootEquiv, intervalMatrix_apply]
  have := p.property
  split_ifs <;> first | omega | simp

/-- Reversing the simple chain sends the positive root `eₐ - eᵦ` to
`e_{m-b} - e_{m-a}` in the interval labelling of `TauCeti.typeAPosRootEquiv`. -/
theorem Base.indexEquiv_typeAPosRootEquiv_of_rev
    (hr : ∀ i, σ.indexEquiv (d i) = d i.rev) {a c : Fin (m + 1)} (hac : a < c) :
    σ.indexEquiv (typeAPosRootEquiv hd ⟨(a, c), hac⟩) =
      typeAPosRootEquiv hd ⟨(c.rev, a.rev), Fin.rev_lt_rev.mpr hac⟩ := by
  apply P.root.injective
  rw [← Hom.root_weightMap_apply, root_interval, root_interval]
  simp only [tailSum, ← Finset.sum_sub_distrib, map_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> first | omega | simp [Hom.root_weightMap_apply, hr]

end Intervals

variable (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A (2 * n) i j)

include hrev in
private theorem interval_pair {a c : Fin (2 * n + 1)}
    (hac : a < c) (hne : c ≠ a.rev) :
    let j : ι := typeAPosRootEquiv he ⟨(a, c), hac⟩
    (P.orbitIndices σ j).card = 2 ∧ P.orbitSum σ j = chord e a - chord e c := by
  classical
  have hr := Base.indexEquiv_typeAPosRootEquiv_of_rev he hrev hac
  have hne' : σ.indexEquiv (typeAPosRootEquiv he ⟨(a, c), hac⟩) ≠
      typeAPosRootEquiv he ⟨(a, c), hac⟩ := by
    rw [hr, Ne, Subtype.coe_inj, (typeAPosRootEquiv he).injective.eq_iff]
    exact fun h ↦ hne (congrArg (fun p ↦ p.val.2) h.symm)
  have hsq : σ.indexEquiv (σ.indexEquiv (typeAPosRootEquiv he ⟨(a, c), hac⟩)) =
      typeAPosRootEquiv he ⟨(a, c), hac⟩ := by
    rw [hr, Base.indexEquiv_typeAPosRootEquiv_of_rev he hrev]
    simp only [Fin.rev_rev]
  constructor
  · rw [orbitIndices_eq_pair hsq, Finset.card_pair hne'.symm]
  · rw [orbitSum_eq_add hsq hne', hr, root_interval, root_interval]
    simp only [chord]
    abel

include hrev in
private theorem interval_fixed {a : Fin (2 * n + 1)} (ha : a < a.rev) :
    let j : ι := typeAPosRootEquiv he ⟨(a, a.rev), ha⟩
    σ.indexEquiv j = j ∧ P.root j = chord e a := by
  constructor
  · rw [Base.indexEquiv_typeAPosRootEquiv_of_rev he hrev]
    simp only [Fin.rev_rev]
  · rw [root_interval, chord]

include hrev he in
/-- Every short positive coordinate vector has two positive lifts. One is fixed and the
other has an orbit of size two. Their distinct sums coincide. -/
theorem Base.exists_isPos_orbitSum_eq_typeAFoldAxis (i : Fin n) :
    (∃ r, b.IsPos r ∧ σ.indexEquiv r = r ∧ P.orbitSum σ r = b.typeAFoldAxis e i) ∧
    (∃ r, b.IsPos r ∧ (P.orbitIndices σ r).card = 2 ∧
      P.orbitSum σ r = b.typeAFoldAxis e i) := by
  let a : Fin (2 * n + 1) := i.castLE (by omega)
  let c : Fin (2 * n + 1) := ⟨n, by omega⟩
  have ha : a < a.rev := by simp only [a, Fin.lt_def, Fin.val_rev, Fin.val_castLE]; omega
  have hac : a < c := i.isLt
  have hne : c ≠ a.rev := Fin.ne_of_val_ne (by simp [c, a, Fin.val_rev]; omega)
  obtain ⟨hfix, hroot⟩ := interval_fixed hrev he ha
  obtain ⟨hcard, hsum⟩ := interval_pair hrev he hac hne
  have hpos (p : PositiveInterval (2 * n + 1)) : b.IsPos (typeAPosRootEquiv he p) :=
    (mem_posRoots P b _).mp ((mem_posRootsFinset P b _).mp (typeAPosRootEquiv he p).property)
  refine ⟨⟨_, hpos _, hfix, ?_⟩, ⟨_, hpos _, hcard, ?_⟩⟩
  · rw [orbitSum_eq_root_of_indexEquiv_eq hfix, hroot, typeAFoldAxis]
  · rw [hsum, chord_middle, sub_zero, typeAFoldAxis]

include hrev in
private theorem orbitSum_interval_cases {a c : Fin (2 * n + 1)} (hac : a < c) :
    let x := P.orbitSum σ (typeAPosRootEquiv he ⟨(a, c), hac⟩)
    ∃ i, x = b.typeAFoldAxis e i ∨ ∃ j, i < j ∧
      (x = b.typeAFoldAxis e i - b.typeAFoldAxis e j ∨
        x = b.typeAFoldAxis e i + b.typeAFoldAxis e j) := by
  -- Choose the translate whose left endpoint is closest to the outside of the chain.
  wlog h : a ≤ c.rev generalizing a c
  · have h' : c.rev ≤ a.rev.rev := by rw [Fin.rev_rev]; exact le_of_not_ge h
    have ht := this (Fin.rev_lt_rev.mpr hac) h'
    rw [← Base.indexEquiv_typeAPosRootEquiv_of_rev he hrev hac, orbitSum_indexEquiv] at ht
    exact ht
  have ha : a.val < n := by simp only [Fin.le_def, Fin.val_rev] at h; omega
  dsimp only
  refine ⟨⟨a, ha⟩, ?_⟩
  by_cases heq : c = a.rev
  · subst c
    obtain ⟨hfix, hroot⟩ := interval_fixed hrev he hac
    exact Or.inl (by rw [orbitSum_eq_root_of_indexEquiv_eq hfix, hroot, chord_left a ha])
  rw [(interval_pair hrev he hac heq).2, chord_left a ha]
  rcases lt_trichotomy c.val n with hc | hc | hc
  · exact Or.inr ⟨⟨c, hc⟩, hac, Or.inl (by rw [chord_left c hc])⟩
  · have hmid : c = ⟨n, by omega⟩ := Fin.ext hc
    exact Or.inl (by rw [hmid, chord_middle, sub_zero])
  · have hlt : a < c.rev := lt_of_le_of_ne h fun he ↦ heq (Fin.rev_eq_iff.mp he.symm)
    rw [chord_right c hc, sub_neg_eq_add]
    exact Or.inr ⟨_, hlt, Or.inr rfl⟩

include hrev he in
/-- The positive orbit sums for reversal of `A₂ₙ` are exactly `fᵢ`, `fᵢ - fⱼ`, and `fᵢ + fⱼ`
with `i < j` in the two-letter cases. Each displayed vector has a positive original lift. -/
theorem Base.exists_isPos_orbitSum_eq_iff_of_evenTypeA {x : M} :
    (∃ r, b.IsPos r ∧ P.orbitSum σ r = x) ↔
      ∃ i, x = b.typeAFoldAxis e i ∨ ∃ j, i < j ∧
        (x = b.typeAFoldAxis e i - b.typeAFoldAxis e j ∨
          x = b.typeAFoldAxis e i + b.typeAFoldAxis e j) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' := (mem_posRootsFinset P b r).mpr ((mem_posRoots P b r).mpr hr)
    obtain ⟨⟨⟨a, c⟩, hac⟩, hp⟩ := (typeAPosRootEquiv he).surjective ⟨r, hr'⟩
    have hrp : (typeAPosRootEquiv he ⟨(a, c), hac⟩ : ι) = r := congrArg Subtype.val hp
    rw [← hrp]
    exact orbitSum_interval_cases hrev he hac
  rintro ⟨i, rfl | ⟨j, hij, h⟩⟩
  · obtain ⟨r, hr, -, hs⟩ := (exists_isPos_orbitSum_eq_typeAFoldAxis hrev he i).1
    exact ⟨r, hr, hs⟩
  let a : Fin (2 * n + 1) := i.castLE (by omega)
  let c : Fin (2 * n + 1) := j.castLE (by omega)
  have lift (z : Fin (2 * n + 1)) (haz : a < z) (hne : z ≠ a.rev)
      (hx : x = chord e a - chord e z) : ∃ r, b.IsPos r ∧ P.orbitSum σ r = x := by
    refine ⟨typeAPosRootEquiv he ⟨(a, z), haz⟩, ?_, (interval_pair hrev he haz hne).2.trans hx.symm⟩
    exact (mem_posRoots P b _).mp ((mem_posRootsFinset P b _).mp (Subtype.property _))
  have hac : a < c := hij
  have hca : c < a.rev := by simp only [a, c, Fin.lt_def, Fin.val_rev, Fin.val_castLE]; omega
  rcases h with rfl | rfl
  · exact lift c hac hca.ne (by rw [typeAFoldAxis, typeAFoldAxis])
  · apply lift c.rev (Fin.lt_rev_iff.mpr hca) (Fin.rev_injective.ne hac.ne')
    rw [chord_rev, sub_neg_eq_add, typeAFoldAxis, typeAFoldAxis]

include he hrev in
/-- The complete image of the distinct-sum map under even type-A reversal consists of both
signs of the short roots `fᵢ` and of the long roots `fᵢ ± fⱼ` for `i < j`. -/
theorem mem_foldedIndices_iff_of_evenTypeA {x : M} :
    x ∈ P.foldedIndices σ ↔ ∃ y, (x = y ∨ x = -y) ∧
      ∃ i, y = b.typeAFoldAxis e i ∨ ∃ j, i < j ∧
        (y = b.typeAFoldAxis e i - b.typeAFoldAxis e j ∨
          y = b.typeAFoldAxis e i + b.typeAFoldAxis e j) := by
  simp_rw [← Base.exists_isPos_orbitSum_eq_iff_of_evenTypeA hrev he]
  rw [mem_foldedIndices]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : b.IsPos r
    · exact ⟨_, Or.inl rfl, r, hr, rfl⟩
    · have hneg := (isPos_reflectionPerm_self_iff_mem_negRoots P b r).mpr
        ((mem_negRoots P b r).mpr hr)
      exact ⟨_, Or.inr (neg_neg _).symm, _, hneg, P.orbitSum_reflectionPerm_self σ r⟩
  · rintro ⟨_, hx, r, -, rfl⟩
    rcases hx with rfl | rfl
    · exact ⟨r, rfl⟩
    · exact ⟨_, P.orbitSum_reflectionPerm_self σ r⟩

include he in
/-- Each short coordinate vector is an original root, so its squared length in the
normalization of the simply laced system is two. -/
theorem Base.simplyLacedForm_apply_typeAFoldAxis_self [P.IsRootSystem]
    (hsl : b.cartanMatrix.IsSimplyLaced) (i : Fin n) :
    (b.simplyLacedForm hsl).form (b.typeAFoldAxis e i) (b.typeAFoldAxis e i) = 2 := by
  let a : Fin (2 * n + 1) := i.castLE (by omega)
  have ha : a < a.rev := by simp only [a, Fin.lt_def, Fin.val_rev, Fin.val_castLE]; omega
  have h : P.root (typeAPosRootEquiv he ⟨(a, a.rev), ha⟩) = b.typeAFoldAxis e i := by
    rw [root_interval, typeAFoldAxis, chord]
  rw [← h, simplyLacedForm_apply_root_self]

end Coordinates

end RootPairing
