/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.DirectSum.Internal
public import TauCeti.LinearAlgebra.RootSystem.Height
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.LinearAlgebra.LinearIndependent.Pi
import TauCeti.LinearAlgebra.RootSystem.HomInvariance.Basic

/-!
# Bases, heights, and Cartan matrices for direct sums of root pairings

Bases of the summands of a finite external or internal direct sum of root pairings assemble into a
base of the direct sum (`RootPairing.Base.pi` and `RootPairing.Base.internalDirectSum`), and every
base of a direct sum restricts back to bases of the summands (`RootPairing.Base.restrictPi` and
`RootPairing.Base.restrictInternalDirectSum`).

Heights and positivity of roots match those in their own summands, the reindexed Cartan matrix of
an assembled base is the block-diagonal matrix of the summands' Cartan matrices, and direct-sum
congruences carry assembled bases to assembled bases.

## Main definitions

* `RootPairing.Base.pi`, `RootPairing.Base.restrictPi`, `RootPairing.Base.supportPiEquiv`: assembly
  and restriction of bases for finite external direct sums, together with the support equivalence.
* `RootPairing.Base.internalDirectSum`, `RootPairing.Base.restrictInternalDirectSum`,
  `RootPairing.Base.supportInternalDirectSumEquiv`: assembly and restriction of bases for finite
  internal direct sums, together with the support equivalence.

## Main results

* `RootPairing.Base.pi_restrictPi`, `RootPairing.Base.restrictPi_pi`,
  `RootPairing.Base.internalDirectSum_restrictInternalDirectSum`,
  `RootPairing.Base.restrictInternalDirectSum_internalDirectSum`: mutual inverse laws for
  assembling and restricting bases.
* `RootPairing.Base.height_pi`, `RootPairing.Base.isPos_pi_iff`,
  `RootPairing.Base.height_internalDirectSum`, `RootPairing.Base.isPos_internalDirectSum_iff`:
  heights and positivity on direct sums.
* `RootPairing.Base.cartanMatrixIn_pi`, `RootPairing.Base.cartanMatrixIn_internalDirectSum`:
  reindexed Cartan matrices of direct sums are block-diagonal.
* `RootPairing.Base.map_piCongr_pi`, `RootPairing.Base.map_piCongr_refl_pi`,
  `RootPairing.Base.map_internalDirectSumCongr`,
  `RootPairing.Base.map_internalDirectSumCongr_refl`: compatibility of base assembly with
  direct-sum congruences.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI §1, no. 2.
-/

public section

open Function Set Submodule TauCeti

namespace RootPairing

section External

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R] [NeZero (2 : R)]
  {ι M N : κ → Type*}
  [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)]
  [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  (P : ∀ c, RootPairing (ι c) R (M c) (N c))

private theorem single_mem_closure_pi_root_image_iff
    {P : ∀ c, RootPairing (ι c) R (M c) (N c)} (u : Set (Σ c, ι c)) (c : κ) (x : M c) :
    Pi.single c x ∈ AddSubmonoid.closure ((RootPairing.pi P).root '' u) ↔
      x ∈ AddSubmonoid.closure ((P c).root '' (Sigma.mk c ⁻¹' u)) := by
  rw [coe_pi_root]
  exact AddSubmonoid.single_mem_closure_image_preimage_iff (fun d ↦ ⇑(P d).root) u c x

private theorem single_mem_closure_pi_coroot_image_iff
    {P : ∀ c, RootPairing (ι c) R (M c) (N c)} (u : Set (Σ c, ι c)) (c : κ) (y : N c) :
    Pi.single c y ∈ AddSubmonoid.closure ((RootPairing.pi P).coroot '' u) ↔
      y ∈ AddSubmonoid.closure ((P c).coroot '' (Sigma.mk c ⁻¹' u)) := by
  rw [coe_pi_coroot]
  exact AddSubmonoid.single_mem_closure_image_preimage_iff (fun d ↦ ⇑(P d).coroot) u c y

/-- **The base of a finite direct sum of root pairings** assembled from bases of its summands.
Its simple-root support is the disjoint union `Finset.univ.sigma fun c ↦ (b c).support`. -/
noncomputable def Base.pi {P : ∀ c, RootPairing (ι c) R (M c) (N c)} (b : ∀ c, (P c).Base) :
    (RootPairing.pi P).Base where
  support := Finset.univ.sigma fun c ↦ (b c).support
  linearIndepOn_root := by
    rw [coe_pi_root, Finset.coe_sigma, Finset.coe_univ]
    exact (Pi.linearIndepOn_single_iff (fun c ↦ ⇑(P c).root)
      (t := Set.univ) (s := fun c ↦ ((b c).support : Set (ι c)))).mpr fun c _ ↦
      (b c).linearIndepOn_root
  linearIndepOn_coroot := by
    rw [coe_pi_coroot, Finset.coe_sigma, Finset.coe_univ]
    exact (Pi.linearIndepOn_single_iff (fun c ↦ ⇑(P c).coroot)
      (t := Set.univ) (s := fun c ↦ ((b c).support : Set (ι c)))).mpr fun c _ ↦
      (b c).linearIndepOn_coroot
  root_mem_or_neg_mem := by
    rintro ⟨c, i⟩
    simp only [Finset.coe_sigma, Finset.coe_univ, pi_root, ← Pi.single_neg,
      single_mem_closure_pi_root_image_iff, Set.mk_preimage_sigma (Set.mem_univ c)]
    exact (b c).root_mem_or_neg_mem i
  coroot_mem_or_neg_mem := by
    rintro ⟨c, i⟩
    simp only [Finset.coe_sigma, Finset.coe_univ, pi_coroot, ← Pi.single_neg,
      single_mem_closure_pi_coroot_image_iff, Set.mk_preimage_sigma (Set.mem_univ c)]
    exact (b c).coroot_mem_or_neg_mem i

variable {P}

@[simp]
theorem Base.support_pi (b : ∀ c, (P c).Base) :
    (Base.pi b).support = Finset.univ.sigma fun c ↦ (b c).support :=
  (rfl)

/-- **Restricting a base of `RootPairing.pi P` to a summand** by taking the simple roots lying in
that summand. -/
noncomputable def Base.restrictPi (b : (RootPairing.pi P).Base) (c : κ) : (P c).Base where
  support := b.support.preimage (Sigma.mk c) sigma_mk_injective.injOn
  linearIndepOn_root := by
    rw [Finset.coe_preimage]
    exact (Pi.linearIndepOn_single_preimage_iff (fun d ↦ ⇑(P d).root)
      (b.support : Set (Σ d, ι d))).mp (coe_pi_root P ▸ b.linearIndepOn_root) c
  linearIndepOn_coroot := by
    rw [Finset.coe_preimage]
    exact (Pi.linearIndepOn_single_preimage_iff (fun d ↦ ⇑(P d).coroot)
      (b.support : Set (Σ d, ι d))).mp (coe_pi_coroot P ▸ b.linearIndepOn_coroot) c
  root_mem_or_neg_mem i := by
    have hb := b.root_mem_or_neg_mem ⟨c, i⟩
    simp only [pi_root, ← Pi.single_neg, single_mem_closure_pi_root_image_iff] at hb
    simpa [Finset.coe_preimage] using hb
  coroot_mem_or_neg_mem i := by
    have hb := b.coroot_mem_or_neg_mem ⟨c, i⟩
    simp only [pi_coroot, ← Pi.single_neg, single_mem_closure_pi_coroot_image_iff] at hb
    simpa [Finset.coe_preimage] using hb

@[simp]
theorem Base.mem_support_restrictPi (b : (RootPairing.pi P).Base) (c : κ) (i : ι c) :
    i ∈ (b.restrictPi c).support ↔ ⟨c, i⟩ ∈ b.support := by
  simp [Base.restrictPi]

/-- Assembling the restrictions of a base of `RootPairing.pi P` recovers the original base. -/
@[simp]
theorem Base.pi_restrictPi (b : (RootPairing.pi P).Base) :
    Base.pi (fun c ↦ b.restrictPi c) = b := by
  ext ⟨c, i⟩
  simp

/-- Restricting an assembled base `Base.pi b` to coordinate `c` recovers `b c`. -/
@[simp]
theorem Base.restrictPi_pi (b : ∀ c, (P c).Base) (c : κ) : (Base.pi b).restrictPi c = b c := by
  ext i
  simp

/-- The height of a root in a finite direct sum is its height in its own summand. -/
@[simp]
theorem Base.height_pi [CharZero R] (b : ∀ c, (P c).Base) (c : κ) (i : ι c) :
    (Base.pi b).height ⟨c, i⟩ = (b c).height i := by
  obtain ⟨f, -, -, hf⟩ := (b c).exists_root_eq_sum_int i
  let g : (Σ d, ι d) → ℤ := fun p ↦ if h : p.1 = c then f (h ▸ p.2) else 0
  have hg : (RootPairing.pi P).root ⟨c, i⟩ =
      ∑ p ∈ (Base.pi b).support, g p • (RootPairing.pi P).root p := by
    simp only [Base.support_pi, Finset.sum_sigma, g, pi_root, dite_smul, zero_smul,
      Finset.sum_dite_irrel, Finset.sum_const_zero, Finset.sum_dite_eq', Finset.mem_univ,
      ↓reduceIte, hf]
    rw [← LinearMap.single_apply (R := R) (φ := M), map_sum]
    simp [map_zsmul]
  rw [(Base.pi b).height_eq_sum hg, (b c).height_eq_sum hf]
  simp [g, Finset.sum_sigma, Finset.sum_dite_irrel, Finset.sum_const_zero, Finset.sum_dite_eq']

/-- A root of a finite direct sum is positive for `Base.pi b` iff it is positive in its summand. -/
@[simp]
theorem Base.isPos_pi_iff [CharZero R] (b : ∀ c, (P c).Base) (c : κ) (i : ι c) :
    (Base.pi b).IsPos ⟨c, i⟩ ↔ (b c).IsPos i := by
  simp [Base.isPos_iff]

/-- The canonical equivalence between the support of `Base.pi b` and the disjoint union of the
summands' supports. -/
noncomputable def Base.supportPiEquiv (b : ∀ c, (P c).Base) :
    (Base.pi b).support ≃ Σ c, (b c).support :=
  (Set.equivOfEq (show ((Base.pi b).support : Set (Σ c, ι c)) =
      Set.univ.sigma fun c ↦ ((b c).support : Set (ι c)) by
        rw [Base.support_pi, Finset.coe_sigma, Finset.coe_univ])).trans
    ((_root_.Equiv.Set.sigma Set.univ fun c ↦ ((b c).support : Set (ι c))).trans
      (_root_.Equiv.sigmaCongrLeft (β := fun c ↦ ↥((b c).support : Set (ι c)))
        (_root_.Equiv.Set.univ κ)))

@[simp]
theorem Base.supportPiEquiv_apply (b : ∀ c, (P c).Base) (s : (Base.pi b).support) :
    Base.supportPiEquiv b s = ⟨s.val.1, ⟨s.val.2, by simpa using s.property⟩⟩ :=
  (rfl)

@[simp]
theorem Base.coe_supportPiEquiv_symm (b : ∀ c, (P c).Base) (s : Σ c, (b c).support) :
    ((Base.supportPiEquiv b).symm s : Σ c, ι c) = ⟨s.1, s.2⟩ :=
  (rfl)

/-- Reindexing the Cartan matrix of `Base.pi b` along `Base.supportPiEquiv b` yields the
block-diagonal matrix of the summands' Cartan matrices. -/
theorem Base.cartanMatrixIn_pi (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    [∀ c, (P c).IsValuedIn S] (b : ∀ c, (P c).Base) :
    ((Base.pi b).cartanMatrixIn S).reindex (Base.supportPiEquiv b) (Base.supportPiEquiv b) =
      Matrix.blockDiagonal' fun c ↦ (b c).cartanMatrixIn S := by
  ext ⟨c, i⟩ ⟨d, j⟩
  by_cases hcd : c = d
  · subst hcd
    simp [Base.cartanMatrixIn_def, pi_pairingIn_same]
  · simp [Base.cartanMatrixIn_def, Matrix.blockDiagonal'_apply_ne _ _ _ hcd, pi_pairingIn_ne, hcd]

end External

section Internal

variable {κ R M : Type*} [Finite κ] [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M]
  {E : κ → Submodule R M} {hEi : iSupIndep E} {hEt : ⨆ c, E c = ⊤}
  {ι N : κ → Type*} [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  {P : ∀ c, RootPairing (ι c) R (E c) (N c)}

/-- **The base of a finite internal direct sum** assembled from bases of its summands. -/
noncomputable def Base.internalDirectSum {P : ∀ c, RootPairing (ι c) R (E c) (N c)}
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤) (b : ∀ c, (P c).Base) :
    (RootPairing.internalDirectSum hEi hEt P).Base :=
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  (Base.pi b).map (piEquivInternalDirectSum hEi hEt P)

@[simp]
theorem Base.mem_support_internalDirectSum (b : ∀ c, (P c).Base) (s : Σ c, ι c) :
    s ∈ (Base.internalDirectSum hEi hEt b).support ↔ s.2 ∈ (b s.1).support := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  rw [Base.internalDirectSum, Base.mem_support_map_iff, piEquivInternalDirectSum_indexEquiv_symm]
  simp

/-- **Restricting a base of `RootPairing.internalDirectSum hEi hEt P` to a summand** by taking
the simple roots lying in that summand. -/
noncomputable def Base.restrictInternalDirectSum
    (b : (RootPairing.internalDirectSum hEi hEt P).Base) (c : κ) : (P c).Base :=
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  (b.map (piEquivInternalDirectSum hEi hEt P).symm).restrictPi c

@[simp]
theorem Base.mem_support_restrictInternalDirectSum
    (b : (RootPairing.internalDirectSum hEi hEt P).Base) (c : κ) (i : ι c) :
    i ∈ (b.restrictInternalDirectSum c).support ↔ ⟨c, i⟩ ∈ b.support := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  rw [Base.restrictInternalDirectSum, Base.mem_support_restrictPi, Base.mem_support_map_iff]
  simp

/-- Assembling the restrictions of a base of `internalDirectSum` recovers the original base. -/
@[simp]
theorem Base.internalDirectSum_restrictInternalDirectSum
    (b : (RootPairing.internalDirectSum hEi hEt P).Base) :
    Base.internalDirectSum hEi hEt (fun c ↦ b.restrictInternalDirectSum c) = b := by
  ext ⟨c, i⟩
  simp

/-- Restricting an assembled base `Base.internalDirectSum hEi hEt b` to coordinate `c` recovers
`b c`. -/
@[simp]
theorem Base.restrictInternalDirectSum_internalDirectSum (b : ∀ c, (P c).Base) (c : κ) :
    (Base.internalDirectSum hEi hEt b).restrictInternalDirectSum c = b c := by
  ext i
  simp

/-- The height of a root in a finite internal direct sum is its height in its own summand. -/
@[simp]
theorem Base.height_internalDirectSum [CharZero R] (b : ∀ c, (P c).Base) (c : κ) (i : ι c) :
    (Base.internalDirectSum hEi hEt b).height ⟨c, i⟩ = (b c).height i := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  dsimp only [Base.internalDirectSum]
  rw [← piEquivInternalDirectSum_indexEquiv hEi hEt P ⟨c, i⟩, Base.height_map, Base.height_pi]

/-- A root of an internal direct sum is positive for `Base.internalDirectSum` iff it is positive in
its summand. -/
@[simp]
theorem Base.isPos_internalDirectSum_iff [CharZero R] (b : ∀ c, (P c).Base) (c : κ) (i : ι c) :
    (Base.internalDirectSum hEi hEt b).IsPos ⟨c, i⟩ ↔ (b c).IsPos i := by
  simp [Base.isPos_iff]

theorem Base.support_internalDirectSum [Fintype κ] {hEi : iSupIndep E} {hEt : ⨆ c, E c = ⊤}
    {P : ∀ c, RootPairing (ι c) R (E c) (N c)} (b : ∀ c, (P c).Base) :
    (Base.internalDirectSum hEi hEt b).support = Finset.univ.sigma fun c ↦ (b c).support := by
  ext ⟨c, i⟩
  simp

/-- The canonical equivalence between the support of `Base.internalDirectSum hEi hEt b` and the
disjoint union of the summands' supports. -/
noncomputable def Base.supportInternalDirectSumEquiv
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤) (b : ∀ c, (P c).Base) :
    (Base.internalDirectSum hEi hEt b).support ≃ Σ c, (b c).support :=
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  let _ : DecidableEq (Σ c, ι c) := Classical.decEq _
  ((Base.pi b).supportMapEquiv (piEquivInternalDirectSum hEi hEt P)).symm.trans
    (Base.supportPiEquiv b)

@[simp]
theorem Base.supportInternalDirectSumEquiv_apply
    (b : ∀ c, (P c).Base) (s : (Base.internalDirectSum hEi hEt b).support) :
    Base.supportInternalDirectSumEquiv hEi hEt b s =
      ⟨s.val.1, ⟨s.val.2, (Base.mem_support_internalDirectSum b s.val).mp s.property⟩⟩ := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  let _ : DecidableEq (Σ c, ι c) := Classical.decEq _
  have hp : s.val ∈ ((Base.pi b).map (piEquivInternalDirectSum hEi hEt P)).support := s.property
  have hcoe : (((Base.pi b).supportMapEquiv (piEquivInternalDirectSum hEi hEt P)).symm
      ⟨s.val, hp⟩ : Σ c, ι c) = s.val := by simp
  change (Base.supportPiEquiv b)
      (((Base.pi b).supportMapEquiv (piEquivInternalDirectSum hEi hEt P)).symm ⟨s.val, hp⟩) = _
  rw [Base.supportPiEquiv_apply]
  generalize ((Base.pi b).supportMapEquiv (piEquivInternalDirectSum hEi hEt P)).symm
      ⟨s.val, hp⟩ = x at hcoe ⊢
  rcases x with ⟨⟨c, i⟩, hx⟩
  rcases s with ⟨⟨d, j⟩, hs⟩
  cases hcoe
  rfl

@[simp]
theorem Base.coe_supportInternalDirectSumEquiv_symm
    (b : ∀ c, (P c).Base) (s : Σ c, (b c).support) :
    ((Base.supportInternalDirectSumEquiv hEi hEt b).symm s : Σ c, ι c) = ⟨s.1, s.2⟩ := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  let _ : DecidableEq (Σ c, ι c) := Classical.decEq _
  change (((Base.pi b).supportMapEquiv (piEquivInternalDirectSum hEi hEt P))
      ((Base.supportPiEquiv b).symm s) : Σ c, ι c) = _
  simp

/-- Reindexing the Cartan matrix of `Base.internalDirectSum hEi hEt b` along
`Base.supportInternalDirectSumEquiv hEi hEt b` yields the block-diagonal matrix of the summands'
Cartan matrices. -/
theorem Base.cartanMatrixIn_internalDirectSum [DecidableEq κ]
    (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    [∀ c, (P c).IsValuedIn S] (b : ∀ c, (P c).Base) :
    ((Base.internalDirectSum hEi hEt b).cartanMatrixIn S).reindex
        (Base.supportInternalDirectSumEquiv hEi hEt b)
        (Base.supportInternalDirectSumEquiv hEi hEt b) =
      Matrix.blockDiagonal' fun c ↦ (b c).cartanMatrixIn S := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : DecidableEq κ := Classical.decEq κ
  let _ : DecidableEq (Σ c, ι c) := Classical.decEq _
  let e := piEquivInternalDirectSum hEi hEt P
  change (((Base.pi b).map e).cartanMatrixIn S).reindex
      (((Base.pi b).supportMapEquiv e).symm.trans (Base.supportPiEquiv b))
      (((Base.pi b).supportMapEquiv e).symm.trans (Base.supportPiEquiv b)) = _
  have hmap : ((Base.pi b).map e).cartanMatrixIn S =
      ((Base.pi b).cartanMatrixIn S).reindex
        ((Base.pi b).supportMapEquiv e) ((Base.pi b).supportMapEquiv e) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hp := e.toHom.pairingIn_indexEquiv S
      (((Base.pi b).supportMapEquiv e).symm ⟨i, hi⟩).val
      (((Base.pi b).supportMapEquiv e).symm ⟨j, hj⟩).val
    simpa [Base.cartanMatrixIn_def, e] using hp
  rw [hmap, ← _root_.Equiv.trans_apply, Matrix.reindex_trans, ← _root_.Equiv.trans_assoc,
    _root_.Equiv.self_trans_symm, _root_.Equiv.refl_trans]
  convert Base.cartanMatrixIn_pi S b

end Internal

section Functoriality

section External

variable {κ κ' R : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  [CommRing R] [NeZero (2 : R)]
  {ι M N : κ → Type*}
  [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)]
  [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  {ι' M' N' : κ' → Type*}
  [∀ c, AddCommGroup (M' c)] [∀ c, Module R (M' c)]
  [∀ c, AddCommGroup (N' c)] [∀ c, Module R (N' c)]
  {P : ∀ c, RootPairing (ι c) R (M c) (N c)}
  {Q : ∀ c, RootPairing (ι' c) R (M' c) (N' c)}

/-- Mapping an assembled base `Base.pi b` along `Equiv.piCongr` produces the assembled base
`Base.pi b'` whenever `e c` carries `b c` to `b' (eκ c)`. -/
theorem Base.map_piCongr_pi (eκ : κ ≃ κ') (e : ∀ c, (P c).Equiv (Q (eκ c)))
    {b : ∀ c, (P c).Base} {b' : ∀ c', (Q c').Base}
    (hb : ∀ c, (b c).map (e c) = b' (eκ c)) :
    (Base.pi b).map (Equiv.piCongr eκ e) = Base.pi b' := by
  classical
  ext p
  obtain ⟨⟨c, i⟩, rfl⟩ := (Equiv.piCongr eκ e).indexEquiv.surjective p
  rw [Base.mem_support_map_iff, _root_.Equiv.symm_apply_apply]
  simp only [Base.support_pi, Finset.mem_sigma, Finset.mem_univ, true_and,
    Equiv.piCongr_indexEquiv, ← hb c, Base.mem_support_map_iff, _root_.Equiv.symm_apply_apply]

/-- Mapping an assembled base `Base.pi b` along `Equiv.piCongr (.refl κ) e` assembles the
transported summand bases. -/
@[simp]
theorem Base.map_piCongr_refl_pi
    {ι'' M'' N'' : κ → Type*}
    [∀ c, AddCommGroup (M'' c)] [∀ c, Module R (M'' c)]
    [∀ c, AddCommGroup (N'' c)] [∀ c, Module R (N'' c)]
    {Q : ∀ c, RootPairing (ι'' c) R (M'' c) (N'' c)}
    (e : ∀ c, (P c).Equiv (Q c)) (b : ∀ c, (P c).Base) :
    (Base.pi b).map (Equiv.piCongr (_root_.Equiv.refl κ) e) =
      Base.pi fun c ↦ (b c).map (e c) :=
  Base.map_piCongr_pi (_root_.Equiv.refl κ) e fun _ ↦ rfl

end External

section Internal

variable {κ κ' R M M' : Type*} [Finite κ] [Finite κ'] [CommRing R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {E : κ → Submodule R M} {E' : κ' → Submodule R M'}
  {ι N : κ → Type*} [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  {ι' N' : κ' → Type*} [∀ c', AddCommGroup (N' c')] [∀ c', Module R (N' c')]
  {P : ∀ c, RootPairing (ι c) R (E c) (N c)}
  {Q : ∀ c', RootPairing (ι' c') R (E' c') (N' c')}

/-- Mapping an assembled base `Base.internalDirectSum hEi hEt b` along
`Equiv.internalDirectSumCongr` produces `Base.internalDirectSum hEi' hEt' b'` whenever `e c`
carries `b c` to `b' (eκ c)`. -/
theorem Base.map_internalDirectSumCongr
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E') (hEt' : ⨆ c', E' c' = ⊤)
    (eκ : κ ≃ κ') (e : ∀ c, (P c).Equiv (Q (eκ c)))
    {b : ∀ c, (P c).Base} {b' : ∀ c', (Q c').Base}
    (hb : ∀ c, (b c).map (e c) = b' (eκ c)) :
    (Base.internalDirectSum hEi hEt b).map
        (Equiv.internalDirectSumCongr hEi hEt hEi' hEt' eκ e) =
      Base.internalDirectSum hEi' hEt' b' := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : Fintype κ' := Fintype.ofFinite κ'
  dsimp only [Base.internalDirectSum]
  rw [← Base.map_piCongr_pi eκ e hb, Base.ext_iff]
  simp only [Base.support_map_eq, Finset.image_image]
  refine Finset.image_congr fun ⟨c, i⟩ _ ↦ ?_
  simp

/-- Mapping an assembled base `Base.internalDirectSum hEi hEt b` along
`Equiv.internalDirectSumCongr hEi hEt hEi' hEt' (.refl κ) e` assembles the transported summand
bases. -/
@[simp]
theorem Base.map_internalDirectSumCongr_refl
    {E'' : κ → Submodule R M'}
    {ι'' N'' : κ → Type*} [∀ c, AddCommGroup (N'' c)] [∀ c, Module R (N'' c)]
    {Q : ∀ c, RootPairing (ι'' c) R (E'' c) (N'' c)}
    (hEi : iSupIndep E) (hEt : ⨆ c, E c = ⊤)
    (hEi' : iSupIndep E'') (hEt' : ⨆ c, E'' c = ⊤)
    (e : ∀ c, (P c).Equiv (Q c)) (b : ∀ c, (P c).Base) :
    (Base.internalDirectSum hEi hEt b).map
        (Equiv.internalDirectSumCongr hEi hEt hEi' hEt' (_root_.Equiv.refl κ) e) =
      Base.internalDirectSum hEi' hEt' fun c ↦ (b c).map (e c) :=
  Base.map_internalDirectSumCongr hEi hEt hEi' hEt' (_root_.Equiv.refl κ) e fun _ ↦ rfl

end Internal

end Functoriality

end RootPairing
