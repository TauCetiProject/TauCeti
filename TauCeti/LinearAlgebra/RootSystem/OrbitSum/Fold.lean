/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Chamber
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.Base.Chain
import TauCeti.LinearAlgebra.RootSystem.Positive.Coordinates
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# The orbit-sum fold of an arbitrary diagram automorphism

Let `P` be a finite reduced crystallographic root system over a linearly ordered field `K`, `b` a
base of `P`, and `σ` an automorphism of `P` permuting the simple roots of `b`. This file constructs
`RootPairing.orbitSumRealization`: the distinct orbit sums `β_r = ∑_{k ∈ σ-orbit of r} αₖ` are the
roots of a reduced crystallographic root system on the `σ`-fixed weights, with simple roots the
simple-orbit sums. No hypothesis on the diagram, on the orbits or on irreducibility is needed; in
particular the adjacent simple orbit of the reversal of `A₂ₙ` is allowed.

The construction does not go through the classification. Every orbit sum `β = β_r` satisfies
`⟨β, αᵣ∨⟩ ∈ {1, 2}` (`RootPairing.coroot'_orbitSum_self_eq_one_or_two`), and a Weyl group element
commuting with `σ` acts on fixed weights as the reflection `x ↦ x - (2 / ⟨β, αᵣ∨⟩) ⟨x, αᵣ∨⟩ β`
(`RootPairing.exists_weylGroup_commute_smul_eq_orbitSum`). This gives the folded coroots, their
integrality and the stability of the orbit sums under the folded reflections; the folded root
system is then assembled with `RootPairing.mk''`.

Reducedness takes more work. By height descent along these block reflections, the orbit sum of a
positive root is carried by an automorphism commuting with `σ` to a positive multiple `c • β_O` of
a simple-orbit sum. A positive root supported on a simple orbit `O` is a simple root of `O` or the
sum of two adjacent members of `O`, so `c = 1`; hence proportional orbit sums differ by a sign.

## Main results

* `RootPairing.exists_weylGroup_commute_smul_eq_orbitSum`: the block reflection of an orbit sum.
* `RootPairing.eq_one_or_neg_one_of_orbitSum_eq_smul`: proportional orbit sums differ by a sign.
* `RootPairing.orbitSumRealization`: the orbit-sum realization of `(P, b, σ)`.

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, Claims 1 and 4, pp. 1–3.
-/

public section

namespace RootPairing

open Finset Function Set TauCeti

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}
  {b : P.Base} {σ : P.Aut}

/-! ### Coordinates in the simple roots -/

section Coordinates

variable [P.IsRootSystem] [Finite ι]

/-- The coordinates of the orbit sum of a positive root are nonnegative. -/
private theorem toWeightBasis_repr_orbitSum_nonneg
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {t : ι} (ht : b.IsPos t)
    (j : b.support) : 0 ≤ b.toWeightBasis.repr (P.orbitSum σ t) j :=
  toWeightBasis_repr_nonneg_of_mem_posRootCone (orbitSum_mem_posRootCone hσ ht) j

/-- The coordinates of the orbit sum of a negative root are nonpositive. -/
private theorem toWeightBasis_repr_orbitSum_nonpos
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {t : ι} (ht : ¬ b.IsPos t)
    (j : b.support) : b.toWeightBasis.repr (P.orbitSum σ t) j ≤ 0 := by
  rw [orbitSum_def, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonpos fun k hk ↦
    toWeightBasis_repr_root_nonpos (by rwa [isPos_iff_of_mem_orbitIndices hσ hk]) j

omit [P.IsRootSystem] in
/-- The roots of the orbit of a positive root have positive total height. -/
private theorem sum_height_pos (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {t : ι}
    (ht : b.IsPos t) : 0 < ∑ k ∈ P.orbitIndices σ t, b.height k :=
  Finset.sum_pos (fun _ hk ↦ (isPos_iff_of_mem_orbitIndices hσ hk).mpr ht)
    (orbitIndices_nonempty P σ t)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A `σ`-fixed vector whose coordinates vanish off a simple orbit `O` is a multiple of `β_O`. -/
private theorem eq_smul_orbitSum_of_toWeightBasis_repr_eq_zero
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {i : ι} (hi : i ∈ b.support) {x : M}
    (hx : x ∈ LinearMap.fixedSubmodule σ.weightMap)
    (hO : ∀ j : b.support, (j : ι) ∉ P.orbitIndices σ i → b.toWeightBasis.repr x j = 0) :
    x = b.toWeightBasis.repr x ⟨i, hi⟩ • P.orbitSum σ i := by
  classical
  refine b.toWeightBasis.repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [map_smul, Finsupp.smul_apply, b.toWeightBasis_repr_orbitSum hσ hi, smul_eq_mul]
  by_cases hj : (j : ι) ∈ P.orbitIndices σ i
  · -- The coordinates of a fixed vector are constant on each simple orbit.
    rw [ite_eq_left hj, mul_one, ← b.fixedSubmoduleBasis_repr hσ ⟨x, hx⟩ j,
      ← b.fixedSubmoduleBasis_repr hσ ⟨x, hx⟩ ⟨i, hi⟩,
      Quotient.sound ((b.sameCycle_supportPerm_iff hσ (j := ⟨i, hi⟩)).mpr
        (mem_orbitIndices.mp hj).symm)]
  · rw [ite_eq_right hj, mul_zero, hO j hj]

end Coordinates

/-! ### Cartan integers within an orbit -/

section Orbit

variable [Finite ι] [P.IsCrystallographic]

/-- **The block reflection of an orbit sum.** For every root `αᵣ` with orbit sum `β`, some Weyl
group element commutes with `σ` and acts on `σ`-fixed weights as the reflection
`x ↦ x - (2 / ⟨β, αᵣ∨⟩) ⟨x, αᵣ∨⟩ β`. -/
theorem exists_weylGroup_commute_smul_eq_orbitSum
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (r : ι) :
    ∃ w : P.weylGroup, (w : P.Aut) * σ = σ * w ∧ ∀ x ∈ LinearMap.fixedSubmodule σ.weightMap,
      w • x = x - (2 / P.coroot' r (P.orbitSum σ r) * P.coroot' r x) • P.orbitSum σ r := by
  rcases P.coroot'_orbitSum_self_eq_one_or_two hσ (i := r) with h | h
  · obtain ⟨w, hw, hwx⟩ := P.exists_weylGroup_commute_smul_eq_of_coroot'_orbitSum_self_eq_one hσ h
    exact ⟨w, hw, fun x hx ↦ by rw [hwx x hx, h, div_one]⟩
  · have hr := P.pairwise_isOrthogonal_orbitIndices_of_coroot'_orbitSum_self_eq_two hσ h
    refine ⟨P.orthogonalProd _ hr, P.orthogonalProd_orbitIndices_comm_aut σ hr, fun x hx ↦ ?_⟩
    rw [P.orthogonalProd_orbitIndices_smul_of_mem_fixedSubmodule σ hr hx, h,
      div_self two_ne_zero, one_mul]

/-- If the sum of two distinct simple roots in one simple orbit is a root, their Cartan integer is
`-1`. -/
private theorem pairingIn_eq_neg_one_of_root_add_mem
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {i a c : ι} (hi : i ∈ b.support)
    (ha : a ∈ P.orbitIndices σ i) (hc : c ∈ P.orbitIndices σ i) (hac : a ≠ c)
    (h : P.root a + P.root c ∈ range P.root) : P.pairingIn ℤ a c = -1 := by
  classical
  have has := b.orbitIndices_subset_support hσ hi ha
  have hcs := b.orbitIndices_subset_support hσ hi hc
  have hne : (⟨c, hcs⟩ : b.support) ≠ ⟨a, has⟩ := fun h' ↦ hac (congrArg Subtype.val h').symm
  have htop := Base.chainTopCoeff_eq_of_ne hne
  have hli := b.linearIndependent_pair_of_ne hne
  have h1 : 1 ≤ P.chainTopCoeff c a :=
    (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli (n := 1)).mp (by rwa [one_smul])
  have hle := neg_one_le_sum_pairingIn_erase hσ hc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hac, ha⟩)] at hle
  have hrest := sum_pairingIn_nonpos_of_subset_erase hσ hc
    (Finset.erase_subset a ((P.orbitIndices σ i).erase c))
  simp only at htop
  omega

/-- If `αₐ` and `αₐ'` are distinct members of an orbit `O` with `⟨αₐ', αₐ∨⟩ = -1`, then
`⟨β_O, αₐ∨⟩ = 1`. -/
private theorem coroot'_orbitSum_eq_one_of_pairingIn_eq_neg_one
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {i a a' : ι}
    (ha : a ∈ P.orbitIndices σ i) (ha' : a' ∈ P.orbitIndices σ i) (hne : a ≠ a')
    (ha'a : P.pairingIn ℤ a' a = -1) : P.coroot' a (P.orbitSum σ i) = 1 := by
  classical
  have hle : ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k a ≤ 1 := by
    rw [← Finset.add_sum_erase _ _ ha, pairingIn_same,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, ha'⟩), ha'a]
    have := sum_pairingIn_nonpos_of_subset_erase hσ ha
      (Finset.erase_subset a' ((P.orbitIndices σ i).erase a))
    omega
  have h12 := sum_pairingIn_orbitIndices_eq_one_or_two hσ (P := P) (i := a)
  rw [orbitIndices_eq_of_mem ha] at h12
  rw [← orbitSum_eq_of_mem ha, coroot'_orbitSum_self_eq_sum, orbitIndices_eq_of_mem ha,
    show ∑ k ∈ P.orbitIndices σ i, P.pairingIn ℤ k a = 1 by omega, map_one]

end Orbit

/-! ### Height descent to a simple orbit -/

section Descent

variable [Finite ι] [P.IsCrystallographic] [P.IsRootSystem]

/-- **One step of the height descent.** If `⟨β_r, αᵢ∨⟩ > 0` for a root `αᵣ` and a simple
root `αᵢ`, and `β_r` has a positive coordinate off the orbit `O` of `i`, then the block reflection
of `β_O` carries `β_r` to the orbit sum of a positive root of smaller total height. -/
private theorem exists_commute_smul_orbitSum_lt
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {r i : ι}
    (hi : i ∈ b.support) (hri : 0 < P.coroot' i (P.orbitSum σ r)) {j : b.support}
    (hjO : (j : ι) ∉ P.orbitIndices σ i) (hrj : 0 < b.toWeightBasis.repr (P.orbitSum σ r) j) :
    ∃ w : P.Aut, w * σ = σ * w ∧ b.IsPos (w.indexEquiv r) ∧
      ∑ k ∈ P.orbitIndices σ (w.indexEquiv r), b.height k <
        ∑ k ∈ P.orbitIndices σ r, b.height k ∧
      w • P.orbitSum σ r = P.orbitSum σ (w.indexEquiv r) := by
  classical
  have hfix := P.orbitSum_mem_fixedSubmodule σ r
  obtain ⟨w, hwσ, hwx⟩ := exists_weylGroup_commute_smul_eq_orbitSum hσ i
  have hk : 0 < 2 / P.coroot' i (P.orbitSum σ i) * P.coroot' i (P.orbitSum σ r) :=
    mul_pos (div_pos two_pos (zero_lt_coroot'_orbitSum_self (orbitSum_ne_zero hσ i))) hri
  have hwr : (w : P.Aut) • P.orbitSum σ r = P.orbitSum σ ((w : P.Aut).indexEquiv r) := by
    rw [← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply, Equiv.weightEquiv_apply,
      weightMap_orbitSum (w : P.Aut) (Equiv.indexEquiv_comm_of_commute hwσ)]
  have hwr' := hwr.symm.trans ((Subgroup.smul_def w _).symm.trans (hwx _ hfix))
  refine ⟨w, hwσ, ?_, ?_, hwr⟩
  · -- The coordinate at `j` is unchanged, so it stays positive.
    by_contra hneg
    have h1 := toWeightBasis_repr_orbitSum_nonpos hσ hneg j
    rw [hwr', map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      b.toWeightBasis_repr_orbitSum hσ hi, ite_eq_right hjO, smul_zero, sub_zero] at h1
    exact hrj.not_ge h1
  · have h := congrArg (heightLinearMap P b) hwr'
    rw [map_sub, map_smul, heightLinearMap_orbitSum, heightLinearMap_orbitSum,
      heightLinearMap_orbitSum, smul_eq_mul] at h
    have hpos : (0 : K) < ((∑ k ∈ P.orbitIndices σ i, b.height k : ℤ) : K) :=
      Int.cast_pos.mpr (sum_height_pos hσ (b.isPos_of_mem_support hi))
    exact Int.cast_lt.mp (by rw [h]; nlinarith)

/-- **Height descent to a simple orbit.** The orbit sum of a positive root is carried by an
automorphism commuting with `σ` to a positive multiple of a simple-orbit sum. -/
private theorem exists_commute_smul_orbitSum_eq_smul
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {r : ι} (hr : b.IsPos r) :
    ∃ g : P.Aut, g * σ = σ * g ∧ ∃ i ∈ b.support, ∃ c : K, 0 < c ∧
      g • P.orbitSum σ r = c • P.orbitSum σ i := by
  classical
  generalize hn : (∑ k ∈ P.orbitIndices σ r, b.height k).natAbs = n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
  obtain ⟨i, hi, hri⟩ := exists_mem_support_zero_lt_coroot'_of_mem_posRootCone
    (orbitSum_mem_posRootCone hσ hr) (orbitSum_ne_zero hσ r)
  by_cases hO : ∀ j : b.support, (j : ι) ∉ P.orbitIndices σ i →
      b.toWeightBasis.repr (P.orbitSum σ r) j = 0
  · -- `β_r` is already a multiple of the simple-orbit sum `β_O` of `i`.
    have heq := eq_smul_orbitSum_of_toWeightBasis_repr_eq_zero hσ hi
      (P.orbitSum_mem_fixedSubmodule σ r) hO
    refine ⟨1, by rw [one_mul, mul_one], i, hi, b.toWeightBasis.repr (P.orbitSum σ r) ⟨i, hi⟩,
      lt_of_le_of_ne (toWeightBasis_repr_orbitSum_nonneg hσ hr _)
        fun h0 ↦ orbitSum_ne_zero hσ r (by rw [heq, ← h0, zero_smul]), by rw [one_smul, ← heq]⟩
  obtain ⟨j, hj⟩ := not_forall.mp hO
  obtain ⟨hjO, hj0⟩ := not_imp.mp hj
  obtain ⟨w, hwσ, hr', hlt, hwr⟩ := exists_commute_smul_orbitSum_lt hσ hi hri hjO
    (lt_of_le_of_ne (toWeightBasis_repr_orbitSum_nonneg hσ hr j) (Ne.symm hj0))
  obtain ⟨g, hg, i', hi', c, hc, hgr⟩ := ih _ (by have := sum_height_pos hσ hr'; omega) hr' rfl
  refine ⟨g * w, ?_, i', hi', c, hc, ?_⟩
  · rw [mul_assoc, hwσ, ← mul_assoc, hg, mul_assoc]
  · rw [mul_smul, hwr, hgr]

/-- If `αₛ = αₐ + αₐ'` for adjacent members `αₐ`, `αₐ'` of a simple orbit `O`, and the orbit sum
`β_s` is a multiple `c • β_O`, then `c = 1`. -/
private theorem eq_one_of_orbitSum_eq_smul_of_root_eq_add
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {i s a a' : ι} (hi : i ∈ b.support)
    {c : K} (h : P.orbitSum σ s = c • P.orbitSum σ i) (hs : b.IsPos s)
    (ha : a ∈ P.orbitIndices σ i) (ha' : a' ∈ P.orbitIndices σ i)
    (haa' : P.pairingIn ℤ a a' = -1) (ha'a : P.pairingIn ℤ a' a = -1)
    (hsa : P.root s = P.root a + P.root a') : c = 1 := by
  classical
  have hne : a ≠ a' := by rintro rfl; rw [pairingIn_same] at haa'; omega
  have has := b.orbitIndices_subset_support hσ hi ha
  have hcast {u v : ι} (huv : P.pairingIn ℤ u v = -1) : P.pairing u v = -1 := by
    rw [← P.algebraMap_pairingIn ℤ, huv]; simp
  -- `⟨β_O, αₛ∨⟩ = ⟨β_O, αₐ∨⟩ + ⟨β_O, αₐ'∨⟩ = 2`, so `c ≤ 1` since `⟨β_s, αₛ∨⟩ ≤ 2`.
  have hle : c ≤ 1 := by
    have hsr : P.reflectionPerm a a' = s := P.root.injective <| by
      rw [root_reflectionPerm_of_pairing_eq_neg_one (hcast ha'a), hsa, add_comm]
    have hfix := P.orbitSum_mem_fixedSubmodule σ i
    have h12 := P.coroot'_orbitSum_self_eq_one_or_two hσ (i := s)
    rw [h, map_smul, ← hsr, coroot'_reflectionPerm_of_pairing_eq_neg_one (hcast haa'),
      LinearMap.add_apply, coroot'_eq_of_mem_orbitIndices ha' hfix,
      ← coroot'_eq_of_mem_orbitIndices ha hfix,
      coroot'_orbitSum_eq_one_of_pairingIn_eq_neg_one hσ ha ha' hne ha'a, smul_eq_mul] at h12
    rcases h12 with h12 | h12 <;> linarith
  -- The coordinate of `β_s` at `a` is `c`, and at least the coordinate `1` of `αₛ` at `a`.
  have hge : 1 ≤ c := by
    have h1 : b.toWeightBasis.repr (P.orbitSum σ s) ⟨a, has⟩ = c := by
      rw [h, map_smul, Finsupp.smul_apply, b.toWeightBasis_repr_orbitSum hσ hi, ite_eq_left ha,
        smul_eq_mul, mul_one]
    rw [orbitSum_def, map_sum, Finsupp.finsetSum_apply,
      ← Finset.add_sum_erase _ _ (self_mem_orbitIndices P σ s)] at h1
    have hrest := Finset.sum_nonneg (s := (P.orbitIndices σ s).erase s)
      (f := fun k ↦ b.toWeightBasis.repr (P.root k) ⟨a, has⟩) fun k hk ↦
        toWeightBasis_repr_root_nonneg ((isPos_iff_of_mem_orbitIndices hσ
          (Finset.mem_of_mem_erase hk)).mpr hs) _
    have hsa' : b.toWeightBasis.repr (P.root s) ⟨a, has⟩ = 1 := by
      rw [hsa, map_add, Finsupp.add_apply, ← b.toWeightBasis_apply ⟨a, has⟩,
        ← b.toWeightBasis_apply ⟨a', b.orbitIndices_subset_support hσ hi ha'⟩,
        Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (fun h' ↦ hne (congrArg Subtype.val h')), add_zero]
    linarith
  exact le_antisymm hle hge

end Descent

/-! ### The folded coroots -/

section Construction

variable [Finite ι] [P.IsCrystallographic]

variable (P σ)

/-- A root whose orbit sum is the folded root `u`. -/
private noncomputable def foldRep (u : P.foldedIndices σ) : ι :=
  (mem_foldedIndices.mp u.property).choose

omit [LinearOrder K] [IsStrictOrderedRing K] [P.IsCrystallographic] in
private theorem orbitSum_foldRep (u : P.foldedIndices σ) :
    P.orbitSum σ (P.foldRep σ u) = u :=
  (mem_foldedIndices.mp u.property).choose_spec

/-- The folded coroot of `u = β_r`: the functional `(2 / ⟨β_r, αᵣ∨⟩) αᵣ∨` on fixed weights. -/
private noncomputable def foldCoroot (u : P.foldedIndices σ) :
    Module.Dual K (LinearMap.fixedSubmodule σ.weightMap) :=
  (2 / P.coroot' (P.foldRep σ u) u) •
    (P.coroot' (P.foldRep σ u)).comp (LinearMap.fixedSubmodule σ.weightMap).subtype

omit [LinearOrder K] [IsStrictOrderedRing K] [P.IsCrystallographic] in
private theorem foldCoroot_apply (u : P.foldedIndices σ)
    (x : LinearMap.fixedSubmodule σ.weightMap) :
    P.foldCoroot σ u x = 2 / P.coroot' (P.foldRep σ u) u * P.coroot' (P.foldRep σ u) x := by
  rfl

variable {P σ}

omit [P.IsCrystallographic] in
private theorem foldCoroot_self (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    (u : P.foldedIndices σ) : P.foldCoroot σ u (P.foldedRootEmb σ u) = 2 := by
  have hs := zero_lt_coroot'_orbitSum_self (orbitSum_ne_zero hσ (P.foldRep σ u))
  rw [orbitSum_foldRep] at hs
  rw [foldCoroot_apply, coe_foldedRootEmb_apply, div_mul_cancel₀ _ hs.ne']

private theorem foldCoroot_mapsTo (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    (u : P.foldedIndices σ) :
    MapsTo (Module.preReflection (P.foldedRootEmb σ u)
      ((Module.Dual.eval K (LinearMap.fixedSubmodule σ.weightMap)).flip (P.foldCoroot σ u)))
      (range (P.foldedRootEmb σ)) (range (P.foldedRootEmb σ)) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hwσ, hwx⟩ := exists_weylGroup_commute_smul_eq_orbitSum hσ (P.foldRep σ u)
  obtain ⟨t, ht⟩ := mem_foldedIndices.mp v.property
  refine ⟨⟨P.orbitSum σ ((w : P.Aut).indexEquiv t), P.orbitSum_mem_foldedIndices σ _⟩,
    Subtype.ext ?_⟩
  rw [Module.preReflection_apply, LinearMap.flip_apply, Module.Dual.eval_apply, foldCoroot_apply]
  simp only [coe_foldedRootEmb_apply, Submodule.coe_sub, Submodule.coe_smul]
  rw [← ht, ← orbitSum_foldRep P σ u,
    ← hwx _ (P.orbitSum_mem_fixedSubmodule σ t), Subgroup.smul_def,
    ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply, Equiv.weightEquiv_apply,
    weightMap_orbitSum (w : P.Aut) (Equiv.indexEquiv_comm_of_commute hwσ)]

private theorem foldCoroot_exists_int (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    (u v : P.foldedIndices σ) :
    ∃ z : ℤ, z = Module.Dual.eval K (LinearMap.fixedSubmodule σ.weightMap)
      (P.foldedRootEmb σ u) (P.foldCoroot σ v) := by
  obtain ⟨r, hr⟩ := mem_foldedIndices.mp u.property
  set t := P.foldRep σ v
  have hval : P.coroot' t (u : M) = ((∑ k ∈ P.orbitIndices σ r, P.pairingIn ℤ k t : ℤ) : K) := by
    rw [← hr, orbitSum_def, map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, eq_intCast]
  rw [Module.Dual.eval_apply, foldCoroot_apply, coe_foldedRootEmb_apply, ← orbitSum_foldRep P σ v,
    hval]
  rcases P.coroot'_orbitSum_self_eq_one_or_two hσ (i := t) with h | h <;> rw [h]
  · exact ⟨2 * ∑ k ∈ P.orbitIndices σ r, P.pairingIn ℤ k t, by push_cast; ring⟩
  · exact ⟨∑ k ∈ P.orbitIndices σ r, P.pairingIn ℤ k t, by rw [div_self two_ne_zero, one_mul]⟩

variable (P σ) in
/-- The folded coroots, as an embedding. -/
private noncomputable def foldCorootEmb (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) :
    P.foldedIndices σ ↪ Module.Dual K (LinearMap.fixedSubmodule σ.weightMap) where
  toFun := P.foldCoroot σ
  inj' u₁ u₂ heq := by
    have : HasUniqueDiv (LinearMap.fixedSubmodule σ.weightMap) := .of_isTorsionFree K _
    have h₁ := foldCoroot_self hσ u₁
    have h₂ := foldCoroot_self hσ u₂
    refine (P.foldedRootEmb σ).injective (Module.eq_of_mapsTo_reflection_of_mem
      (finite_range _) h₁ h₂ (by rw [← heq, h₁]) (by rw [heq, h₂])
      (foldCoroot_mapsTo hσ u₁) (heq ▸ foldCoroot_mapsTo hσ u₂) (mem_range_self u₂))

end Construction

/-! ### Positive roots supported on a simple orbit -/

section Reduced

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]

/-- If `αₐ` and `α_c` are adjacent members of a simple orbit, then `αₐ + α_c + αⱼ` is not a root
for any `j` in the orbit. -/
private theorem root_add_notMem_range_root
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {i a c j t : ι} (hi : i ∈ b.support)
    (ha : a ∈ P.orbitIndices σ i) (hc : c ∈ P.orbitIndices σ i) (hj : j ∈ P.orbitIndices σ i)
    (hac : P.pairingIn ℤ a c = -1) (hca : P.pairingIn ℤ c a = -1)
    (ht : P.root t = P.root a + P.root c) : P.root t + P.root j ∉ range P.root := by
  classical
  have has := b.orbitIndices_subset_support hσ hi ha
  have hcs := b.orbitIndices_subset_support hσ hi hc
  have hne : a ≠ c := by rintro rfl; rw [pairingIn_same] at hac; omega
  by_cases hja : j = a
  · rw [hja, show P.root t + P.root a = P.root c + 2 • P.root a by rw [ht, two_smul]; abel]
    exact b.root_add_two_smul_notMem_range_root has hcs hne hca
  by_cases hjc : j = c
  · rw [hjc, show P.root t + P.root c = P.root a + 2 • P.root c by rw [ht, two_smul]; abel]
    exact b.root_add_two_smul_notMem_range_root hcs has hne.symm hac
  -- Otherwise `αⱼ` is orthogonal to `αₐ` and to `α_c`, hence to `αₜ`.
  have hja' := pairingIn_eq_zero_of_pairingIn_eq_neg_one hσ ha hc hj
    (neg_one_le_sum_pairingIn_erase hσ ha) hca hja hjc
  have hjc' := pairingIn_eq_zero_of_pairingIn_eq_neg_one hσ hc ha hj
    (neg_one_le_sum_pairingIn_erase hσ hc) hac hjc hja
  refine b.root_add_notMem_range_root_of_pairingIn_eq_zero has hcs
    (b.orbitIndices_subset_support hσ hi hj) hne hja hjc ht
    (FaithfulSMul.algebraMap_injective ℤ K ?_)
  rw [algebraMap_pairingIn, ← root_coroot'_eq_pairing, ht, map_add, root_coroot'_eq_pairing,
    root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ,
    P.pairingIn_eq_zero_iff.mp hja', P.pairingIn_eq_zero_iff.mp hjc']
  simp

/-- **Positive roots supported on a simple orbit.** A positive root whose coordinates vanish off
a simple orbit `O` is a simple root of `O` or the sum `αₐ + α_c` of two adjacent members of `O`. -/
private theorem mem_orbitIndices_or_root_eq_add
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {i t : ι} (hi : i ∈ b.support)
    (ht : b.IsPos t)
    (hO : ∀ j : b.support, (j : ι) ∉ P.orbitIndices σ i → b.toWeightBasis.repr (P.root t) j = 0) :
    t ∈ P.orbitIndices σ i ∨ ∃ a ∈ P.orbitIndices σ i, ∃ c ∈ P.orbitIndices σ i,
      P.pairingIn ℤ a c = -1 ∧ P.pairingIn ℤ c a = -1 ∧ P.root t = P.root a + P.root c := by
  classical
  refine ht.induction_on_add (p := fun t ↦ b.IsPos t → (∀ j : b.support,
      (j : ι) ∉ P.orbitIndices σ i → b.toWeightBasis.repr (P.root t) j = 0) →
      t ∈ P.orbitIndices σ i ∨ ∃ a ∈ P.orbitIndices σ i, ∃ c ∈ P.orbitIndices σ i,
        P.pairingIn ℤ a c = -1 ∧ P.pairingIn ℤ c a = -1 ∧ P.root t = P.root a + P.root c)
    (fun t hts _ hO ↦ Or.inl ?_) (fun t j k hk ih hj hkpos hOk ↦ ?_) ht hO
  · by_contra hnot
    have h := hO ⟨t, hts⟩ hnot
    rw [← b.toWeightBasis_apply ⟨t, hts⟩, Module.Basis.repr_self, Finsupp.single_eq_same] at h
    exact one_ne_zero h
  have htpos : b.IsPos t := hkpos.sub hj (by rw [hk, add_sub_cancel_right])
  have hjO : j ∈ P.orbitIndices σ i := by
    by_contra hnot
    have h := hOk ⟨j, hj⟩ hnot
    simp only [toWeightBasis_repr_root_add hj hk, ite_true] at h
    have := toWeightBasis_repr_root_nonneg htpos ⟨j, hj⟩
    linarith
  have hOt (m : b.support) (hm : (m : ι) ∉ P.orbitIndices σ i) :
      b.toWeightBasis.repr (P.root t) m = 0 := by
    have hmj : (m : ι) ≠ j := fun h ↦ hm (by rwa [h])
    simpa only [toWeightBasis_repr_root_add hj hk, hmj, ite_false, add_zero] using hOk m hm
  rcases ih htpos hOt with htO | ⟨a, ha, c, hc, hac, hca, hta⟩
  · have hne : t ≠ j := by
      rintro rfl
      have : HasUniqueDiv M := .of_isTorsionFree K M
      exact P.nsmul_notMem_range_root (n := 2) (i := t) ⟨k, by rw [hk, two_smul]⟩
    exact Or.inr ⟨t, htO, j, hjO, pairingIn_eq_neg_one_of_root_add_mem hσ hi htO hjO hne ⟨k, hk⟩,
      pairingIn_eq_neg_one_of_root_add_mem hσ hi hjO htO hne.symm ⟨k, by rw [hk, add_comm]⟩, hk⟩
  · exact (root_add_notMem_range_root hσ hi ha hc hjO hac hca hta ⟨k, hk⟩).elim

/-- **Positive multiples of a simple-orbit sum.** If an orbit sum is a positive multiple `c • β_O`
of a simple-orbit sum, then `c = 1`. -/
private theorem eq_one_of_orbitSum_eq_smul (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)
    {i s : ι} (hi : i ∈ b.support) {c : K} (hc : 0 < c)
    (h : P.orbitSum σ s = c • P.orbitSum σ i) : c = 1 := by
  classical
  have hrepr (j : b.support) : b.toWeightBasis.repr (P.orbitSum σ s) j =
      c * if (j : ι) ∈ P.orbitIndices σ i then 1 else 0 := by
    rw [h, map_smul, Finsupp.smul_apply, b.toWeightBasis_repr_orbitSum hσ hi, smul_eq_mul]
  have hs : b.IsPos s := by
    by_contra hs
    have h1 := toWeightBasis_repr_orbitSum_nonpos hσ hs ⟨i, hi⟩
    rw [hrepr, ite_eq_left (self_mem_orbitIndices P σ i), mul_one] at h1
    exact hc.not_ge h1
  -- The coordinates of `αₛ` off `O` vanish, since those of `β_s` do and all are nonnegative.
  have hOs (j : b.support) (hj : (j : ι) ∉ P.orbitIndices σ i) :
      b.toWeightBasis.repr (P.root s) j = 0 := by
    have h0 := hrepr j
    rw [ite_eq_right hj, mul_zero, orbitSum_def, map_sum, Finsupp.finsetSum_apply] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ toWeightBasis_repr_root_nonneg
      ((isPos_iff_of_mem_orbitIndices hσ hk).mpr hs) j).mp h0 s (self_mem_orbitIndices P σ s)
  rcases mem_orbitIndices_or_root_eq_add hσ hi hs hOs with hsO | ⟨a, ha, a', ha', haa', ha'a, hsa⟩
  · rw [orbitSum_eq_of_mem hsO] at h
    have h' : (1 - c) • P.orbitSum σ i = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right (orbitSum_ne_zero hσ i))).symm
  · exact eq_one_of_orbitSum_eq_smul_of_root_eq_add hσ hi h hs ha ha' haa' ha'a hsa

/-- **Proportional orbit sums differ by a sign.** If one orbit sum is a scalar multiple `c` of
another, then `c = 1` or `c = -1`. -/
theorem eq_one_or_neg_one_of_orbitSum_eq_smul
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {r₁ r₂ : ι} {c : K}
    (h : P.orbitSum σ r₂ = c • P.orbitSum σ r₁) : c = 1 ∨ c = -1 := by
  have key {r₁ r₂ : ι} {c : K} (hr₁ : b.IsPos r₁) (h : P.orbitSum σ r₂ = c • P.orbitSum σ r₁) :
      c = 1 ∨ c = -1 := by
    obtain ⟨g, hg, i, hi, d, hd, hgr⟩ := exists_commute_smul_orbitSum_eq_smul hσ hr₁
    have hsmul (t : ι) : g • P.orbitSum σ t = P.orbitSum σ (g.indexEquiv t) := by
      rw [← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply, Equiv.weightEquiv_apply,
        weightMap_orbitSum g (Equiv.indexEquiv_comm_of_commute hg)]
    rw [hsmul] at hgr
    obtain rfl := eq_one_of_orbitSum_eq_smul hσ hi hd hgr
    have h2 : P.orbitSum σ (g.indexEquiv r₂) = c • P.orbitSum σ i := by
      rw [← hsmul, h, smul_comm, hsmul, hgr, one_smul]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have := eq_one_of_orbitSum_eq_smul hσ hi (neg_pos.mpr hc)
        (s := P.reflectionPerm (g.indexEquiv r₂) (g.indexEquiv r₂))
        (by rw [orbitSum_reflectionPerm_self, h2, neg_smul])
      exact Or.inr (by linarith)
    · exact absurd (by rw [h2, zero_smul]) (orbitSum_ne_zero hσ (g.indexEquiv r₂))
    · exact Or.inl (eq_one_of_orbitSum_eq_smul hσ hi hc h2)
  by_cases hr₁ : b.IsPos r₁
  · exact key hr₁ h
  · have hr₁' : b.IsPos (P.reflectionPerm r₁ r₁) :=
      (isPos_reflectionPerm_self_iff_mem_negRoots P b r₁).mpr ((mem_negRoots P b r₁).mpr hr₁)
    rcases key hr₁' (r₂ := r₂) (c := -c)
      (by rw [orbitSum_reflectionPerm_self, h, smul_neg, neg_smul, neg_neg]) with h' | h'
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-! ### The fold -/

section Realization

variable (P b σ) (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support)

/-- The root pairing of the fold, on the `σ`-fixed weights and their dual. -/
private noncomputable def foldPairing :
    RootPairing (P.foldedIndices σ) K (LinearMap.fixedSubmodule σ.weightMap)
      (Module.Dual K (LinearMap.fixedSubmodule σ.weightMap)) :=
  have : Module.Finite K (LinearMap.fixedSubmodule σ.weightMap) :=
    .of_basis (b.fixedSubmoduleBasis hσ)
  RootPairing.mk'' (Module.Dual.eval K (LinearMap.fixedSubmodule σ.weightMap))
    (P.foldedRootEmb σ) (P.foldCorootEmb σ hσ) (foldCoroot_self hσ) (foldCoroot_mapsTo hσ)
    (b.span_foldedRootEmb_eq_top hσ)

omit [P.IsReduced] in
@[simp] private theorem foldPairing_root : (P.foldPairing b σ hσ).root = P.foldedRootEmb σ := rfl

private instance isRootSystem_foldPairing : (P.foldPairing b σ hσ).IsRootSystem := by
  have : Module.Finite K (LinearMap.fixedSubmodule σ.weightMap) :=
    .of_basis (b.fixedSubmoduleBasis hσ)
  dsimp only [foldPairing]
  exact RootPairing.isRootSystem_mk'' (foldCoroot_exists_int hσ)

private instance isCrystallographic_foldPairing : (P.foldPairing b σ hσ).IsCrystallographic :=
  ⟨foldCoroot_exists_int hσ⟩

private instance isReduced_foldPairing : (P.foldPairing b σ hσ).IsReduced where
  eq_or_eq_neg u v hdep := by
    rw [foldPairing_root] at hdep ⊢
    have hu_ne : P.foldedRootEmb σ u ≠ 0 := fun h0 ↦
      zero_notMem_foldedIndices hσ (((P.coe_foldedRootEmb_apply σ u).symm.trans
        ((congrArg Subtype.val h0).trans Submodule.coe_zero)) ▸ u.property)
    rw [LinearIndependent.pair_iff' hu_ne, not_forall_not] at hdep
    obtain ⟨a, ha⟩ := hdep
    have hv_smul : (v : M) = a • (u : M) := by
      simpa only [coe_foldedRootEmb_apply, Submodule.coe_smul] using (congrArg Subtype.val ha).symm
    obtain ⟨r₁, hr₁⟩ := mem_foldedIndices.mp u.property
    obtain ⟨r₂, hr₂⟩ := mem_foldedIndices.mp v.property
    rw [← hr₁, ← hr₂] at hv_smul
    rcases eq_one_or_neg_one_of_orbitSum_eq_smul hσ hv_smul with rfl | rfl
    · exact Or.inl (by simpa using ha)
    · exact Or.inr (neg_eq_iff_eq_neg.mp ((neg_one_smul K _).symm.trans ha))

/-- The base of the fold: the simple-orbit sums. -/
private noncomputable def foldBase : (P.foldPairing b σ hσ).Base :=
  Base.mk' (P.foldPairing b σ hσ)
    {u : P.foldedIndices σ | ∃ j ∈ b.support, P.orbitSum σ j = (u : M)}
    (b.linearIndepOn_foldedRootEmb hσ) (b.foldedRootEmb_mem_closure_or_neg_mem_closure hσ)

/-- **The general orbit-sum fold.** For a finite reduced crystallographic root system `P` over a
linearly ordered field, with base `b`, and an automorphism `σ` permuting the simple roots, the
distinct orbit sums form a reduced crystallographic root system on the `σ`-fixed weights, with
simple roots the simple-orbit sums. -/
noncomputable def orbitSumRealization : P.OrbitSumRealization b σ where
  pairing := P.foldPairing b σ hσ
  base := P.foldBase b σ hσ
  rootSystem := inferInstance
  reduced := inferInstance
  crystallographic := inferInstance
  evaluation _ _ := rfl
  root_eq u := P.coe_foldedRootEmb_apply σ u
  base_eq u := by simp [foldBase, Base.mk']

end Realization

end Reduced

end RootPairing
